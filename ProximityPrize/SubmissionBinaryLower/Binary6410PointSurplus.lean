import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplusCorner

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410PointSurplus

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd B6401ResLineOrd
open B6401Params hiding A
open B6410WeightedQuadratic (A)
open B6407SharpQuotient (enabled upper upperSafe upperSafeNum upperSafe_convex upper_sound upperSafeNum_eq)
open B6407FarkasVerifier hiding vquotLbQ
open B6407IntFarkas hiding vquotNum
open B6407IntSmallCerts
open B6407QuotBridge hiding vquotLbQ_le_exact_any
open B6407HybridP64 (linePow BadOn6407)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BCHKSSubstitutionVanish P64Cofactor P64LineOrder
open scoped BigOperators

local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem choose_DZ'_surplus (d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen : ℕ)
    (hm : 0 < m) (hd : d ≤ s) (hcHiD : 0 < cHiDen) (hδNum : 0 < δNum) (hδDen : 0 < δDen)
    (hWF_hi : (W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (k : Idx → ℕ)
    (hsurp : (δNum : ℚ) / (δDen : ℚ) <
      vquotLbQ d m s ((W_F : ℚ) / (wY : ℚ)) - (∑ i : Idx, rankDiffQ d m s (k i)) / (N : ℚ)) :
    ∃ D_Z' : ℕ,
      D_ZF ≤ D_Z' ∧
      q₀ * ((2 * A * m - 1) / wY) ≤ D_Z' ∧
      ((D_Z' : ℚ) ≤ max ((D_ZF : ℚ) + (q₀ : ℚ) * (((2 * A * m - 1) / wY : ℕ) : ℚ))
        ((((rankKerD m (s - d) : ℚ) * (D_ZF : ℚ) +
            (q₀ : ℚ) * (((2 * A * m - 1) / wY : ℕ) : ℚ) *
              ((varsKerDExact wY (2 * A * m - 1) s -
                varsKerDExact wY ((2 * A * m - 1) - ceilDivNat (cHiNum * wY) cHiDen) (s - d) : ℕ) : ℚ) / (N : ℚ)) /
          (((m : ℚ) * (m : ℚ)) * ((δNum : ℚ) / (δDen : ℚ)))) + 1)) ∧
      (Fintype.card Idx * rankKerD m s * (D_Z' + 1) +
          q₀ * (varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d)) *
            ((2 * A * m - 1) / wY) <
        (varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d)) * (D_Z' + 1) +
        (∑ i : Idx, rankKerD (m - k i) (s - d)) * (D_Z' - D_ZF + 1)) := by
  let W := 2 * A * m - 1
  let ΔV := varsKerDExact wY W s - varsKerDExact wY (W - W_F) (s - d)
  let δ : ℚ := (δNum : ℚ) / (δDen : ℚ)
  have hδpos : (0 : ℚ) < δ := div_pos (by exact_mod_cast hδNum) (by exact_mod_cast hδDen)
  have hNpos : (0 : ℚ) < (N : ℚ) := by norm_num [N]
  have hmQpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hNm2pos : (0 : ℚ) < (N : ℚ) * (m : ℚ) * (m : ℚ) := by positivity
  let rhsQ : ℚ :=
    ((rankKerD m (s - d) : ℚ) * (D_ZF : ℚ) +
      (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (ΔV : ℚ) / (N : ℚ)) /
      (((m : ℚ) * (m : ℚ)) * δ)
  have hrhsQ_nn : 0 ≤ rhsQ := by dsimp [rhsQ]; positivity
  let D_Z' : ℕ := max (D_ZF + q₀ * (W / wY)) (Nat.floor rhsQ + 1)
  have hDZ_le : D_ZF ≤ D_Z' := (Nat.le_add_right _ _).trans (le_max_left _ _)
  have hqW_le : q₀ * (W / wY) ≤ D_Z' := (Nat.le_add_left _ _).trans (le_max_left _ _)
  have hWF_cHi : W_F ≤ ceilDivNat (cHiNum * wY) cHiDen := wf_le_ceilDivNat hcHiD hWF_hi
  have hΔV_le : ΔV ≤ varsKerDExact wY W s -
      varsKerDExact wY (W - ceilDivNat (cHiNum * wY) cHiDen) (s - d) := by
    have hsub : W - ceilDivNat (cHiNum * wY) cHiDen ≤ W - W_F := Nat.sub_le_sub_left hWF_cHi W
    have hmono := varsKerDExact_mono_W wY (s - d) (by norm_num [wY]) hsub
    exact Nat.sub_le_sub_left hmono _
  have hDZ'_le : (D_Z' : ℚ) ≤ max ((D_ZF : ℚ) + (q₀ : ℚ) * ((W / wY : ℕ) : ℚ))
      ((((rankKerD m (s - d) : ℚ) * (D_ZF : ℚ) +
          (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) *
            ((varsKerDExact wY W s -
              varsKerDExact wY (W - ceilDivNat (cHiNum * wY) cHiDen) (s - d) : ℕ) : ℚ) / (N : ℚ)) /
        (((m : ℚ) * (m : ℚ)) * δ)) + 1) := by
    dsimp only [D_Z']
    rw [Nat.cast_max]
    apply max_le_max
    · push_cast; exact le_rfl
    · have hfl : (Nat.floor rhsQ : ℚ) ≤ rhsQ := Nat.floor_le hrhsQ_nn
      have hΔQ : (ΔV : ℚ) ≤ ((varsKerDExact wY W s -
          varsKerDExact wY (W - ceilDivNat (cHiNum * wY) cHiDen) (s - d) : ℕ) : ℚ) := by
        exact_mod_cast hΔV_le
      have hrhs_le : rhsQ ≤
          ((rankKerD m (s - d) : ℚ) * (D_ZF : ℚ) +
            (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) *
              ((varsKerDExact wY W s -
                varsKerDExact wY (W - ceilDivNat (cHiNum * wY) cHiDen) (s - d) : ℕ) : ℚ) / (N : ℚ)) /
          (((m : ℚ) * (m : ℚ)) * δ) := by
        dsimp only [rhsQ]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (ΔV : ℚ) / (N : ℚ) ≤
            (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) *
              ((varsKerDExact wY W s -
                varsKerDExact wY (W - ceilDivNat (cHiNum * wY) cHiDen) (s - d) : ℕ) : ℚ) / (N : ℚ) := by
          apply div_le_div_of_nonneg_right _ hNpos.le
          exact mul_le_mul_of_nonneg_left hΔQ (by positivity)
        linarith
      push_cast; linarith
  -- Exact rational → integer surplus inequality!
  have hv_le := vquotLbQ_le_exact_any d m s W_F hm (c := (W_F : ℚ) / (wY : ℚ)) (by
    have hwQ : (wY : ℚ) ≠ 0 := by norm_num [wY]
    rw [div_mul_cancel₀ _ hwQ])
  have hrk_sum : (∑ i : Idx, rankDiffQ d m s (k i)) / (N : ℚ) =
      (∑ i : Idx, ((rankKerD m s - rankKerD (m - k i) (s - d) : ℕ) : ℚ)) / ((N : ℚ) * (m : ℚ) * (m : ℚ)) := by
    unfold rankDiffQ
    rw [← Finset.sum_div, div_div]; ring_nf
  have hsurp_ex : δ < (ΔV : ℚ) / ((N : ℚ) * (m : ℚ) * (m : ℚ)) -
      (∑ i : Idx, ((rankKerD m s - rankKerD (m - k i) (s - d) : ℕ) : ℚ)) / ((N : ℚ) * (m : ℚ) * (m : ℚ)) := by
    rw [← hrk_sum]; exact lt_of_lt_of_le hsurp (sub_le_sub_right hv_le _)
  have h1 : ((N : ℚ) * (m : ℚ) * (m : ℚ)) * δ <
      (ΔV : ℚ) - ∑ i : Idx, ((rankKerD m s - rankKerD (m - k i) (s - d) : ℕ) : ℚ) := by
    have := mul_lt_mul_of_pos_left hsurp_ex hNm2pos
    rw [mul_sub, mul_div_cancel₀ _ hNm2pos.ne', mul_div_cancel₀ _ hNm2pos.ne'] at this
    exact this
  have hDZ1_pos : (0 : ℚ) < ((D_Z' : ℚ) + 1) := by positivity
  have h2 : (N : ℚ) * (((D_Z' : ℚ) + 1) * ((m : ℚ) * (m : ℚ) * δ)) <
      ((D_Z' : ℚ) + 1) * ((ΔV : ℚ) - ∑ i : Idx, ((rankKerD m s - rankKerD (m - k i) (s - d) : ℕ) : ℚ)) := by
    have := mul_lt_mul_of_pos_left h1 hDZ1_pos
    linarith
  have hlt_DZ' : rhsQ < (D_Z' : ℚ) + 1 := by
    have h1' : rhsQ < (Nat.floor rhsQ : ℚ) + 1 := Nat.lt_floor_add_one rhsQ
    have h2' : ((Nat.floor rhsQ + 1 : ℕ) : ℚ) ≤ (D_Z' : ℚ) := by exact_mod_cast le_max_right _ _
    push_cast at h2'; linarith
  have hDZ_cond : (rankKerD m (s - d) : ℚ) * (D_ZF : ℚ) +
      (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (ΔV : ℚ) / (N : ℚ) ≤
      ((D_Z' : ℚ) + 1) * ((m : ℚ) * (m : ℚ) * δ) := by
    have hden : (0 : ℚ) < (m : ℚ) * (m : ℚ) * δ := by positivity
    exact (div_le_iff₀ hden).mp hlt_DZ'.le
  have h3 : (N : ℚ) * (rankKerD m (s - d) : ℚ) * (D_ZF : ℚ) +
      (q₀ : ℚ) * (ΔV : ℚ) * ((W / wY : ℕ) : ℚ) ≤
      (N : ℚ) * (((D_Z' : ℚ) + 1) * ((m : ℚ) * (m : ℚ) * δ)) := by
    have := mul_le_mul_of_nonneg_left hDZ_cond hNpos.le
    rw [mul_add, show (N : ℚ) * ((q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (ΔV : ℚ) / (N : ℚ)) =
      (q₀ : ℚ) * (ΔV : ℚ) * ((W / wY : ℕ) : ℚ) by field_simp [hNpos.ne']] at this
    linarith
  have hcardIdx : Fintype.card Idx = N := BinaryIRSProfile.card_index
  have hrk_le_s : ∀ i : Idx, rankKerD (m - k i) (s - d) ≤ rankKerD m s := fun i =>
    (rankKerD_mono_left (s - d) (Nat.sub_le m (k i))).trans (rankKerD_mono_right m (Nat.sub_le s d))
  have hrk_le_sd : ∀ i : Idx, rankKerD (m - k i) (s - d) ≤ rankKerD m (s - d) := fun i =>
    rankKerD_mono_left (s - d) (Nat.sub_le m (k i))
  have hsum_sd : (∑ i : Idx, (rankKerD (m - k i) (s - d) : ℚ)) ≤ (N : ℚ) * (rankKerD m (s - d) : ℚ) := by
    calc _ ≤ ∑ _i : Idx, (rankKerD m (s - d) : ℚ) := Finset.sum_le_sum fun i _ => by exact_mod_cast hrk_le_sd i
      _ = (Fintype.card Idx : ℚ) * (rankKerD m (s - d) : ℚ) := by simp
      _ = (N : ℚ) * (rankKerD m (s - d) : ℚ) := by rw [hcardIdx]
  have hsum_diff : (∑ i : Idx, ((rankKerD m s - rankKerD (m - k i) (s - d) : ℕ) : ℚ)) =
      (N : ℚ) * (rankKerD m s : ℚ) - ∑ i : Idx, (rankKerD (m - k i) (s - d) : ℚ) := by
    have hterm : ∀ i : Idx, ((rankKerD m s - rankKerD (m - k i) (s - d) : ℕ) : ℚ) =
        (rankKerD m s : ℚ) - (rankKerD (m - k i) (s - d) : ℚ) := fun i => Nat.cast_sub (hrk_le_s i)
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardIdx]
  have hgoalQ : ((Fintype.card Idx * rankKerD m s * (D_Z' + 1) + q₀ * ΔV * (W / wY) : ℕ) : ℚ) <
      ((ΔV * (D_Z' + 1) + (∑ i : Idx, rankKerD (m - k i) (s - d)) * (D_Z' - D_ZF + 1) : ℕ) : ℚ) := by
    rw [hcardIdx]
    push_cast
    rw [Nat.cast_sub hDZ_le]
    have hDZF0 : (0 : ℚ) ≤ (D_ZF : ℚ) := Nat.cast_nonneg _
    have hmul_sd := mul_le_mul_of_nonneg_right hsum_sd hDZF0
    rw [hsum_diff] at h2
    linarith
  exact ⟨D_Z', hDZ_le, hqW_le, hDZ'_le, by exact_mod_cast hgoalQ⟩

theorem card_le_of_quotient_surplus
    (u₀ u₁ : Idx → Fld) {d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen : ℕ}
    (hchk : checkPrice d m s cHiNum cHiDen δNum δDen q₀ = true)
    (hq₀ : q₀ = 1 ∨ q₀ = 2)
    (hd1 : 1 ≤ d) (hds : d ≤ s) (hm : 0 < m)
    (hcHiD : 0 < cHiDen) (hδNum : 0 < δNum) (hδDen : 0 < δDen)
    (hWF_lo : d * (wY - 1) ≤ W_F)
    (hWF_hi : (W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (f_coord : KerDIdx wY W_F d → Polynomial Fld)
    (hirr : Irreducible (liftCRat (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1)))
    (hFdeg : (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1).natDegree = d)
    (hFwdeg : wdeg wY (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) = W_F)
    (hf_wYZ : wYZ q₀ (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) ≤ D_ZF)
    (k : Idx → ℕ)
    (hk_exact : ∀ i : Idx,
      let Fi := ∑ e : KerDIdx wY W_F d, locC (f_coord e) * kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) e.1
      twOrdGE Fi (k i) ∧ (k i < m → ∃ p q, p + q = k i ∧ twCoeff Fi p q ≠ 0))
    (hsurp : (δNum : ℚ) / (δDen : ℚ) <
      vquotLbQ d m s ((W_F : ℚ) / (wY : ℚ)) - (∑ i : Idx, rankDiffQ d m s (k i)) / (N : ℚ))
    (S : Finset Fld) (P : Fld → Polynomial Fld) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (hFvan : ∀ z ∈ S, evalContact (evalZContact (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) z) (P z) = 0)
    (hcard : ∀ z ∈ S, A ≤ (Az z).card)
    (hmatch : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q₀ * u₁ i)
    (hbad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (hDZ : D_ZF ≤ 349) :
    (S.card : ℚ) ≤ (priceLimit d : ℚ) := by
  let Fpoly : ContactPoly (Polynomial Fld) := ∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1
  have hFne : Fpoly ≠ 0 := by
    intro h0; exact hirr.ne_zero (by change liftCRat Fpoly = 0; rw [h0, map_zero])
  -- Cap k at m for interpolation (preserving exactness at k_cap < m and rankDiffQ!)
  let k_cap : Idx → ℕ := fun i => min (k i) m
  have hrk_eq : ∀ i, rankDiffQ d m s (k_cap i) = rankDiffQ d m s (k i) := by
    intro i; unfold rankDiffQ k_cap
    have : m - min (k i) m = m - k i := by omega
    rw [this]
  have hsurp_cap : (δNum : ℚ) / (δDen : ℚ) <
      vquotLbQ d m s ((W_F : ℚ) / (wY : ℚ)) - (∑ i : Idx, rankDiffQ d m s (k_cap i)) / (N : ℚ) := by
    simpa only [hrk_eq] using hsurp
  obtain ⟨D_Z', hDZ_le, hqW_le, hDZ'_le, hsurp_int⟩ :=
    choose_DZ'_surplus d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen hm hds hcHiD hδNum hδDen hWF_hi k_cap hsurp_cap
  have hy_deg : ∀ i : Idx, (linePow u₀ u₁ q₀ i).natDegree ≤ q₀ := by
    intro i; unfold linePow
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simp)
  have hk_cap_ex : ∀ i : Idx,
      let Fi := ∑ e : KerDIdx wY W_F d, locC (f_coord e) * kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) e.1
      k_cap i ≤ m ∧ (k_cap i < m → twOrdGE Fi (k_cap i) ∧ ∃ p q, p + q = k_cap i ∧ twCoeff Fi p q ≠ 0) := by
    intro i; dsimp only [k_cap]
    refine ⟨Nat.min_le_right _ _, fun hlt => ?_⟩
    have hkm : k i < m := by omega
    have heq : min (k i) m = k i := Nat.min_eq_left hkm.le
    rw [heq]; exact ⟨(hk_exact i).1, (hk_exact i).2 hkm⟩
  obtain ⟨G, hGne, _, hGdeg, hGwdeg, _, hGZ, hndvd, hGvan, _, _, _, _⟩ :=
    exists_quotient_contact_interpolant_wtd_any BinaryIRSProfile.domain (linePow u₀ u₁ q₀)
      (by norm_num [wY]) hds hDZ_le hqW_le hy_deg f_coord hf_wYZ hFne hFdeg hFwdeg k_cap hk_cap_ex hsurp_int
  let Φ : Polynomial (Polynomial (Polynomial Fld)) := Polynomial.resultant Fpoly G d s
  have hΦne : Φ ≠ 0 := resultant_ne_zero_of_not_dvd Fpoly G d s hirr hFdeg hd1 hGdeg hGne hndvd
  have hWF_cHi : W_F ≤ ceilDivNat (cHiNum * wY) cHiDen := wf_le_ceilDivNat hcHiD hWF_hi
  have hWΦ_WF : P64Caps.Weighted.weightedSupportDegree Φ wY ≤
      d * (2 * A * m - 1) + s * (W_F - d * (wY - 1)) :=
    weightedSupportDegree_resultant_le Fpoly G wY W_F (2 * A * m - 1) d s (le_of_eq hFwdeg) hGwdeg hWF_lo
  have hWΦ : P64Caps.Weighted.weightedSupportDegree Φ wY ≤
      d * (2 * A * m - 1) + s * (ceilDivNat (cHiNum * wY) cHiDen - d * (wY - 1)) :=
    hWΦ_WF.trans (Nat.add_le_add_left (Nat.mul_le_mul_left s (Nat.sub_le_sub_right hWF_cHi _)) _)
  have hB : Φ.natDegree ≤
      (d * (2 * A * m - 1) + s * (ceilDivNat (cHiNum * wY) cHiDen - d * (wY - 1))) / wY :=
    (natDegree_le_weightedSupportDegree_div Φ wY (by norm_num [wY])).trans (Nat.div_le_div_right hWΦ)
  have hH : ∀ j a, ((Φ.coeff j).coeff a).natDegree ≤ d * D_Z' + s * D_ZF :=
    degZ_resultant_le Fpoly G d s D_ZF D_Z' (natDegree_Z_le_of_wYZ hf_wYZ) hGZ
  have hcurve : ∀ z ∈ S, triEval Φ z (P z) = 0 := by
    intro z hz
    have hGz : evalContact (evalZContact G z) (P z) = 0 := by
      refine hGvan A (by norm_num [A]; omega) z (P z) (hP z hz) (Az z) (hcard z hz) (fun i hi => ?_) (hFvan z hz)
      rw [(hmatch z hz i).mp hi]
      simp [linePow]; ring
    exact triEval_resultant_eq_zero Fpoly G d s (le_of_eq hFdeg) hGdeg (by omega) z (P z) (hFvan z hz) hGz
  have hDZQ : (D_ZF : ℚ) ≤ 349 := by exact_mod_cast hDZ
  have ht : (D_Z' : ℚ) ≤ (auxiliaryHeight d m s cHiNum cHiDen δNum δDen q₀ : ℚ) := by
    refine hDZ'_le.trans ?_
    unfold auxiliaryHeight interpolationWeight
    dsimp only
    rw [Nat.cast_max]
    apply max_le_max
    · push_cast
      exact add_le_add hDZQ le_rfl
    · refine (add_le_add ?_ (le_rfl : (1 : ℚ) ≤ 1)).trans (Nat.le_ceil _)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left hDZQ (Nat.cast_nonneg _)) le_rfl
  have htN : D_Z' ≤ auxiliaryHeight d m s cHiNum cHiDen δNum δDen q₀ := by exact_mod_cast ht
  have hHZ : ∀ j a, ((Φ.coeff j).coeff a).natDegree ≤
      d * auxiliaryHeight d m s cHiNum cHiDen δNum δDen q₀ + s * 349 := by
    intro j a
    exact (hH j a).trans (Nat.add_le_add (Nat.mul_le_mul_left d htN) (Nat.mul_le_mul_left s hDZ))
  have hq : 1 ≤ q₀ := by rcases hq₀ with rfl | rfl <;> decide
  exact (B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ q₀ hq Φ _ _ hΦne hB hHZ S P Az
    hP hcurve hcard (fun z hz i hi => (hmatch z hz i).mp hi) hbad).trans (of_decide_eq_true hchk).1


end ProximityPrize.SubmissionBinaryLower.B6410PointSurplus
