import ProximityPrize.SubmissionBinaryLower.GroupOfScalarListDeg23_6410
import ProximityPrize.SubmissionBinaryLower.ScalarFirst6430
import ProximityPrize.SubmissionBinaryLower.GroupOfLargeScalar6430
import ProximityPrize.SubmissionBinaryLower.ProtocolBridge6410
import ProximityPrize.SubmissionBinaryLower.GroupOfP64Light
import ProximityPrize.SubmissionBinaryLower.PurePricing6430
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6410CertsT3Part0
import ProximityPrize.SubmissionBinaryLower.QuadraticCase6410
import ProximityPrize.SubmissionBinaryLower.GroupOfCubicCaseS36410
import ProximityPrize.SubmissionBinaryLower.FactorAssemblyS36410

-- Source unit ScalarListComplete6410.lean
section UnitOfScalarListComplete6410
/-! Scalar list assembly based on the 64.19 scalar proof. The quartic branch
uses the 64.30 alphabet and gap payments, with jet pricing as an argument. -/
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410ScalarListComplete

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerD2 B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ cLiftZ_natDegree cLiftZ_wdeg
  cLiftZ_sum_kerDBasisPoly wdegBi_ge_natDegree_mul evalContact_contactDeriv)
open B6407HardScalarResidual (fits)
open B6407MixedTotal (three)
open B6410ScalarListHelpers
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem fits_eq (u : I → K) (P : K[X]) [DecidablePred fun i : I => P.eval (BinaryIRSProfile.domain i) = u i] :
    fits u P = Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i := by
  ext i; simp [fits]

/-! ### Part 1: Hard linear scalar factor (`d = 1`, hard quartic, `LowFits6410`) -/

private theorem hard_quartic_scalar_model (core : B6407NativeLabelAssembly.JetStabilizedPricing)
    {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀)
    (lo : 5242874 ≤ f.WF) (hiRat : (f.WF : ℚ) / (wY : ℚ) < 28 / 5)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (many : ∀ P ∈ S, A ≤ (fits u P).card)
    (roots : ∀ P ∈ S, evalContact F₀ P = 0)
    (shell : ∀ P ∈ S, LowFits6410 u P) :
    S.card ≤ 6_000_000_000_000 := by
  classical
  by_cases bigCharge : 352536 ≤ B6410GroupedAlphabet.twiceCharge f
  · exact (B6412ScalarAlphabet.grouped_alphabet_scalar_6412 f lift bigCharge S deg many roots).trans (by decide)
  have charge : B6407LabelAlphabet.charge f < 176268 := by
    unfold B6407LabelAlphabet.charge B6410GroupedAlphabet.twiceCharge at *
    omega
  have hi : f.WF < 5872020 := by
    have hw : (0 : ℚ) < (wY : ℚ) := by norm_num [wY]
    have hmul : (f.WF : ℚ) * 5 < 28 * (wY : ℚ) :=
      (div_lt_div_iff₀ hw (by norm_num : (0 : ℚ) < 5)).mp hiRat
    have hnat : f.WF * 5 < 28 * wY := by exact_mod_cast hmul
    norm_num [wY] at hnat
    omega
  let ultra : Prop := 420000 ≤ f.WF - 5242874 + 4 * B6407GateOrdinary.count f.k 0 + 2 * B6407GateOrdinary.count f.k 1
  let threshold : ℤ := if ultra then 32001 else (if f.WF < 5532875 then 61001 else 63001)
  have gt : threshold ≤ (if f.WF < 5532875 then 61001 else 63001) := by unfold threshold; split_ifs <;> decide
  let large := S.filter fun P => threshold ≤ G_val f.WF f.k (fits u P)
  let small := S.filter fun P => G_val f.WF f.k (fits u P) < threshold
  have largeBound : large.card ≤ 16000 := by
    by_cases hu : ultra
    · have profile : 420000 + 0 * BUltra0X42.orderCount f.k 3 ≤
          f.WF - 5242874 + 4 * BUltra0X42.orderCount f.k 0 + 2 * BUltra0X42.orderCount f.k 1 := by
        simpa only [ultra, B6407GateOrdinary.count, BUltra0X42.orderCount, zero_mul, Nat.add_zero] using hu
      exact (BUltra0X42.scalar_card_le_ordinate f lift lo hi large
        (fun P hP => deg P (Finset.mem_filter.mp hP).1)
        (fun P hP => many P (Finset.mem_filter.mp hP).1)
        (fun P hP => roots P (Finset.mem_filter.mp hP).1)
        (by omega) (by omega) profile (fun P hP => by simpa only [threshold, if_pos hu] using (Finset.mem_filter.mp hP).2)).trans (by decide)
    exact (B6430Large.scalar_card_le_ordinate f lift lo hi large
        (fun P hP => deg P (Finset.mem_filter.mp hP).1)
        (fun P hP => many P (Finset.mem_filter.mp hP).1)
        (fun P hP => roots P (Finset.mem_filter.mp hP).1)
        (fun P hP => by simpa only [threshold, if_neg hu] using (Finset.mem_filter.mp hP).2)).trans (by decide)
  have smallBound : small.card ≤ 5_400_000_000_000 :=
    small_gap_scalar_6430 core f lift lo hi charge small
      (fun P hP => deg P (Finset.mem_filter.mp hP).1)
      (fun P hP => many P (Finset.mem_filter.mp hP).1)
      (fun P hP => roots P (Finset.mem_filter.mp hP).1)
      (fun P hP => lt_of_lt_of_le (Finset.mem_filter.mp hP).2 gt)
      (fun hu P hP => by
        have hu' : ultra := hu
        simpa only [threshold, if_pos hu'] using (Finset.mem_filter.mp hP).2)
      (fun P hP => shell P (Finset.mem_filter.mp hP).1)
  have cover : S ⊆ large ∪ small := by
    intro P hP
    rcases lt_or_ge (G_val f.WF f.k (fits u P)) threshold with gap | gap
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, gap⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, gap⟩)
  exact (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add largeBound smallBound).trans (by decide)))

private theorem linear_scalar_6410 (core : B6407NativeLabelAssembly.JetStabilizedPricing) (u : I → K) (F₀ : ContactPoly K)
    (hirr : Irreducible F₀) (hD : contactDeriv F₀ = 0)
    (hdeg : F₀.natDegree = 1) (hW : wdeg wY F₀ ≤ 20709107)
    (T : Finset (K[X]))
    (hT : ∀ P ∈ T, P.natDegree ≤ wY ∧ A ≤ (fits u P).card ∧ evalContact F₀ P = 0)
    (shell : ∀ P ∈ T, LowFits6410 u P) :
    T.card ≤ 6_000_000_000_000 := by
  classical
  let W_F := wdeg wY F₀
  have hWF_hi : (W_F : ℚ) / (wY : ℚ) ≤ B6410CertsT1T2.cMax := by
    rw [div_le_iff₀ (by decide : (0 : ℚ) < wY)]
    have h : (W_F : ℚ) ≤ 20709107 := by exact_mod_cast hW
    norm_num [wY, B6410CertsT1T2.cMax]; linarith
  obtain ⟨f_coord, hF0_eq, _⟩ :=
    (mem_kerD_iff_exists_unique_coords (wY := wY) (W := W_F) (s := 1) (by norm_num [wY]) F₀).mp ⟨hD, le_of_eq hdeg, le_rfl⟩
  have hf1_ne : F₀.coeff 1 ≠ 0 := by
    rw [← hdeg, Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  have hWF_lo : 1 * (wY - 1) ≤ W_F := by
    have := B6401PointSurplus.wdegBi_coeff_le_of_wdeg (le_rfl : wdeg wY F₀ ≤ W_F) 1 hf1_ne; omega
  let Loc (i : I) : LocalPoly K :=
    ∑ e : KerDIdx wY W_F 1, locC (f_coord e) * kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1
  have hLoc_ne : ∀ i : I, Loc i ≠ 0 := fun i =>
    B6401PointSurplus.localShift_ne_zero (BinaryIRSProfile.domain i) (u i) f_coord (hF0_eq ▸ hirr.ne_zero)
  let k : I → ℕ := fun i => B6401PointSurplus.exactTwOrd (Loc i)
  have hvan : ∀ i, twOrdGE (Loc i) (k i) := fun i => B6401PointSurplus.twOrdGE_exactTwOrd (hLoc_ne i)
  have hdeg_lift : (cLiftZ F₀).natDegree = F₀.natDegree := cLiftZ_natDegree F₀
  have hirr_rat := B6401Main.irreducible_liftCRat_of_irred (B6402ScalarLift.irreducible F₀ hirr) (by rw [hdeg_lift]; omega)
  have hwdeg_lift : wdeg wY (cLiftZ F₀) = W_F := cLiftZ_wdeg
  have htw_lift := fun i r => htw_lift_const (W_F := W_F) (d := 1) u f_coord i r
  have hRes_ne_fn : 2 ≤ (F₀.coeff 1).natDegree →
      Polynomial.resultant (F₀.coeff 0) (F₀.coeff 1) (F₀.coeff 0).natDegree (F₀.coeff 1).natDegree ≠ 0 := by
    intro h2
    have hd1_lift : 1 ≤ ((cLiftZ F₀).coeff 1).natDegree := by
      have : ((cLiftZ F₀).coeff 1).natDegree = (F₀.coeff 1).natDegree := by
        unfold cLiftZ; simp only [Polynomial.coeff_map]
        exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
      omega
    have ⟨_, _, hresZ⟩ := B6401PointSurplus.resY_f0_f1_ne_zero_of_irred_deg1 (cLiftZ F₀) hirr_rat (by rw [hdeg_lift, hdeg]) hd1_lift
    intro h0; apply hresZ
    have hmap : Polynomial.resultant ((cLiftZ F₀).coeff 0) ((cLiftZ F₀).coeff 1)
        ((cLiftZ F₀).coeff 0).natDegree ((cLiftZ F₀).coeff 1).natDegree =
        (Polynomial.resultant (F₀.coeff 0) (F₀.coeff 1) (F₀.coeff 0).natDegree (F₀.coeff 1).natDegree).map Polynomial.C := by
      have hd0c : ((cLiftZ F₀).coeff 0).natDegree = (F₀.coeff 0).natDegree := by
        unfold cLiftZ; simp only [Polynomial.coeff_map]
        exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
      have hd1c : ((cLiftZ F₀).coeff 1).natDegree = (F₀.coeff 1).natDegree := by
        unfold cLiftZ; simp only [Polynomial.coeff_map]
        exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
      have hc0 : (cLiftZ F₀).coeff 0 = (F₀.coeff 0).map (Polynomial.mapRingHom Polynomial.C) := by
        unfold cLiftZ; simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      have hc1 : (cLiftZ F₀).coeff 1 = (F₀.coeff 1).map (Polynomial.mapRingHom Polynomial.C) := by
        unfold cLiftZ; simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      rw [hd0c, hd1c, hc0, hc1]
      exact Polynomial.resultant_map_map (F₀.coeff 0) (F₀.coeff 1)
        (F₀.coeff 0).natDegree (F₀.coeff 1).natDegree (Polynomial.mapRingHom Polynomial.C)
    rw [hmap, h0, Polynomial.map_zero]
  by_cases hT4 : (F₀.coeff 1).natDegree = 4 ∧ (F₀.coeff 0).natDegree ≤ 5 ∧ (W_F : ℚ) / (wY : ℚ) < 28 / 5
  · obtain ⟨hd1_4, hd0_5, hWF_28⟩ := hT4
    have hWF_5lo : 5242874 ≤ W_F := by
      have hw1 : wdegBi wY (F₀.coeff 1) + (wY - 1) ≤ W_F := by
        simpa only [one_mul] using B6401PointSurplus.wdegBi_coeff_le_of_wdeg (le_rfl : wdeg wY F₀ ≤ W_F) 1 hf1_ne
      have h1 := wdegBi_ge_natDegree_mul wY (F₀.coeff 1) hf1_ne
      rw [hd1_4] at h1
      have hw : wY = 1048575 := rfl; rw [hw] at hw1 h1; omega
    let fc : KerDIdx wY W_F 1 → K[X] := fun e => Polynomial.C (f_coord e)
    let F : ContactPoly K[X] := cLiftZ F₀
    have hF_eq : F = ∑ e, cC (fc e) * kerDBasisPoly e.1 := by rw [← cLiftZ_sum_kerDBasisPoly, ← hF0_eq]
    have hinv : contactDeriv F = 0 := by
      apply ((mem_kerD_iff_exists_unique_coords (wY := wY) (W := W_F) (s := 1) (by decide) F).mpr ?_).1
      refine ⟨fc, hF_eq, ?_⟩
      intro c hc; funext e
      rw [← B6402SeedCoordinates.coord_sum (by decide : 0 < wY) c e, ← hc, hF_eq,
        B6402SeedCoordinates.coord_sum (by decide : 0 < wY)]
    have hdeg_all : ∀ j, (F.coeff j).natDegree ≤ 5 := by
      intro j
      have hcj : (F.coeff j).natDegree = (F₀.coeff j).natDegree := by
        unfold F cLiftZ; simp only [Polynomial.coeff_map]
        exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
      rw [hcj]
      rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
      · exact hd0_5
      · omega
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F₀.natDegree < j)]; simp
    have hquart : (F.coeff 1).natDegree = 4 := by
      have hcj : (F.coeff 1).natDegree = (F₀.coeff 1).natDegree := by
        unfold F cLiftZ; simp only [Polynomial.coeff_map]
        exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
      rw [hcj, hd1_4]
    have line (i : I) : linePow u (fun _ => 0) 1 i = Polynomial.C (u i) := by simp [linePow]
    have hqz : wYZ 1 F ≤ 1811 := by
      have h1 : wYZ 0 F = 0 := B6402ScalarLift.constant_height F₀
      have h2 : wYZ 1 F ≤ 194 := by
        rw [hF_eq]
        apply wYZ_sum_kerDBasisPoly_le (by decide : 0 < wY) fc
        intro e _
        have grade := B6402Moments.global_grade_le wY W_F 1 (by decide) e
        unfold B6402SeedCoordinates.grade at grade
        have room : W_F / (wY - 1) ≤ 194 := (Nat.div_le_div_right hW).trans (by decide : 20709107 / (wY - 1) ≤ 194)
        simp only [fc, Polynomial.natDegree_C, zero_add, one_mul]
        clear * - grade room; omega
      exact h2.trans (by decide)
    have hloc_eq (i : I) :
        B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u (fun _ => 0) 1 i) fc =
        ∑ e : KerDIdx wY W_F 1, locC (Polynomial.C (f_coord e)) *
          kerDLocalPoly (Polynomial.C (BinaryIRSProfile.domain i)) (Polynomial.C (u i)) e.1 := by
      rw [line i]; rfl
    let f : Model u (fun _ => 0) 1 := {
      WF := W_F, fc := fc, F := F, eq := hF_eq, fw := hwdeg_lift, qz := hqz,
      slope := hdeg_lift.trans hdeg, invariant := hinv,
      irreducible := B6402ScalarLift.irreducible F₀ hirr, lifted := hirr_rat,
      degree := hdeg_all, quartic := hquart, k := k,
      ord := fun i => (hloc_eq i).symm ▸ (htw_lift i (k i)).1 (hvan i),
      exactOrd := fun i => (hloc_eq i).symm ▸
        (htw_lift i (k i)).2 (B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i)),
      lower := (by decide : wY - 1 ≤ 5242874).trans hWF_5lo }
    exact hard_quartic_scalar_model core f rfl hWF_5lo hWF_28 T
      (fun P hP => (hT P hP).1) (fun P hP => (hT P hP).2.1) (fun P hP => (hT P hP).2.2) shell
  · by_cases hemp : T.Nonempty
    · obtain ⟨P₀, hP₀⟩ := hemp
      obtain ⟨c, hmpos, hs1, hcHiD, hδN, hδD, hc_hi, hsurp, hchk1, _⟩ :=
        B6410CertsT1T2.t1_surplus_of_point f_coord u k hvan P₀ (hT P₀ hP₀).1 (fits u P₀)
          (hT P₀ hP₀).2.1 (fun i hi => (Finset.mem_filter.mp hi).2)
          (by rw [← hF0_eq]; exact (hT P₀ hP₀).2.2) (by rw [← hF0_eq]; exact hf1_ne) hWF_hi
          (by rw [← hF0_eq]; exact hRes_ne_fn) (by rw [← hF0_eq]; exact hT4)
      have hlift_eq : ∑ e : KerDIdx wY W_F 1, cC (Polynomial.C (f_coord e)) * kerDBasisPoly e.1 = cLiftZ F₀ := by
        rw [← cLiftZ_sum_kerDBasisPoly, ← hF0_eq]
      have hpos : (0 : ℚ) < (c.δNum : ℚ) / (c.δDen : ℚ) := div_pos (by exact_mod_cast hδN) (by exact_mod_cast hδD)
      exact (card_le_of_degZ_zero_surplus_6410 u hchk1 le_rfl hs1 hmpos hcHiD hWF_lo hc_hi f_coord
        (by rw [hlift_eq]; exact hirr_rat) (by rw [hlift_eq, hdeg_lift, hdeg])
        (by rw [hlift_eq, hwdeg_lift]) k
        (fun i => ⟨(htw_lift i (k i)).1 (hvan i), fun _ =>
          (htw_lift i (k i)).2 (B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i))⟩)
        (hpos.trans hsurp) T (fun P hP => ⟨(hT P hP).1, (hT P hP).2.1, by rw [← hF0_eq]; exact (hT P hP).2.2⟩)).trans
        (by decide)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; omega

/-! ### Part 2: Nonzero contact derivative scalar roots (`≤ 140`) & Full `scalar_list_6410` -/

private theorem card_roots_contactDeriv_ne_zero {F₀ : ContactPoly K}
    (hirr : Irreducible F₀) (hd1 : 1 ≤ F₀.natDegree) (hd3 : F₀.natDegree ≤ 3)
    (hW : wdeg wY F₀ ≤ 20709107) (hDne : contactDeriv F₀ ≠ 0)
    (T : Finset (K[X])) (hT : ∀ P ∈ T, evalContact F₀ P = 0) :
    T.card ≤ 140 := by
  classical
  have hwY1 : 1 ≤ wY := by norm_num [wY]
  have hndvd : ¬ F₀ ∣ contactDeriv F₀ := by
    rw [dvd_contactDeriv_iff wY hwY1 hirr.ne_zero]; exact hDne
  let dF := F₀.natDegree
  let dD := (contactDeriv F₀).natDegree
  have hdD_le : dD ≤ 4 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
    rw [coeff_contactDeriv]
    have hk1 : F₀.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hk2 : F₀.coeff (k - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [hk1, hk2, B6401FactorBound.dXBi_zero, Polynomial.derivative_zero, ite_self, add_zero]
  let R_el : BiPoly K := Polynomial.resultant F₀ (contactDeriv F₀) dF dD
  have hRel_ne : R_el ≠ 0 := by
    have hprim : F₀.IsPrimitive := hirr.isPrimitive (by omega)
    let ι : BiPoly K →+* FractionRing (BiPoly K) := algebraMap (BiPoly K) (FractionRing (BiPoly K))
    have hι : Function.Injective ι := IsFractionRing.injective (BiPoly K) (FractionRing (BiPoly K))
    have hirrK : Irreducible (F₀.map ι) := hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
    have hndvdK : ¬ F₀.map ι ∣ (contactDeriv F₀).map ι := fun h =>
      hndvd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
    have hcop : IsCoprime (F₀.map ι) ((contactDeriv F₀).map ι) := by
      refine EuclideanDomain.isCoprime_of_dvd (x := F₀.map ι) (y := (contactDeriv F₀).map ι) (fun h => hirrK.ne_zero h.1) ?_
      intro p hp _ hpF hpD
      rcases hpF with ⟨q, hq⟩
      rcases hirrK.isUnit_or_isUnit hq with hu | hqu
      · exact hp hu
      · rcases hqu with ⟨u, hu⟩
        exact hndvdK (dvd_trans (⟨(u⁻¹ : _), by rw [hq, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩ : F₀.map ι ∣ p) hpD)
    intro h0
    have hresK : Polynomial.resultant (F₀.map ι) ((contactDeriv F₀).map ι)
        (F₀.map ι).natDegree ((contactDeriv F₀).map ι).natDegree = 0 := by
      rw [Polynomial.natDegree_map_eq_of_injective hι, Polynomial.natDegree_map_eq_of_injective hι,
        Polynomial.resultant_map_map]
      change ι R_el = 0; rw [h0, map_zero]
    exact Polynomial.resultant_ne_zero _ _ hcop hresK
  have hRel_eval : ∀ P ∈ T, R_el.eval P = 0 := by
    intro P hP
    have hFP : evalContact F₀ P = 0 := hT P hP
    have hDP : evalContact (contactDeriv F₀) P = 0 := by
      rw [evalContact_contactDeriv, hFP, Polynomial.derivative_zero]
    let ψ : BiPoly K →+* RatFunc K := (algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.evalRingHom P)
    have hψ_inj : Function.Injective (algebraMap (Polynomial K) (RatFunc K)) :=
      IsFractionRing.injective (Polynomial K) (RatFunc K)
    apply hψ_inj; rw [map_zero]
    change ψ R_el = 0
    rw [show ψ R_el = Polynomial.resultant (F₀.map ψ) ((contactDeriv F₀).map ψ) dF dD from
      (Polynomial.resultant_map_map F₀ (contactDeriv F₀) dF dD ψ).symm]
    refine P64Resultant.fixed_resultant_eq_zero_of_common_root
      (y := algebraMap (Polynomial K) (RatFunc K) P.derivative)
      Polynomial.natDegree_map_le Polynomial.natDegree_map_le (by omega) ?_ ?_
    · have hcomm : (F₀.map ψ).eval (algebraMap (Polynomial K) (RatFunc K) P.derivative) =
          algebraMap (Polynomial K) (RatFunc K) (evalContact F₀ P) := by
        unfold evalContact ψ; rw [← Polynomial.map_map, Polynomial.eval_map_apply]
      simpa [hFP] using hcomm
    · have hcomm : ((contactDeriv F₀).map ψ).eval (algebraMap (Polynomial K) (RatFunc K) P.derivative) =
          algebraMap (Polynomial K) (RatFunc K) (evalContact (contactDeriv F₀) P) := by
        unfold evalContact ψ; rw [← Polynomial.map_map, Polynomial.eval_map_apply]
      simpa [hDP] using hcomm
  have hRel_deg : R_el.natDegree ≤ 140 := by
    have hW_D : wdeg wY (contactDeriv F₀) ≤ 20709107 := by
      have h1 := wdeg_contactDeriv_add_one_le wY hwY1 F₀ hDne; omega
    have hdeg_coeff : ∀ (Q : ContactPoly K), wdeg wY Q ≤ 20709107 → ∀ k, (Q.coeff k).natDegree ≤ 19 := by
      intro Q hWQ k
      by_cases hk : Q.coeff k = 0
      · simp [hk]
      · have h1 := B6401PointSurplus.wdegBi_le_of_wdeg_coeff hWQ k
        have h2 := wdegBi_ge_natDegree_mul wY (Q.coeff k) hk
        have hle := h2.trans h1
        have hw : wY = 1048575 := rfl; rw [hw] at hle; omega
    unfold R_el Polynomial.resultant
    rw [Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
    dsimp only [Function.comp_apply]
    have hsmul : ∀ (u : ℤˣ) (p : BiPoly K), (u • p).natDegree ≤ p.natDegree := fun u p => by
      rw [Units.smul_def]; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    refine (hsmul _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    calc ∑ i : Fin (dF + dD), (Polynomial.sylvester F₀ (contactDeriv F₀) dF dD (σ i) i).natDegree
        ≤ ∑ _i : Fin (dF + dD), 19 := by
          apply Finset.sum_le_sum; intro i _
          simp only [Polynomial.sylvester, Matrix.of_apply]
          refine Fin.addCases (fun r => ?_) (fun r => ?_) i
          · simp only [Fin.addCases_left]; split_ifs
            · exact hdeg_coeff _ hW_D _
            · simp
          · simp only [Fin.addCases_right]; split_ifs
            · exact hdeg_coeff F₀ hW _
            · simp
      _ = (dF + dD) * 19 := by simp
      _ ≤ 140 := by omega
  exact (card_roots_biPoly_le hRel_ne T hRel_eval).trans hRel_deg

private theorem low_scalar_list_6410 (core : B6407NativeLabelAssembly.JetStabilizedPricing) (u : I → K) (T : Finset (K[X]))
    (hT : ∀ P ∈ T, P.natDegree ≤ wY ∧ A ≤ (fits u P).card)
    (shell : ∀ P ∈ T, LowFits6410 u P) :
    T.card ≤ 18_000_000_000_019 := by
  classical
  obtain ⟨Q0, hQ0_ne, hQ0_deriv, hQ0_deg, hQ0_wdeg, interpolate⟩ := B6430ScalarFirst.scalar_first u
  have hQ0_van : ∀ P ∈ T, evalContact Q0 P = 0 := fun P hP =>
    interpolate P ⟨(hT P hP).1, by rw [← fits_eq u P]; exact (hT P hP).2⟩
  let facs := UniqueFactorizationMonoid.normalizedFactors Q0
  let facs0 := facs.filter fun F => F.natDegree = 0
  let facs1 := facs.filter fun F => 1 ≤ F.natDegree
  have hfacs_split : facs = facs0 + facs1 := by
    ext F; simp only [facs0, facs1, Multiset.count_add, Multiset.count_filter]
    by_cases h0 : F.natDegree = 0
    · simp [h0]
    · simp [h0, show 1 ≤ F.natDegree by omega]
  obtain ⟨uQ, huQ⟩ := UniqueFactorizationMonoid.prod_normalizedFactors (a := Q0) hQ0_ne
  have hQ0_fac : facs0.prod * facs1.prod * (uQ : ContactPoly K) = Q0 := by
    rw [← Multiset.prod_add, ← hfacs_split]; exact huQ
  have hfacs0_deg0 : facs0.prod.natDegree = 0 := by
    have hgen : ∀ m : Multiset (ContactPoly K), (∀ F ∈ m, F.natDegree = 0) → m.prod.natDegree = 0 := by
      intro m; induction m using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
          intro h; rw [Multiset.prod_cons]
          exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
            (by rw [h a (Multiset.mem_cons_self a s), ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))]))
    exact hgen facs0 fun F hF => (Multiset.mem_filter.mp hF).2
  let G0 : BiPoly K := facs0.prod.coeff 0
  have hfacs0_eq : facs0.prod = Polynomial.C G0 := Polynomial.eq_C_of_natDegree_eq_zero hfacs0_deg0
  have hG0_ne : G0 ≠ 0 := fun h0 => hQ0_ne (by rw [← hQ0_fac, hfacs0_eq, h0, map_zero, zero_mul, zero_mul])
  have hG0_deg : G0.natDegree ≤ 19 := by
    have hdvd0 : Polynomial.C G0 ∣ Q0 := ⟨facs1.prod * (uQ : ContactPoly K), by rw [← hQ0_fac, hfacs0_eq]; ring⟩
    rcases hdvd0 with ⟨R0, hR0⟩
    have hR0_ne : R0 ≠ 0 := fun h0 => hQ0_ne (by rw [hR0, h0, mul_zero])
    have hwG : wdeg wY (Polynomial.C G0) ≤ B6430ScalarFirst.weight := by
      have h1 := wdeg_mul wY (Polynomial.C_ne_zero.mpr hG0_ne) hR0_ne; rw [← hR0] at h1; omega
    have hlead : G0.coeff G0.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hG0_ne
    let i := (G0.coeff G0.natDegree).natDegree
    have hmon : (((Polynomial.C G0 : ContactPoly K).coeff 0).coeff G0.natDegree).coeff i ≠ 0 := by
      simpa only [Polynomial.coeff_C_zero, i, Polynomial.coeff_natDegree] using
        Polynomial.leadingCoeff_ne_zero.mpr hlead
    have hle := (wdeg_le_iff wY B6430ScalarFirst.weight (Polynomial.C G0)).mp hwG 0 G0.natDegree i hmon
    change i + G0.natDegree * 1048575 + 0 * (1048575 - 1) ≤ 20709107 at hle; omega
  have hdegrees : ∑ F ∈ facs1.toFinset, F.natDegree ≤ 3 := by
    have hsum : ∀ m : Multiset (ContactPoly K), (∀ F ∈ m, Irreducible F) →
        (∑ F ∈ m.toFinset, F.natDegree) ≤ m.prod.natDegree := by
      intro m; induction m using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
          intro h
          have ha := h a (Multiset.mem_cons_self a s)
          have hs : ∀ x ∈ s, Irreducible x := fun x hx => h x (Multiset.mem_cons_of_mem hx)
          have hs_ne : s.prod ≠ 0 := Multiset.prod_ne_zero (s := s) fun h0 => (hs 0 h0).ne_zero rfl
          rw [Multiset.toFinset_cons, Multiset.prod_cons, Polynomial.natDegree_mul ha.ne_zero hs_ne]
          have bound := ih hs
          by_cases hm : a ∈ s.toFinset
          · rw [Finset.insert_eq_of_mem hm]; omega
          · rw [Finset.sum_insert hm]; omega
    have h1 := hsum facs1 fun F hF => UniqueFactorizationMonoid.irreducible_of_normalized_factor F
      (Multiset.mem_filter.mp hF).1
    have hf1_ne : facs1.prod ≠ 0 := fun h0 => hQ0_ne (by rw [← hQ0_fac, h0, mul_zero, zero_mul])
    have hf0_ne : facs0.prod ≠ 0 := fun h0 => hQ0_ne (by rw [← hQ0_fac, h0, zero_mul, zero_mul])
    have hprod_deg : facs1.prod.natDegree ≤ Q0.natDegree := by
      rw [← hQ0_fac, Polynomial.natDegree_mul (mul_ne_zero hf0_ne hf1_ne) uQ.ne_zero,
        Polynomial.natDegree_mul hf0_ne hf1_ne]; omega
    omega
  have hT_cover : T ⊆ (T.filter fun P => G0.eval P = 0) ∪
      facs1.toFinset.biUnion (fun F0 => T.filter fun P => evalContact F0 P = 0) := by
    intro P hP
    have h0 := hQ0_van P hP
    rw [← hQ0_fac, evalContact_mul, evalContact_mul, hfacs0_eq] at h0
    have hu_ne : evalContact (uQ : ContactPoly K) P ≠ 0 := by
      rcases uQ.isUnit with ⟨v, hv⟩; intro h0'
      have h1 : evalContact (1 : ContactPoly K) P = 0 := by
        have hv1 := congrArg (fun q => evalContact q P) v.mul_inv
        rw [evalContact_mul, hv, h0', zero_mul] at hv1; exact hv1.symm
      have : evalContact (1 : ContactPoly K) P = 1 := by unfold evalContact; simp
      rw [this] at h1; exact one_ne_zero h1
    have h01 := (mul_eq_zero.mp h0).resolve_right hu_ne
    rcases mul_eq_zero.mp h01 with hG | hFprod
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by simpa [evalContact] using hG⟩)
    · have hex : ∃ F0 ∈ facs1, evalContact F0 P = 0 := by
        have hgen : ∀ m : Multiset (ContactPoly K), evalContact m.prod P = 0 → ∃ F0 ∈ m, evalContact F0 P = 0 := by
          intro m; induction m using Multiset.induction_on with
          | empty => intro h; unfold evalContact at h; simp at h
          | cons a s ih =>
              intro h; rw [Multiset.prod_cons, evalContact_mul] at h
              rcases mul_eq_zero.mp h with ha | hs
              · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
              · obtain ⟨F0, hF0, hev⟩ := ih hs; exact ⟨F0, Multiset.mem_cons_of_mem hF0, hev⟩
        exact hgen facs1 hFprod
      obtain ⟨F0, hF0, hev⟩ := hex
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F0, Multiset.mem_toFinset.mpr hF0,
        Finset.mem_filter.mpr ⟨hP, hev⟩⟩)
  have hfac_bound : ∀ F0 ∈ facs1.toFinset,
      (T.filter fun P => evalContact F0 P = 0).card ≤ 6_000_000_000_000 * F0.natDegree := by
    intro F0 hF0
    have hF0_mem : F0 ∈ facs1 := Multiset.mem_toFinset.mp hF0
    have hirr : Irreducible F0 := UniqueFactorizationMonoid.irreducible_of_normalized_factor F0 (Multiset.mem_filter.mp hF0_mem).1
    have hd1 : 1 ≤ F0.natDegree := (Multiset.mem_filter.mp hF0_mem).2
    have hdvd : F0 ∣ Q0 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_filter.mp hF0_mem).1
    rcases hdvd with ⟨Q', hQ'⟩
    have hQ'_ne : Q' ≠ 0 := fun h0 => hQ0_ne (by rw [hQ', h0, mul_zero])
    have hd3 : F0.natDegree ≤ 3 := by
      have h := Polynomial.natDegree_mul hirr.ne_zero hQ'_ne; rw [← hQ'] at h; omega
    have hWF : wdeg wY F0 ≤ 20709107 := by
      have h := wdeg_mul wY hirr.ne_zero hQ'_ne; rw [← hQ'] at h
      change wdeg wY Q0 ≤ 20709107 at hQ0_wdeg; omega
    let U := T.filter fun P => evalContact F0 P = 0
    have hU : ∀ P ∈ U, P.natDegree ≤ wY ∧ A ≤ (fits u P).card ∧ evalContact F0 P = 0 := fun P hP =>
      ⟨(hT P (Finset.mem_filter.mp hP).1).1, (hT P (Finset.mem_filter.mp hP).1).2, (Finset.mem_filter.mp hP).2⟩
    by_cases hDF : contactDeriv F0 ≠ 0
    · have hc := card_roots_contactDeriv_ne_zero hirr hd1 hd3 hWF hDF U (fun P hP => (hU P hP).2.2)
      have hmul : 6_000_000_000_000 ≤ 6_000_000_000_000 * F0.natDegree := Nat.le_mul_of_pos_right _ hd1
      change U.card ≤ 6_000_000_000_000 * F0.natDegree
      omega
    · push Not at hDF
      rcases (show F0.natDegree = 1 ∨ F0.natDegree = 2 ∨ F0.natDegree = 3 by omega) with hd | hd | hd
      · rw [hd, mul_one]
        exact linear_scalar_6410 core u F0 hirr hDF hd hWF U hU (fun P hP => shell P (Finset.mem_filter.mp hP).1)
      · rw [hd]
        exact (quadratic_scalar_6410 u F0 hirr hDF hd hWF U hU).trans (by decide)
      · rw [hd]
        exact (cubic_scalar_6410 u F0 hirr hDF hd hWF U hU).trans (by decide)
  have hconst : (T.filter fun P => G0.eval P = 0).card ≤ 19 :=
    (card_roots_biPoly_le hG0_ne _ (fun P hP => (Finset.mem_filter.mp hP).2)).trans hG0_deg
  have hpositive :
      (facs1.toFinset.biUnion fun F => T.filter fun P => evalContact F P = 0).card ≤
        6_000_000_000_000 * 3 := by
    calc _ ≤ ∑ F ∈ facs1.toFinset, (T.filter fun P => evalContact F P = 0).card := Finset.card_biUnion_le
      _ ≤ ∑ F ∈ facs1.toFinset, 6_000_000_000_000 * F.natDegree := Finset.sum_le_sum hfac_bound
      _ = 6_000_000_000_000 * (∑ F ∈ facs1.toFinset, F.natDegree) := (Finset.mul_sum _ _ _).symm
      _ ≤ 6_000_000_000_000 * 3 := Nat.mul_le_mul_left _ hdegrees
  exact (Finset.card_le_card hT_cover).trans
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add hconst hpositive).trans (by norm_num)))

theorem scalar_list_at_1480504 (core : B6407NativeLabelAssembly.JetStabilizedPricing) :
    B6430ScalarFirst.ScalarListBound 18_000_000_003_421 := by
  intro u S agrees
  classical
  let low := S.filter fun P => LowFits6410 u P
  let high := S.filter fun P => ¬ LowFits6410 u P
  have upper : high.card ≤ 3402 := high_list_johnson u high
    (fun P hP => (agrees P (Finset.mem_filter.mp hP).1).1)
    (fun P hP => Nat.le_of_not_gt (Finset.mem_filter.mp hP).2)
  have lower : low.card ≤ 18_000_000_000_019 := low_scalar_list_6410 core u low
    (fun P hP => ⟨(agrees P (Finset.mem_filter.mp hP).1).1, by
      rw [fits_eq u P]; exact (agrees P (Finset.mem_filter.mp hP).1).2⟩)
    (fun P hP => (Finset.mem_filter.mp hP).2)
  have cover : S ⊆ low ∪ high := by
    intro P hP
    by_cases h : LowFits6410 u P
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h⟩)
  have tot := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add lower upper))
  omega

/-- The scalar-list bound consumed by the protocol bridge. -/
theorem scalar_list_6410 (core : B6407NativeLabelAssembly.JetStabilizedPricing) :
    B6410Protocol.ScalarListBound 18_000_000_003_421 := by
  intro u S agrees
  apply scalar_list_at_1480504 core u S
  intro P hP
  exact ⟨(agrees P hP).1,
    (show B6430ScalarFirst.agreement ≤ B6410Radius.agreement by decide).trans (agrees P hP).2⟩

end ProximityPrize.SubmissionBinaryLower.B6410ScalarListComplete
end UnitOfScalarListComplete6410

-- Source unit ProtocolComplete6410.lean
section UnitOfProtocolComplete6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped NNReal

/-- Unrounded numerator for the two extractor terms on the entire interval. -/
theorem exactGamma (r : ℝ≥0) (edge : (2097152 : ℝ) * (r : ℝ) < 617931) :
    ToyProblem.certifiedGammaError BinaryIRSProfile.code r ≤
      (18_405_020_000_000_003_421 : ℝ≥0) / 2 ^ (192 : ℕ) := by
  have core : B6407NativeLabelAssembly.JetStabilizedPricing := B6407NativeLabelAssembly.native_pricing6430
  have hquad : B6410FactorCases.QuadraticCount 5_000_000_000_000_000_000 := by
    intro u₀ u₁ F hirr hD hdeg hf1 hW hZ S P Az hP hmatch hvan
    exact B6410QuadraticCase.quadratic u₀ u₁ F hirr hD hdeg hf1 hW hZ S P Az hP hmatch hvan
  have hcubic : B6410FactorCases.CubicCount 5_000_000_000_000_000 := B6410CubicCase.cubic
  have hLine := B6410FactorAssembly.line_bound_of_factors
    (B6410FactorCases.positive_s3 (B6410LinearComplete.linear_bound_6410 core)
      hquad hcubic (by decide) (by decide))
  have cap := B6410Protocol.uniformGamma r edge (by decide +kernel :
    B6410FactorAssembly.lineCap 6_135_000_000_000_000_000 12_270_000_000_000_000_000
      5_000_000_000_000_000_000 5_000_000_000_000_000 + 18_000_000_003_421 ≤ 2 ^ 64)
    hLine (B6410ScalarListComplete.scalar_list_6410 core)
  rw [show B6410FactorAssembly.lineCap 6_135_000_000_000_000_000 12_270_000_000_000_000_000
      5_000_000_000_000_000_000 5_000_000_000_000_000 + 18_000_000_003_421 =
        18_405_020_000_000_003_421 by decide +kernel] at cap
  simpa only [Nat.cast_ofNat] using cap

/-- Every rational radius in the certified part of this Hamming step. -/
theorem interval (a b : ℕ) (start : B6410Radius.radius ≤ claimedRadius a b)
    (edge : (2097152 : ℝ) * (claimedRadius a b : ℝ) < 617931) :
    ProtocolClaim 6446 a b where
  admissible := by
    refine ⟨lt_of_lt_of_le B6410Radius.admissible.1 start, ?_⟩
    have h : (claimedRadius a b : ℝ) < (617931 : ℝ)/2097152 := by linarith
    have h' : claimedRadius a b < (617931 : ℝ≥0)/2097152 := by exact_mod_cast h
    exact h'.trans (by norm_num [BinaryIRSProfile.minRelativeDistance])
  reduction := by
    have bound := exactGamma _ edge
    have hc : ReedSolomon.Interleaved.irsCode BinaryIRSProfile.domain
        BinaryIRSProfile.totalDimension BinaryIRSProfile.interleaving = BinaryIRSProfile.code := rfl
    rw [ToyProblem.Impl.IRS.certifiedGammaError, hc]
    exact bound.trans (by norm_num [reductionTarget, ProximityGap.prizeThreshold, div_le_iff₀])
  score := by
    exact (pow_le_pow_left₀ zero_le (tsub_le_tsub_left start (1 : ℝ≥0))
      BinaryIRSProfile.repetitions).trans B6410Radius.score

end ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete
end UnitOfProtocolComplete6410
