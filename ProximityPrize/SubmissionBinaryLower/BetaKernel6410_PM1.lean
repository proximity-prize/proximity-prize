import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_Common
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_MatchPM1
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1Connected
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM1_6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open BetaKernel BetaKernel6410 BetaKernel.NativeTypes BetaKernel.Table
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] BetaKernel6410.PM1.rows positiveBeta1.rows

/-! ### Model PM1 (`BetaKernel6410.PM1`) -/

private theorem realizePM1Cuts (x : ℕ → ℚ) (v : Fin 49 → ℚ)
    (hx : x 0=1) (coord : ∀ j : Fin 49, x (684+j.val)=v j)
    (tab : RowSatLe v bRow62) (weight : 5242874*x 0+(1*x 1+(-1048575*x 732+0))=0) :
    Satisfies BetaKernel6410.PM1.tableCuts x := by
  intro i hi
  change i<2 at hi
  interval_cases i
  · norm_num [B6407Table4Common.RowSatLe, B6407Table4Common.evalRow, bRow62,
      B6407IntFarkas.BASE_DEN, B6401Params.N] at tab
    change -15 * x 0 + (2621440 * x 693 + (1048576 * x 694 +
      (-524288 * x 695 + (-524288 * x 696 + (1048576 * x 700 + (-2097152 * x 701 + 0)))))) ≤ 0
    rw [hx, show x 693 = v 9 from coord 9, show x 694 = v 10 from coord 10, show x 695 = v 11 from coord 11, show x 696 = v 12 from coord 12, show x 700 = v 16 from coord 16, show x 701 = v 17 from coord 17]
    linarith only [tab]
  · exact weight

theorem native_pm1_excluded_6410 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {s : KerD45Syzygy d.D} (p0 : s.P0 = 0) {p Q r : Fld[X]}
    (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (F : NativeRootLevel data) (level : F.j = 2)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 42731)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 119077)
    (denDegree : ℕ) (stable : J0Ledger.taxDegree d.D = denDegree)
    (unpaid : ¬B6413ThirdMarkedB.Long.AffinePassFor f denDegree true) : False := by
  have e : F.modeledOrder = positiveModeOrder 1 := by
    unfold NativeRootLevel.modeledOrder; rw [level]; decide
  let B := PositiveLedger.native data G (fun i => (low.orderCap i).trans (by decide)) F 1 e
  have hm : B.mode = 1 := rfl
  have gate := (native_representative_beta_gates d low geom).2
  have m21 := native_M21_nonzero_of_middle s G.middle gate
  have sub : (nativeFiniteOneSites d.D).card ≤ d.D.n1 := finiteOne_le_n1 d.D
  have ta : 6 * (d.D.n0 : ℤ) + 3 * ((d.D.n1 : ℤ) - J0Ledger.finiteOneCount d.D) ≤ 42731 := by
    have h := Int.ofNat_le.mpr tangent
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub sub] at h
    exact h
  have al : (J0Ledger.finiteOneCount d.D : ℤ) + 2 * J0Ledger.exceptionalCount d.D + 6 * d.D.n3 ≤ 119077 := by
    exact_mod_cast alphabet
  have tax := j0_native_tax d low geom s p0 G.middle
  let kd := mkKerD45KData s p0 m21
  let x := PositivePoint1.actual B hm kd
  have hx : x 0 = 1 := PositivePoint1.actual_zero B hm kd
  have c1 : x 1 = (j0Weight d.D : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 1 (by decide)]; rfl
  have c10 : x 10 = (d.D.n0 : ℚ) + d.D.n1 := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 10 (by decide)]; rfl
  have c10z : x 10 = ((d.D.n0 : ℤ) : ℚ) + ((d.D.n1 : ℤ) : ℚ) := by rw [c10, Int.cast_natCast, Int.cast_natCast]
  have cn0 : x 673 = (d.D.n0 : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 673 (by decide)]; rfl
  have cn3 : x 674 = (d.D.n3 : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 674 (by decide)]; rfl
  have cf1 : x 675 = (J0Ledger.finiteOneCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 675 (by decide)]; rfl
  have cE : x 676 = (J0Ledger.exceptionalCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 676 (by decide)]; rfl
  have cn1 : x 679 = (d.D.n1 : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 679 (by decide)]; rfl
  have ctau : x 682 = (J0Ledger.taxDegree d.D : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 682 (by decide)]; rfl
  have hfail := longPassB_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaid)
  have hsat : BetaKernel6410.Satisfies BetaKernel6410.PM1.rows x := by
    intro i hi
    have hsz10 := BetaKernel6410RowMatch.pm1_size10
    have hsz7 := BetaKernel6410RowMatch.pm1_size7
    by_cases hlt : i < 658
    · by_cases h110 : i = 110
      · subst h110
        exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 110 hi 0 (by decide) _ rfl
          (row_tan10 hx c10z (cn0.trans (Int.cast_natCast _).symm) (cf1.trans (Int.cast_natCast _).symm) ta)
      · by_cases h123 : i = 123
        · subst h123
          exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 123 hi 1 (by decide) _ rfl
            (row_al hx cn3 cf1 cE alphabet)
        · have hns : ([110, 123] : List ℕ).contains i = false := by simp [h110, h123]
          have h_old := PositivePoint1.native_old_holds B hm (nativeWindow low) p0 m21 low.orderCap
            (fun j _ => d.primitiveFibre j) ta al tax i hlt h110 h123
          exact BetaKernel6410RowMatch.holds_of_matchSlice positiveBeta1.rows BetaKernel6410.PM1.rows 0 0 658 [110, 123]
            BetaKernel6410RowMatch.match_pm1 i (Nat.zero_le i) (by omega) hi (by omega) hns
            (by rw [show 0 + (i - 0) = i by omega]; exact h_old)
    · have hge : 658 ≤ i := by omega
      have hlt_tot : i < 703 := by omega
      interval_cases i
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 658 hi 2 (by decide) _ rfl
          (row_bm_B hq hx c1 (cn0.trans (Int.cast_natCast _).symm) (cn3.trans (Int.cast_natCast _).symm)
            (cE.trans (Int.cast_natCast _).symm) (cn1.trans (Int.cast_natCast _).symm)
            (ctau.trans (Int.cast_natCast _).symm) (j0Weight_nonneg d.D) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) ta al (deriv_int d low deriv) tax (Int.ofNat_le.mpr (finiteOne_le_n1 d.D)) hfail)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 659 hi 3 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 38 (by decide)]; rfl) (by dsimp only [PositivePoint1.nativeInput]; unfold PositiveColumnAssignment.tally; exact Int.natCast_nonneg _))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 660 hi 4 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 67 (by decide)]; rfl) (B.exterior_nonnegative .highPole 1).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 661 hi 5 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 85 (by decide)]; rfl) (B.exterior_nonnegative .highPole 2).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 662 hi 6 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 73 (by decide)]; rfl) (B.exterior_nonnegative .largeOrder 1).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 663 hi 7 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 91 (by decide)]; rfl) (B.exterior_nonnegative .largeOrder 2).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 664 hi 8 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 61 (by decide)]; rfl) (B.exterior_nonnegative .remainder 1).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 665 hi 9 (by decide) _ rfl
          (row_le_int_rev (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 61 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 62 (by decide)]; rfl) (B.exterior_geometry .remainder 1).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 666 hi 10 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 79 (by decide)]; rfl) (B.exterior_nonnegative .remainder 2).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 667 hi 11 (by decide) _ rfl
          (row_le_int_rev (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 79 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 80 (by decide)]; rfl) (B.exterior_geometry .remainder 2).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 668 hi 12 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 165 (by decide)]; rfl) (B.original_geometry .highPole 0 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 669 hi 13 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 185 (by decide)]; rfl) (B.original_geometry .highPole 0 1).2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 670 hi 14 (by decide) _ rfl
          (row_eq_scale (c := 4) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 182 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 183 (by decide)]; rfl) (by dsimp only [PositivePoint1.nativeInput]; have h := (B.original_sizes .highPole 0 1).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 671 hi 15 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 219 (by decide)]; rfl) (B.original_geometry .highPole 0 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 672 hi 16 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 237 (by decide)]; rfl) (B.original_geometry .highPole 0 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 673 hi 17 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 347 (by decide)]; rfl) (B.original_geometry .highPole 1 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 674 hi 18 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 368 (by decide)]; rfl) (B.original_geometry .highPole 1 1).2.2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 675 hi 19 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 401 (by decide)]; rfl) (B.original_geometry .highPole 1 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 676 hi 20 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 419 (by decide)]; rfl) (B.original_geometry .highPole 1 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 677 hi 21 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 528 (by decide)]; rfl) (B.original_geometry .highPole 2 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 678 hi 22 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 582 (by decide)]; rfl) (B.original_geometry .highPole 2 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 679 hi 23 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 600 (by decide)]; rfl) (B.original_geometry .highPole 2 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 680 hi 24 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 171 (by decide)]; rfl) (B.original_geometry .largeOrder 0 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 681 hi 25 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 225 (by decide)]; rfl) (B.original_geometry .largeOrder 0 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 682 hi 26 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 243 (by decide)]; rfl) (B.original_geometry .largeOrder 0 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 683 hi 27 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 353 (by decide)]; rfl) (B.original_geometry .largeOrder 1 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 684 hi 28 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 370 (by decide)]; rfl) (B.original_geometry .largeOrder 1 1).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 685 hi 29 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 371 (by decide)]; rfl) (B.original_geometry .largeOrder 1 1).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 686 hi 30 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 407 (by decide)]; rfl) (B.original_geometry .largeOrder 1 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 687 hi 31 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 425 (by decide)]; rfl) (B.original_geometry .largeOrder 1 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 688 hi 32 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 534 (by decide)]; rfl) (B.original_geometry .largeOrder 2 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 689 hi 33 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 588 (by decide)]; rfl) (B.original_geometry .largeOrder 2 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 690 hi 34 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 606 (by decide)]; rfl) (B.original_geometry .largeOrder 2 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 691 hi 35 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 158 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 159 (by decide)]; rfl) (by dsimp only [PositivePoint1.nativeInput]; simpa using (B.original_geometry .remainder 0 0).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 692 hi 36 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 179 (by decide)]; rfl) (B.original_geometry .remainder 0 1).2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 693 hi 37 (by decide) _ rfl
          (row_eq_scale (c := 4) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 176 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 177 (by decide)]; rfl) (by dsimp only [PositivePoint1.nativeInput]; have h := (B.original_sizes .remainder 0 1).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 694 hi 38 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 212 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 213 (by decide)]; rfl) (by dsimp only [PositivePoint1.nativeInput]; simpa using (B.original_geometry .remainder 0 3).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 695 hi 39 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 230 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 231 (by decide)]; rfl) (by dsimp only [PositivePoint1.nativeInput]; simpa using (B.original_geometry .remainder 0 4).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 696 hi 40 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 341 (by decide)]; rfl) (B.original_geometry .remainder 1 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 697 hi 41 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 362 (by decide)]; rfl) (B.original_geometry .remainder 1 1).2.2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 698 hi 42 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 395 (by decide)]; rfl) (B.original_geometry .remainder 1 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 699 hi 43 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 413 (by decide)]; rfl) (B.original_geometry .remainder 1 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 700 hi 44 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 522 (by decide)]; rfl) (B.original_geometry .remainder 2 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 701 hi 45 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 576 (by decide)]; rfl) (B.original_geometry .remainder 2 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 702 hi 46 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 594 (by decide)]; rfl) (B.original_geometry .remainder 2 4).2.2.1)
  have coord (j : Fin 49) : x (684 + j.val) = pointB s kd j :=
    PositivePoint1.actual_table B hm kd j
  clear_value x
  apply BetaKernel6410.PM1.infeasible x hx hsat
  apply realizePM1Cuts x (pointB s kd) hx coord ((realizeB_at s kd (nativeWindow low)).2 bRow62
    (List.getElem_mem (l:=bRows) (n:=62) (by decide)))
  rw [hx, c1, show x 732=pointB s kd 48 from coord 48]
  have last : pointB s kd 48 = (d.D.W_F : ℚ) / 1048575 := geometryCoord9 s kd
  rw [last]
  simp only [j0Weight, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  ring

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
