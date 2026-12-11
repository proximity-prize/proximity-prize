import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_Common
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_MatchPM0
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel0Connected
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM0_6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open BetaKernel BetaKernel6410 BetaKernel6410Bridge BetaKernel.NativeTypes BetaKernel.Table
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] BetaKernel6410.PM0.rows positiveBeta0.rows

/-! ### Model PM0 (`BetaKernel6410.PM0`) -/

theorem native_level_one_excluded_6410 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {s : KerD45Syzygy d.D} (p0 : s.P0 = 0) {p Q r : Fld[X]}
    (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (F : NativeRootLevel data) (level : F.j = 1)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 31829)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 89241)
    (denDegree : ℕ) (stable : J0Ledger.taxDegree d.D = denDegree)
    (unpaid : ¬B6410BetaMarked.Long.AffinePassFor f denDegree true) : False := by
  have e : F.modeledOrder = positiveModeOrder 0 := by
    unfold NativeRootLevel.modeledOrder; rw [level]; decide
  let B := PositiveLedger.native data G (fun i => (low.orderCap i).trans (by decide)) F 0 e
  have hm : B.mode = 0 := rfl
  have gate := (native_representative_beta_gates d low geom).2
  have m21 := native_M21_nonzero_of_middle s G.middle gate
  have sub : (nativeFiniteOneSites d.D).card ≤ d.D.n1 := finiteOne_le_n1 d.D
  have ta : 6 * (d.D.n0 : ℤ) + 3 * ((d.D.n1 : ℤ) - J0Ledger.finiteOneCount d.D) ≤ 31829 := by
    have h := Int.ofNat_le.mpr tangent
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub sub] at h
    exact h
  have al : (J0Ledger.finiteOneCount d.D : ℤ) + 2 * J0Ledger.exceptionalCount d.D + 6 * d.D.n3 ≤ 89241 := by
    exact_mod_cast alphabet
  have tax := j0_native_tax d low geom s p0 G.middle
  let kd := mkKerD45KData s p0 m21
  let x := PositivePoint0.actual B hm kd
  have hx : x 0 = 1 := PositivePoint0.actual_zero B hm kd
  have c1 : x 1 = (j0Weight d.D : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 1 (by decide)]; rfl
  have c10 : x 10 = (d.D.n0 : ℚ) + d.D.n1 := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 10 (by decide)]; rfl
  have c10z : x 10 = ((d.D.n0 : ℤ) : ℚ) + ((d.D.n1 : ℤ) : ℚ) := by rw [c10, Int.cast_natCast, Int.cast_natCast]
  have cn0 : x 665 = (d.D.n0 : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 665 (by decide)]; rfl
  have cn3 : x 666 = (d.D.n3 : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 666 (by decide)]; rfl
  have cf1 : x 667 = (J0Ledger.finiteOneCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 667 (by decide)]; rfl
  have cE : x 668 = (J0Ledger.exceptionalCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 668 (by decide)]; rfl
  have cn1 : x 671 = (d.D.n1 : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 671 (by decide)]; rfl
  have ctau : x 674 = (J0Ledger.taxDegree d.D : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 674 (by decide)]; rfl
  have hfail := longPass_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaid)
  have hsat : BetaKernel6410.Satisfies BetaKernel6410.PM0.rows x := by
    intro i hi
    have hsz10 := BetaKernel6410RowMatch.pm0_size10
    have hsz7 := BetaKernel6410RowMatch.pm0_size7
    by_cases hlt : i < 647
    · by_cases h113 : i = 113
      · subst h113
        exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 113 hi 0 (by decide) _ rfl
          (row_tan10 hx c10z (cn0.trans (Int.cast_natCast _).symm) (cf1.trans (Int.cast_natCast _).symm) ta)
      · by_cases h129 : i = 129
        · subst h129
          exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 129 hi 1 (by decide) _ rfl
            (row_al hx cn3 cf1 cE alphabet)
        · have hns : ([113, 129] : List ℕ).contains i = false := by simp [h113, h129]
          have h_old := PositivePoint0.native_old_holds B hm (nativeWindow low) p0 m21 low.orderCap
            (fun j _ => d.primitiveFibre j) ta al tax i hlt h113 h129
          exact BetaKernel6410RowMatch.holds_of_matchSlice positiveBeta0.rows BetaKernel6410.PM0.rows 0 0 647 [113, 129]
            BetaKernel6410RowMatch.match_pm0 i (Nat.zero_le i) (by omega) hi (by omega) hns
            (by rw [show 0 + (i - 0) = i by omega]; exact h_old)
    · have hge : 647 ≤ i := by omega
      have hlt_tot : i < 667 := by omega
      interval_cases i
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 647 hi 2 (by decide) _ rfl
          (row_bm hq hx c1 (cn0.trans (Int.cast_natCast _).symm) (cn3.trans (Int.cast_natCast _).symm)
            (cE.trans (Int.cast_natCast _).symm) (cn1.trans (Int.cast_natCast _).symm)
            (ctau.trans (Int.cast_natCast _).symm) (j0Weight_nonneg d.D) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) ta al (deriv_int d low deriv) tax hfail)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 648 hi 3 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 147 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; unfold PositiveColumnAssignment.tally; exact Int.natCast_nonneg _))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 649 hi 4 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 180 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 181 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 0 1).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 650 hi 5 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 198 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 199 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 0 2).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 651 hi 6 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 378 (by decide)]; rfl) (B.original_geometry .highPole 1 2).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 652 hi 7 (by decide) _ rfl
          (row_5m (c := 3) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 413 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 414 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 415 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 416 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 417 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := ((B.original_geometry .highPole 1 4).2.2.2.2.2.2.2.2 (by decide)).2; have hnw : nodeWronskian 1 = 1 := (by decide); have hns : nodeShift 1 = 1 := (by decide); rw [hnw, hns] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 653 hi 8 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 609 (by decide)]; rfl) (B.original_geometry .highPole 2 5).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 654 hi 9 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 187 (by decide)]; rfl) (B.original_geometry .largeOrder 0 1).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 655 hi 10 (by decide) _ rfl
          (row_B_eq_a4m (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 204 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 206 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 207 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 208 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_geometry .largeOrder 0 2).2.2.2.2.2.2.2.1; dsimp only [NodeRootTotals.geometry] at h; have hns : nodeShift 0 = 0 := (by decide); rw [hns] at h; linarith only [h.2]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 656 hi 11 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 368 (by decide)]; rfl) (B.original_geometry .largeOrder 1 1).2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 657 hi 12 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 174 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 175 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .remainder 0 1).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 658 hi 13 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 192 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 193 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .remainder 0 2).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 659 hi 14 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 372 (by decide)]; rfl) (B.original_geometry .remainder 1 2).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 660 hi 15 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 603 (by decide)]; rfl) (B.original_geometry .remainder 2 5).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 661 hi 16 (by decide) _ rfl
          (row_B_eq_a4m (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 252 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 254 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 255 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 256 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_geometry .highPole 0 5).2.2.2.2.2.2.2.1; dsimp only [NodeRootTotals.geometry] at h; have hns : nodeShift 0 = 0 := (by decide); rw [hns] at h; linarith only [h.2]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 662 hi 17 (by decide) _ rfl
          (row_B_eq_a4m (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 276 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 278 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 279 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 280 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_geometry .largeOrder 0 6).2.2.2.2.2.2.2.1; dsimp only [NodeRootTotals.geometry] at h; have hns : nodeShift 0 = 0 := (by decide); rw [hns] at h; linarith only [h.2]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 663 hi 18 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 617 (by decide)]; rfl) (B.original_geometry .largeOrder 2 5).2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 664 hi 19 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 635 (by decide)]; rfl) (B.original_geometry .largeOrder 2 6).2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 665 hi 20 (by decide) _ rfl
          (row_B_eq_a4m (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 246 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 248 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 249 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 250 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_geometry .remainder 0 5).2.2.2.2.2.2.2.1; dsimp only [NodeRootTotals.geometry] at h; have hns : nodeShift 0 = 0 := (by decide); rw [hns] at h; linarith only [h.2]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 666 hi 21 (by decide) _ rfl
          (row_B_eq_a4m (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 264 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 266 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 267 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 268 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_geometry .remainder 0 6).2.2.2.2.2.2.2.1; dsimp only [NodeRootTotals.geometry] at h; have hns : nodeShift 0 = 0 := (by decide); rw [hns] at h; linarith only [h.2]))
  exact BetaKernel6410.PM0.infeasible x hx hsat

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
