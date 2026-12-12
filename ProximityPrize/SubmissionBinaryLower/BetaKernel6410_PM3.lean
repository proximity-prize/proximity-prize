import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_Common
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_MatchPM3
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3Connected
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM3_6410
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
attribute [local irreducible] BetaKernel6410.PM3.rows positiveBeta3.rows

private theorem row_lt3 {x : ℕ → ℚ} {k0 k3 : ℕ} {n0 n3 : ℕ}
    (h0 : x 0 = 1) (hn0 : x k0 = n0) (hn3 : x k3 = n3)
    (hlt3 : 6 * n0 + 2 * n3 ≤ 50000) :
    (BetaKernel6410.Row.mk [(0, -50000), (k0, 6), (k3, 2)] false).Holds x := by
  have hq : 6 * (n0 : ℚ) + 2 * n3 ≤ 50000 := by exact_mod_cast hlt3
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, hn0, hn3]
  norm_num; linarith only [hq]

/-! ### Model PM3 (`BetaKernel6410.PM3`) -/

theorem native_pm3_excluded_6410 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {s : KerD45Syzygy d.D} (p0 : s.P0 = 0) {p Q r : Fld[X]}
    (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (F : NativeRootLevel data) (level : 4 ≤ F.j)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 49385)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 142305)
    (lt3 : 6 * d.D.n0 + 2 * d.D.n3 ≤ 50000)
    (denDegree : ℕ) (stable : J0Ledger.taxDegree d.D = denDegree)
    (unpaid : ¬B6412ThirdMarked.Long.AffinePassFor f denDegree true)
    (unpaidD : ¬B6416ThirdMarkedD.Long.AffinePassFor f denDegree true) : False := by
  have e : F.modeledOrder = positiveModeOrder 3 := by
    rw [NativeRootLevel.modeledOrder, min_eq_right level]; decide
  let B := PositiveLedger.native data G (fun i => (low.orderCap i).trans (by decide)) F 3 e
  have hm : B.mode = 3 := rfl
  have gate := (native_representative_beta_gates d low geom).2
  have m21 := native_M21_nonzero_of_middle s G.middle gate
  have sub : (nativeFiniteOneSites d.D).card ≤ d.D.n1 := finiteOne_le_n1 d.D
  have ta : 6 * (d.D.n0 : ℤ) + 3 * ((d.D.n1 : ℤ) - J0Ledger.finiteOneCount d.D) ≤ 49385 := by
    have h := Int.ofNat_le.mpr tangent
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub sub] at h
    exact h
  have al : (J0Ledger.finiteOneCount d.D : ℤ) + 2 * J0Ledger.exceptionalCount d.D + 6 * d.D.n3 ≤ 142305 := by
    exact_mod_cast alphabet
  have tax := j0_native_tax d low geom s p0 G.middle
  have force := B6407GateOrdinary.forced_a3 d (fun i => d.orders ▸ low.orderCap i)
  let kd := mkKerD45KData s p0 m21
  let x := PositivePoint3.actual B hm kd
  have hx : x 0 = 1 := PositivePoint3.actual_zero B hm kd
  have c1 : x 1 = (j0Weight d.D : ℚ) := by dsimp only [x]; rw [PositivePoint3.actual_base B hm kd 1 (by decide)]; rfl
  have c10 : x 10 = (d.D.n0 : ℚ) + d.D.n1 := by dsimp only [x]; rw [PositivePoint3.actual_base B hm kd 10 (by decide)]; rfl
  have c10z : x 10 = ((d.D.n0 : ℤ) : ℚ) + ((d.D.n1 : ℤ) : ℚ) := by rw [c10, Int.cast_natCast, Int.cast_natCast]
  have cn0 : x 852 = (d.D.n0 : ℚ) := by dsimp only [x]; rw [PositivePoint3.actual_base B hm kd 852 (by decide)]; rfl
  have cn3 : x 853 = (d.D.n3 : ℚ) := by dsimp only [x]; rw [PositivePoint3.actual_base B hm kd 853 (by decide)]; rfl
  have cf1 : x 854 = (J0Ledger.finiteOneCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint3.actual_base B hm kd 854 (by decide)]; rfl
  have cE : x 855 = (J0Ledger.exceptionalCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint3.actual_base B hm kd 855 (by decide)]; rfl
  have cn1 : x 858 = (d.D.n1 : ℚ) := by dsimp only [x]; rw [PositivePoint3.actual_base B hm kd 858 (by decide)]; rfl
  have ctau : x 861 = (J0Ledger.taxDegree d.D : ℚ) := by dsimp only [x]; rw [PositivePoint3.actual_base B hm kd 861 (by decide)]; rfl
  have ca0 : x 868 = (d.D.a0 : ℚ) / 2097152 := by
    have h := PositivePoint3.actual_table B hm kd 5
    have hpb := (coordinatesB s kd).2.2.2.2.2.1
    change x 868 = pointB s kd 5 at h; rw [h, hpb]; rfl
  have ca1 : x 869 = (d.D.a1 : ℚ) / 2097152 := by
    have h := PositivePoint3.actual_table B hm kd 6
    have hpb := (coordinatesB s kd).2.2.2.2.2.2.1
    change x 869 = pointB s kd 6 at h; rw [h, hpb]; rfl
  have ca2 : x 870 = (d.D.a2 : ℚ) / 2097152 := by
    have h := PositivePoint3.actual_table B hm kd 7
    have hpb := (coordinatesB s kd).2.2.2.2.2.2.2.1
    change x 870 = pointB s kd 7 at h; rw [h, hpb]; rfl
  have ca3 : x 871 = (d.D.a3 : ℚ) / 2097152 := by
    have h := PositivePoint3.actual_table B hm kd 8
    have hpb := (coordinatesB s kd).2.2.2.2.2.2.2.2.1
    change x 871 = pointB s kd 8 at h; rw [h, hpb]; rfl
  have hcard : 1481466 ≤ d.D.a0 + d.D.a1 + d.D.a2 + d.D.a3 := by
    have h : 1481466 ≤ d.D.Az.card := (by decide : 1481466 ≤ B6407HybridP64.A).trans d.D.hAz_card
    rwa [← d.D.a_sum_eq_card] at h
  have hfail := longPass_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaid)
  have hfailD := longPassD_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaidD)
  have hsat : BetaKernel6410.Satisfies BetaKernel6410.PM3.rows x := by
    intro i hi
    have hsz10 := BetaKernel6410RowMatch.pm3_size10
    have hsz7 := BetaKernel6410RowMatch.pm3_size7
    by_cases hlt : i < 763
    · by_cases h97 : i = 97
      · subst h97
        exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM3.rows BetaKernel6410RowMatch.pm3_extras BetaKernel6410RowMatch.pm3_extras_ok 97 hi 0 (by decide) _ rfl
          (row_tan10 hx c10z (cn0.trans (Int.cast_natCast _).symm) (cf1.trans (Int.cast_natCast _).symm) ta)
      · by_cases h118 : i = 118
        · subst h118
          exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM3.rows BetaKernel6410RowMatch.pm3_extras BetaKernel6410RowMatch.pm3_extras_ok 118 hi 1 (by decide) _ rfl
            (row_card hx ca0 ca1 ca2 ca3 hcard)
        · by_cases h124 : i = 124
          · subst h124
            exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM3.rows BetaKernel6410RowMatch.pm3_extras BetaKernel6410RowMatch.pm3_extras_ok 124 hi 2 (by decide) _ rfl
              (row_al hx cn3 cf1 cE alphabet)
          · have hns : ([97, 118, 124] : List ℕ).contains i = false := by simp [h97, h118, h124]
            have h_old := PositivePoint3.native_old_holds B hm (nativeWindow low) p0 m21 low.orderCap
              (fun j _ => d.primitiveFibre j) ta al tax force i hlt h97 h118 h124
            exact BetaKernel6410RowMatch.holds_of_matchSlice positiveBeta3.rows BetaKernel6410.PM3.rows 0 0 763 [97, 118, 124]
              BetaKernel6410RowMatch.match_pm3 i (Nat.zero_le i) (by omega) hi (by omega) hns
              (by rw [show 0 + (i - 0) = i by omega]; exact h_old)
    · have hge : 763 ≤ i := by omega
      have hlt_tot : i < 768 := by omega
      interval_cases i
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM3.rows BetaKernel6410RowMatch.pm3_extras BetaKernel6410RowMatch.pm3_extras_ok 763 hi 3 (by decide) _ rfl
          (row_bm hq hx c1 (cn0.trans (Int.cast_natCast _).symm) (cn3.trans (Int.cast_natCast _).symm)
            (cE.trans (Int.cast_natCast _).symm) (cn1.trans (Int.cast_natCast _).symm)
            (ctau.trans (Int.cast_natCast _).symm) (j0Weight_nonneg d.D) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) ta al (deriv_int d low deriv) tax (Int.ofNat_le.mpr (finiteOne_le_n1 d.D)) hfail)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM3.rows BetaKernel6410RowMatch.pm3_extras BetaKernel6410RowMatch.pm3_extras_ok 764 hi 4 (by decide) _ rfl
          (row_le_nat cf1 cn1 sub)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM3.rows BetaKernel6410RowMatch.pm3_extras BetaKernel6410RowMatch.pm3_extras_ok 765 hi 5 (by decide) _ rfl
          (row_bm_D hq hx c1 (cn0.trans (Int.cast_natCast _).symm) (cn3.trans (Int.cast_natCast _).symm)
            (cE.trans (Int.cast_natCast _).symm) (cn1.trans (Int.cast_natCast _).symm)
            (ctau.trans (Int.cast_natCast _).symm) (j0Weight_nonneg d.D) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) ta al (deriv_int d low deriv) tax (Int.ofNat_le.mpr (finiteOne_le_n1 d.D)) hfailD)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM3.rows BetaKernel6410RowMatch.pm3_extras BetaKernel6410RowMatch.pm3_extras_ok 766 hi 6 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint3.actual_base B hm kd 102 (by decide)]; rfl) (B.exterior_nonnegative .highPole 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM3.rows BetaKernel6410RowMatch.pm3_extras BetaKernel6410RowMatch.pm3_extras_ok 767 hi 7 (by decide) _ rfl
          (row_lt3 hx cn0 cn3 lt3)
  exact BetaKernel6410.PM3.infeasible x hx hsat

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
