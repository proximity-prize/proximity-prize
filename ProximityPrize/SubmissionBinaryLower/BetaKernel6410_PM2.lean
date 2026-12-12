import ProximityPrize.SubmissionBinaryLower.BetaKernelOdeCuts6415
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_Common
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_MatchPM2
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel2Connected
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM2_6410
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
attribute [local irreducible] BetaKernel6410.PM2.rows positiveBeta2.rows

/-! ### Model PM2 (`BetaKernel6410.PM2`) -/

private theorem closeOdePM2 (v : Fin 49 → ℚ) (x : ℕ → ℚ) (hx : x 0 = 1)
    (hsat : Satisfies BetaKernel6410.PM2.rows x)
    (coord : ∀ j : Fin 49, x (727+j.val) = v j)
    (nonnegative : ∀ j, 0≤v j) (table : ∀ row∈bRows, RowSatLe v row)
    (o : Fin 7) (hu : ∀ row∈B6415Ode.leRows o, RowSatLe v row)
    (he : ∀ row∈B6415Ode.eqRows o, RowSatEq v row)
    (link0 : 5242874*x 0+(1*x 1+(-1048575*x 775+0))=0) : False := by
  have common : Satisfies BetaKernel6410.PM2.commonCuts x := by
    intro i hi
    change i < 30 at hi
    interval_cases i
    · exact B6415Ode.lift_le 727 bRow0 _ x hx coord (by decide) (by decide) (table bRow0 (List.getElem_mem (l := bRows) (n := 0) (by decide)))
    · exact B6415Ode.lift_le 727 bRow1 _ x hx coord (by decide) (by decide) (table bRow1 (List.getElem_mem (l := bRows) (n := 1) (by decide)))
    · exact B6415Ode.lift_le 727 bRow2 _ x hx coord (by decide) (by decide) (table bRow2 (List.getElem_mem (l := bRows) (n := 2) (by decide)))
    · exact B6415Ode.lift_le 727 bRow5 _ x hx coord (by decide) (by decide) (table bRow5 (List.getElem_mem (l := bRows) (n := 5) (by decide)))
    · exact B6415Ode.lift_le 727 bRow9 _ x hx coord (by decide) (by decide) (table bRow9 (List.getElem_mem (l := bRows) (n := 9) (by decide)))
    · exact B6415Ode.lift_le 727 bRow26 _ x hx coord (by decide) (by decide) (table bRow26 (List.getElem_mem (l := bRows) (n := 26) (by decide)))
    · exact B6415Ode.lift_le 727 bRow31 _ x hx coord (by decide) (by decide) (table bRow31 (List.getElem_mem (l := bRows) (n := 31) (by decide)))
    · exact B6415Ode.lift_le 727 bRow32 _ x hx coord (by decide) (by decide) (table bRow32 (List.getElem_mem (l := bRows) (n := 32) (by decide)))
    · exact B6415Ode.lift_le 727 bRow42 _ x hx coord (by decide) (by decide) (table bRow42 (List.getElem_mem (l := bRows) (n := 42) (by decide)))
    · exact B6415Ode.lift_le 727 bRow48 _ x hx coord (by decide) (by decide) (table bRow48 (List.getElem_mem (l := bRows) (n := 48) (by decide)))
    · exact B6415Ode.lift_le 727 bRow57 _ x hx coord (by decide) (by decide) (table bRow57 (List.getElem_mem (l := bRows) (n := 57) (by decide)))
    · exact B6415Ode.lift_le 727 bRow58 _ x hx coord (by decide) (by decide) (table bRow58 (List.getElem_mem (l := bRows) (n := 58) (by decide)))
    · exact B6415Ode.lift_le 727 bRow59 _ x hx coord (by decide) (by decide) (table bRow59 (List.getElem_mem (l := bRows) (n := 59) (by decide)))
    · exact B6415Ode.lift_le 727 bRow62 _ x hx coord (by decide) (by decide) (table bRow62 (List.getElem_mem (l := bRows) (n := 62) (by decide)))
    · exact B6415Ode.lift_le 727 bRow69 _ x hx coord (by decide) (by decide) (table bRow69 (List.getElem_mem (l := bRows) (n := 69) (by decide)))
    · exact B6415Ode.lift_le 727 bRow73 _ x hx coord (by decide) (by decide) (table bRow73 (List.getElem_mem (l := bRows) (n := 73) (by decide)))
    · exact B6415Ode.lift_le 727 bRow79 _ x hx coord (by decide) (by decide) (table bRow79 (List.getElem_mem (l := bRows) (n := 79) (by decide)))
    · change -1 * x 728 + 0 ≤ 0
      rw [show x 728 = v 1 from coord 1]
      linarith only [nonnegative 1]
    · change -1 * x 730 + 0 ≤ 0
      rw [show x 730 = v 3 from coord 3]
      linarith only [nonnegative 3]
    · change -1 * x 731 + 0 ≤ 0
      rw [show x 731 = v 4 from coord 4]
      linarith only [nonnegative 4]
    · change -1 * x 744 + 0 ≤ 0
      rw [show x 744 = v 17 from coord 17]
      linarith only [nonnegative 17]
    · change -1 * x 753 + 0 ≤ 0
      rw [show x 753 = v 26 from coord 26]
      linarith only [nonnegative 26]
    · change -1 * x 755 + 0 ≤ 0
      rw [show x 755 = v 28 from coord 28]
      linarith only [nonnegative 28]
    · change -1 * x 756 + 0 ≤ 0
      rw [show x 756 = v 29 from coord 29]
      linarith only [nonnegative 29]
    · change -1 * x 759 + 0 ≤ 0
      rw [show x 759 = v 32 from coord 32]
      linarith only [nonnegative 32]
    · change -1 * x 760 + 0 ≤ 0
      rw [show x 760 = v 33 from coord 33]
      linarith only [nonnegative 33]
    · change -1 * x 761 + 0 ≤ 0
      rw [show x 761 = v 34 from coord 34]
      linarith only [nonnegative 34]
    · change -1 * x 766 + 0 ≤ 0
      rw [show x 766 = v 39 from coord 39]
      linarith only [nonnegative 39]
    · change -1 * x 771 + 0 ≤ 0
      rw [show x 771 = v 44 from coord 44]
      linarith only [nonnegative 44]
    · exact link0
  fin_cases o
  · apply BetaKernel6410.PM2.Ode0.infeasible x hx hsat common
    intro i hi
    change i < 3 at hi
    interval_cases i
    · exact B6415Ode.lift_le 727 B6415Ode.odeRow3 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
    · exact B6415Ode.lift_le 727 B6415Ode.odeRow4 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
    · exact B6415Ode.lift_eq 727 B6415Ode.odeRow5 _ x hx coord (by decide) (by decide) (he _ (by simp [B6415Ode.eqRows]))
  · apply BetaKernel6410.PM2.Ode1.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_le 727 B6415Ode.odeRow8 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
  · apply BetaKernel6410.PM2.Ode2.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_le 727 B6415Ode.odeRow9 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
  · apply BetaKernel6410.PM2.Ode3.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_le 727 B6415Ode.odeRow10 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
  · apply BetaKernel6410.PM2.Ode0.infeasible x hx hsat common
    intro i hi
    change i < 3 at hi
    interval_cases i
    · exact B6415Ode.lift_le 727 B6415Ode.odeRow3 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
    · exact B6415Ode.lift_le 727 B6415Ode.odeRow4 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
    · exact B6415Ode.lift_eq 727 B6415Ode.odeRow5 _ x hx coord (by decide) (by decide) (he _ (by simp [B6415Ode.eqRows]))
  · apply BetaKernel6410.PM2.Ode5.infeasible x hx hsat common
    intro i hi
    change i < 2 at hi
    interval_cases i
    · exact B6415Ode.lift_le 727 B6415Ode.odeRow11 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
    · exact B6415Ode.lift_le 727 B6415Ode.odeRow6 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
  · apply BetaKernel6410.PM2.Ode3.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_le 727 B6415Ode.odeRow10 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))

theorem native_pm2_excluded_6410 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {s : KerD45Syzygy d.D} (p0 : s.P0 = 0) {p Q r : Fld[X]}
    (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (F : NativeRootLevel data) (level : F.j = 3)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 42731)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 119077)
    (denDegree : ℕ) (stable : J0Ledger.taxDegree d.D = denDegree)
    (unpaid : ¬B6412ThirdMarked.Long.AffinePassFor f denDegree true) : False := by
  have e : F.modeledOrder = positiveModeOrder 2 := by
    unfold NativeRootLevel.modeledOrder; rw [level]; decide
  let B := PositiveLedger.native data G (fun i => (low.orderCap i).trans (by decide)) F 2 e
  have hm : B.mode = 2 := rfl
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
  have force := B6407GateOrdinary.forced_a3 d (fun i => d.orders ▸ low.orderCap i)
  let kd := mkKerD45KData s p0 m21
  let x := PositivePoint2.actual B hm kd
  have hx : x 0 = 1 := PositivePoint2.actual_zero B hm kd
  have c1 : x 1 = (j0Weight d.D : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 1 (by decide)]; rfl
  have cn0 : x 716 = (d.D.n0 : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 716 (by decide)]; rfl
  have cn3 : x 717 = (d.D.n3 : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 717 (by decide)]; rfl
  have cf1 : x 718 = (J0Ledger.finiteOneCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 718 (by decide)]; rfl
  have cE : x 719 = (J0Ledger.exceptionalCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 719 (by decide)]; rfl
  have cn1 : x 722 = (d.D.n1 : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 722 (by decide)]; rfl
  have ctau : x 725 = (J0Ledger.taxDegree d.D : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 725 (by decide)]; rfl
  have ca0 : x 732 = (d.D.a0 : ℚ) / 2097152 := by
    have h := PositivePoint2.actual_table B hm kd 5
    have hpb := (coordinatesB s kd).2.2.2.2.2.1
    change x 732 = pointB s kd 5 at h; rw [h, hpb]; rfl
  have ca1 : x 733 = (d.D.a1 : ℚ) / 2097152 := by
    have h := PositivePoint2.actual_table B hm kd 6
    have hpb := (coordinatesB s kd).2.2.2.2.2.2.1
    change x 733 = pointB s kd 6 at h; rw [h, hpb]; rfl
  have ca2 : x 734 = (d.D.a2 : ℚ) / 2097152 := by
    have h := PositivePoint2.actual_table B hm kd 7
    have hpb := (coordinatesB s kd).2.2.2.2.2.2.2.1
    change x 734 = pointB s kd 7 at h; rw [h, hpb]; rfl
  have ca3 : x 735 = (d.D.a3 : ℚ) / 2097152 := by
    have h := PositivePoint2.actual_table B hm kd 8
    have hpb := (coordinatesB s kd).2.2.2.2.2.2.2.2.1
    change x 735 = pointB s kd 8 at h; rw [h, hpb]; rfl
  have hcard : 1481707 ≤ d.D.a0 + d.D.a1 + d.D.a2 + d.D.a3 := by
    have h := d.D.hAz_card; rwa [← d.D.a_sum_eq_card] at h
  have hfail := longPass_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaid)
  have hsat : BetaKernel6410.Satisfies BetaKernel6410.PM2.rows x := by
    intro i hi
    have hsz10 := BetaKernel6410RowMatch.pm2_size10
    have hsz7 := BetaKernel6410RowMatch.pm2_size7
    by_cases hlt : i < 698
    · by_cases h119 : i = 119
      · subst h119
        exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 119 hi 0 (by decide) _ rfl
          (row_card hx ca0 ca1 ca2 ca3 hcard)
      · by_cases h125 : i = 125
        · subst h125
          exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 125 hi 1 (by decide) _ rfl
            (row_al hx cn3 cf1 cE alphabet)
        · have hns : ([119, 125] : List ℕ).contains i = false := by simp [h119, h125]
          have h_old := PositivePoint2.native_old_holds B hm (nativeWindow low) p0 m21 low.orderCap
            (fun j _ => d.primitiveFibre j) ta al tax force i hlt h119 h125
          exact BetaKernel6410RowMatch.holds_of_matchSlice positiveBeta2.rows BetaKernel6410.PM2.rows 0 0 698 [119, 125]
            BetaKernel6410RowMatch.match_pm2 i (Nat.zero_le i) (by omega) hi (by omega) hns
            (by rw [show 0 + (i - 0) = i by omega]; exact h_old)
    · have hge : 698 ≤ i := by omega
      have hlt_tot : i < 738 := by omega
      interval_cases i
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 698 hi 2 (by decide) _ rfl
          (row_bm hq hx c1 (cn0.trans (Int.cast_natCast _).symm) (cn3.trans (Int.cast_natCast _).symm)
            (cE.trans (Int.cast_natCast _).symm) (cn1.trans (Int.cast_natCast _).symm)
            (ctau.trans (Int.cast_natCast _).symm) (j0Weight_nonneg d.D) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) ta al (deriv_int d low deriv) tax (Int.ofNat_le.mpr (finiteOne_le_n1 d.D)) hfail)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 699 hi 3 (by decide) _ rfl
          (row_nonneg_nat (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 690 (by decide)]; rfl))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 700 hi 4 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 711 (by decide)]; rfl) (node_big_budgets data G (fun i => (low.orderCap i).trans (by decide)) 2).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 701 hi 5 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 67 (by decide)]; rfl) (B.exterior_nonnegative .largeOrder 0).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 702 hi 6 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 207 (by decide)]; rfl) (B.original_geometry .highPole 0 1).2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 703 hi 7 (by decide) _ rfl
          (row_4m_cap (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 205 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 207 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 209 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := (B.original_geometry .highPole 0 1).2.2.2.2.2.2.2.1; dsimp only [NodeRootTotals.geometry] at h; have hnc : nodeContact 0 = 3 := (by decide); rw [hnc] at h; linarith only [h.2.1]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 704 hi 8 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 226 (by decide)]; rfl) (B.original_geometry .highPole 0 2).2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 705 hi 9 (by decide) _ rfl
          (row_5m (c := 6) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 223 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 224 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 225 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 226 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 227 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := ((B.original_geometry .highPole 0 2).2.2.2.2.2.2.2.2 (by decide)).2; have hnw : nodeWronskian 0 = 5 := (by decide); have hns : nodeShift 0 = 0 := (by decide); rw [hnw, hns] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 706 hi 10 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 261 (by decide)]; rfl) (B.original_geometry .highPole 0 4).2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 707 hi 11 (by decide) _ rfl
          (row_le_int_scale (c := 9) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 378 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 383 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := (B.original_sizes .highPole 1 0).2; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder, bucketTotals] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 708 hi 12 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 416 (by decide)]; rfl) (B.original_geometry .highPole 1 2).2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 709 hi 13 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 417 (by decide)]; rfl) (B.original_geometry .highPole 1 2).2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 710 hi 14 (by decide) _ rfl
          (row_le_int_scale (c := 9) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 432 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 437 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := (B.original_sizes .highPole 1 3).2; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder, bucketTotals] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 711 hi 15 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 609 (by decide)]; rfl) (B.original_geometry .highPole 2 2).2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 712 hi 16 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 211 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 212 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; simpa using (B.original_geometry .largeOrder 0 1).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 713 hi 17 (by decide) _ rfl
          (row_le_int_scale (c := 16) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 211 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 212 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := B.original_sizes .largeOrder 0 1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder, bucketTotals] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 714 hi 18 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 229 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 230 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; simpa using (B.original_geometry .largeOrder 0 2).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 715 hi 19 (by decide) _ rfl
          (row_le_int_scale (c := 16) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 229 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 230 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := B.original_sizes .largeOrder 0 2; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder, bucketTotals] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 716 hi 20 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 384 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 385 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; simpa using (B.original_geometry .largeOrder 1 0).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 717 hi 21 (by decide) _ rfl
          (row_le_int_scale (c := 16) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 384 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 385 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := B.original_sizes .largeOrder 1 0; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder, bucketTotals] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 718 hi 22 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 402 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 403 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; simpa using (B.original_geometry .largeOrder 1 1).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 719 hi 23 (by decide) _ rfl
          (row_le_int_scale (c := 16) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 402 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 403 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := B.original_sizes .largeOrder 1 1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder, bucketTotals] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 720 hi 24 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 420 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 421 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; simpa using (B.original_geometry .largeOrder 1 2).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 721 hi 25 (by decide) _ rfl
          (row_le_int_scale (c := 16) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 420 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 421 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := B.original_sizes .largeOrder 1 2; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder, bucketTotals] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 722 hi 26 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 438 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 439 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; simpa using (B.original_geometry .largeOrder 1 3).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 723 hi 27 (by decide) _ rfl
          (row_le_int_scale (c := 16) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 438 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 439 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := B.original_sizes .largeOrder 1 3; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder, bucketTotals] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 724 hi 28 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 594 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 595 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; simpa using (B.original_geometry .largeOrder 2 1).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 725 hi 29 (by decide) _ rfl
          (row_le_int_scale (c := 16) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 594 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 595 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := B.original_sizes .largeOrder 2 1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder, bucketTotals] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 726 hi 30 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 612 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 613 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; simpa using (B.original_geometry .largeOrder 2 2).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 727 hi 31 (by decide) _ rfl
          (row_le_int_scale (c := 16) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 612 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 613 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := B.original_sizes .largeOrder 2 2; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder, bucketTotals] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 728 hi 32 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 201 (by decide)]; rfl) (B.original_geometry .remainder 0 1).2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 729 hi 33 (by decide) _ rfl
          (row_4m_cap (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 199 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 201 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 203 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := (B.original_geometry .remainder 0 1).2.2.2.2.2.2.2.1; dsimp only [NodeRootTotals.geometry] at h; have hnc : nodeContact 0 = 3 := (by decide); rw [hnc] at h; linarith only [h.2.1]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 730 hi 34 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 220 (by decide)]; rfl) (B.original_geometry .remainder 0 2).2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 731 hi 35 (by decide) _ rfl
          (row_5m (c := 6) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 217 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 218 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 219 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 220 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 221 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; have h := ((B.original_geometry .remainder 0 2).2.2.2.2.2.2.2.2 (by decide)).2; have hnw : nodeWronskian 0 = 5 := (by decide); have hns : nodeShift 0 = 0 := (by decide); rw [hnw, hns] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 732 hi 36 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 372 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 373 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; simpa using (B.original_geometry .remainder 1 0).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 733 hi 37 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 410 (by decide)]; rfl) (B.original_geometry .remainder 1 2).2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 734 hi 38 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 411 (by decide)]; rfl) (B.original_geometry .remainder 1 2).2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 735 hi 39 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 426 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 427 (by decide)]; rfl) (by dsimp only [PositivePoint2.nativeInput]; simpa using (B.original_geometry .remainder 1 3).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 736 hi 40 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 464 (by decide)]; rfl) (B.original_geometry .remainder 1 5).2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM2.rows BetaKernel6410RowMatch.pm2_extras BetaKernel6410RowMatch.pm2_extras_ok 737 hi 41 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 603 (by decide)]; rfl) (B.original_geometry .remainder 2 2).2.2.2.2.1)
  -- 64.15 native ODE
  have coord (j : Fin 49) : x (727+j.val) = pointB s kd j := PositivePoint2.actual_table B hm kd j
  have table := realizeB_at s kd (nativeWindow low)
  clear_value x
  obtain ⟨o, hu, he⟩ := B6415Ode.native s kd (nativeWindow low)
  apply closeOdePM2 _ x hx hsat coord table.1 table.2 o hu he
  · rw [hx, c1, show x 775 = pointB s kd 48 from coord 48]
    have last : pointB s kd 48=(d.D.W_F:ℚ)/1048575 := geometryCoord9 s kd
    rw [last]
    simp only [j0Weight, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    ring

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
