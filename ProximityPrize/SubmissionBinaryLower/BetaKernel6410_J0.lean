import ProximityPrize.SubmissionBinaryLower.BetaKernelOdeCuts6415
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_Common
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_MatchJ0
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Connected
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0_6410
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
attribute [local irreducible] BetaKernel6410.J0.rows j0Physical.rows

/-! ### Model 1: J0 (`BetaKernel6410.J0`) -/

private theorem closeOdeJ0 (v : Fin 49 → ℚ) (x : ℕ → ℚ) (hx : x 0 = 1)
    (hsat : Satisfies BetaKernel6410.J0.rows x)
    (coord : ∀ j : Fin 49, x (500+j.val) = v j)
    (nonnegative : ∀ j, 0≤v j) (table : ∀ row∈bRows, RowSatLe v row)
    (o : Fin 7) (hu : ∀ row∈B6415Ode.leRows o, RowSatLe v row)
    (he : ∀ row∈B6415Ode.eqRows o, RowSatEq v row)
    (link0 : 1*x 489+(-2097152*x 500+0)=0)
    (link1 : 1*x 495+(-2097152*x 501+0)=0)
    (link2 : 1*x 490+(-2097152*x 503+0)=0)
    (link3 : 5242874*x 0+(1*x 1+(-1048575*x 548+0))=0)
    (link4 : 1*x 491 + (-1*x 495+0) ≤ 0) : False := by
  have common : Satisfies BetaKernel6410.J0.commonCuts x := by
    intro i hi
    change i < 41 at hi
    interval_cases i
    · exact B6415Ode.lift_le 500 bRow0 _ x hx coord (by decide) (by decide) (table bRow0 (List.getElem_mem (l := bRows) (n := 0) (by decide)))
    · exact B6415Ode.lift_le 500 bRow1 _ x hx coord (by decide) (by decide) (table bRow1 (List.getElem_mem (l := bRows) (n := 1) (by decide)))
    · exact B6415Ode.lift_le 500 bRow2 _ x hx coord (by decide) (by decide) (table bRow2 (List.getElem_mem (l := bRows) (n := 2) (by decide)))
    · exact B6415Ode.lift_le 500 bRow5 _ x hx coord (by decide) (by decide) (table bRow5 (List.getElem_mem (l := bRows) (n := 5) (by decide)))
    · exact B6415Ode.lift_le 500 bRow9 _ x hx coord (by decide) (by decide) (table bRow9 (List.getElem_mem (l := bRows) (n := 9) (by decide)))
    · exact B6415Ode.lift_le 500 bRow26 _ x hx coord (by decide) (by decide) (table bRow26 (List.getElem_mem (l := bRows) (n := 26) (by decide)))
    · exact B6415Ode.lift_le 500 bRow30 _ x hx coord (by decide) (by decide) (table bRow30 (List.getElem_mem (l := bRows) (n := 30) (by decide)))
    · exact B6415Ode.lift_le 500 bRow32 _ x hx coord (by decide) (by decide) (table bRow32 (List.getElem_mem (l := bRows) (n := 32) (by decide)))
    · exact B6415Ode.lift_le 500 bRow33 _ x hx coord (by decide) (by decide) (table bRow33 (List.getElem_mem (l := bRows) (n := 33) (by decide)))
    · exact B6415Ode.lift_le 500 bRow42 _ x hx coord (by decide) (by decide) (table bRow42 (List.getElem_mem (l := bRows) (n := 42) (by decide)))
    · exact B6415Ode.lift_le 500 bRow43 _ x hx coord (by decide) (by decide) (table bRow43 (List.getElem_mem (l := bRows) (n := 43) (by decide)))
    · exact B6415Ode.lift_le 500 bRow44 _ x hx coord (by decide) (by decide) (table bRow44 (List.getElem_mem (l := bRows) (n := 44) (by decide)))
    · exact B6415Ode.lift_le 500 bRow54 _ x hx coord (by decide) (by decide) (table bRow54 (List.getElem_mem (l := bRows) (n := 54) (by decide)))
    · exact B6415Ode.lift_le 500 bRow57 _ x hx coord (by decide) (by decide) (table bRow57 (List.getElem_mem (l := bRows) (n := 57) (by decide)))
    · exact B6415Ode.lift_le 500 bRow58 _ x hx coord (by decide) (by decide) (table bRow58 (List.getElem_mem (l := bRows) (n := 58) (by decide)))
    · exact B6415Ode.lift_le 500 bRow59 _ x hx coord (by decide) (by decide) (table bRow59 (List.getElem_mem (l := bRows) (n := 59) (by decide)))
    · exact B6415Ode.lift_le 500 bRow62 _ x hx coord (by decide) (by decide) (table bRow62 (List.getElem_mem (l := bRows) (n := 62) (by decide)))
    · exact B6415Ode.lift_le 500 bRow69 _ x hx coord (by decide) (by decide) (table bRow69 (List.getElem_mem (l := bRows) (n := 69) (by decide)))
    · exact B6415Ode.lift_le 500 bRow71 _ x hx coord (by decide) (by decide) (table bRow71 (List.getElem_mem (l := bRows) (n := 71) (by decide)))
    · exact B6415Ode.lift_le 500 bRow73 _ x hx coord (by decide) (by decide) (table bRow73 (List.getElem_mem (l := bRows) (n := 73) (by decide)))
    · exact B6415Ode.lift_le 500 bRow79 _ x hx coord (by decide) (by decide) (table bRow79 (List.getElem_mem (l := bRows) (n := 79) (by decide)))
    · change -1 * x 503 + 0 ≤ 0
      rw [show x 503 = v 3 from coord 3]
      linarith only [nonnegative 3]
    · change -1 * x 504 + 0 ≤ 0
      rw [show x 504 = v 4 from coord 4]
      linarith only [nonnegative 4]
    · change -1 * x 520 + 0 ≤ 0
      rw [show x 520 = v 20 from coord 20]
      linarith only [nonnegative 20]
    · change -1 * x 525 + 0 ≤ 0
      rw [show x 525 = v 25 from coord 25]
      linarith only [nonnegative 25]
    · change -1 * x 526 + 0 ≤ 0
      rw [show x 526 = v 26 from coord 26]
      linarith only [nonnegative 26]
    · change -1 * x 528 + 0 ≤ 0
      rw [show x 528 = v 28 from coord 28]
      linarith only [nonnegative 28]
    · change -1 * x 531 + 0 ≤ 0
      rw [show x 531 = v 31 from coord 31]
      linarith only [nonnegative 31]
    · change -1 * x 532 + 0 ≤ 0
      rw [show x 532 = v 32 from coord 32]
      linarith only [nonnegative 32]
    · change -1 * x 533 + 0 ≤ 0
      rw [show x 533 = v 33 from coord 33]
      linarith only [nonnegative 33]
    · change -1 * x 536 + 0 ≤ 0
      rw [show x 536 = v 36 from coord 36]
      linarith only [nonnegative 36]
    · change -1 * x 539 + 0 ≤ 0
      rw [show x 539 = v 39 from coord 39]
      linarith only [nonnegative 39]
    · change -1 * x 540 + 0 ≤ 0
      rw [show x 540 = v 40 from coord 40]
      linarith only [nonnegative 40]
    · change -1 * x 541 + 0 ≤ 0
      rw [show x 541 = v 41 from coord 41]
      linarith only [nonnegative 41]
    · change -1 * x 543 + 0 ≤ 0
      rw [show x 543 = v 43 from coord 43]
      linarith only [nonnegative 43]
    · change -1 * x 544 + 0 ≤ 0
      rw [show x 544 = v 44 from coord 44]
      linarith only [nonnegative 44]
    · exact link0
    · exact link1
    · exact link2
    · exact link3
    · exact link4
  fin_cases o
  · apply BetaKernel6410.J0.Ode0.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_eq 500 B6415Ode.odeRow5 _ x hx coord (by decide) (by decide) (he _ (by simp [B6415Ode.eqRows]))
  · apply BetaKernel6410.J0.Ode1.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_le 500 B6415Ode.odeRow8 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
  · apply BetaKernel6410.J0.Ode2.infeasible x hx hsat common
    intro i hi
    change i < 2 at hi
    interval_cases i
    · exact B6415Ode.lift_le 500 B6415Ode.odeRow1 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
    · exact B6415Ode.lift_le 500 B6415Ode.odeRow9 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
  · apply BetaKernel6410.J0.Ode3.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_le 500 B6415Ode.odeRow10 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
  · apply BetaKernel6410.J0.Ode0.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_eq 500 B6415Ode.odeRow5 _ x hx coord (by decide) (by decide) (he _ (by simp [B6415Ode.eqRows]))
  · apply BetaKernel6410.J0.Ode5.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_le 500 B6415Ode.odeRow11 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
  · apply BetaKernel6410.J0.Ode3.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_le 500 B6415Ode.odeRow10 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))

theorem native_level_zero_scored_6410 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (G : PlaceInputs d.D p q r) (p0 : S.P0 = 0)
    (diff : (data.d * data.e).derivative ≠ 0)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 42731)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 119077)
    (denDegree : ℕ) (stable : J0Ledger.taxDegree d.D = denDegree)
    (unpaid : ¬B6412ThirdMarked.Long.AffinePassFor f denDegree true) : False := by
  have sub : (nativeFiniteOneSites d.D).card ≤ d.D.n1 := finiteOne_le_n1 d.D
  have ta : 6 * (d.D.n0 : ℤ) + 3 * ((d.D.n1 : ℤ) - J0Ledger.finiteOneCount d.D) ≤ 42731 := by
    have h := Int.ofNat_le.mpr tangent
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub sub] at h
    exact h
  have al : (J0Ledger.finiteOneCount d.D : ℤ) + 2 * J0Ledger.exceptionalCount d.D + 6 * d.D.n3 ≤ 119077 := by
    exact_mod_cast alphabet
  have tax := j0_native_tax d low geom S p0 G.middle
  have taxT := j0_native_tax_tight d low geom S p0 G.middle
  have g := (native_representative_beta_gates d low geom).2
  have m21 := native_M21_nonzero_of_middle S G.middle g
  let B := J0Ledger.native data G (fun i => (low.orderCap i).trans (by decide))
  let kd := mkKerD45KData S p0 m21
  let x := B.assignment kd
  have hx : x 0 = 1 := B.assignment_constant kd
  have c1 : x 1 = (j0Weight d.D : ℚ) := by
    have := B.assignment_scalar kd 1 (by decide)
    unfold j0Weight; push_cast; exact this
  have c2 : x 2 = ((d.D.gj 2).natDegree : ℚ) := B.assignment_scalar kd 2 (by decide)
  have c489 : x 489 = (d.D.n0 : ℚ) := B.assignment_scalar kd 489 (by decide)
  have c490 : x 490 = (d.D.n3 : ℚ) := B.assignment_scalar kd 490 (by decide)
  have c491 : x 491 = (J0Ledger.finiteOneCount d.D : ℚ) := B.assignment_scalar kd 491 (by decide)
  have c492 : x 492 = (J0Ledger.exceptionalCount d.D : ℚ) := B.assignment_scalar kd 492 (by decide)
  have c495 : x 495 = (d.D.n1 : ℚ) := B.assignment_scalar kd 495 (by decide)
  have c498 : x 498 = (J0Ledger.taxDegree d.D : ℚ) := B.assignment_scalar kd 498 (by decide)
  have hfail := longPass_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaid)
  have hsat : BetaKernel6410.Satisfies BetaKernel6410.J0.rows x := by
    intro i hi
    have hsz10 := BetaKernel6410RowMatch.j0_size10
    have hsz7 := BetaKernel6410RowMatch.j0_size7
    by_cases hlt : i < 435
    · by_cases h91 : i = 91
      · subst h91
        exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.J0.rows BetaKernel6410RowMatch.j0_extras BetaKernel6410RowMatch.j0_extras_ok 91 hi 0 (by decide) _ rfl
          (row_al hx c490 c491 c492 alphabet)
      · have hns : ([91] : List ℕ).contains i = false := by simp [h91]
        exact BetaKernel6410RowMatch.holds_of_matchSlice j0Physical.rows BetaKernel6410.J0.rows 0 0 435 [91]
          BetaKernel6410RowMatch.match_j0 i (Nat.zero_le i) (by omega) hi (by omega) hns
          (by rw [show 0 + (i - 0) = i by omega]; exact native_j0_old_holds d low geom deriv B p0 m21 diff ta al i hlt h91)
    · by_cases h435 : i = 435
      · subst h435
        exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.J0.rows BetaKernel6410RowMatch.j0_extras BetaKernel6410RowMatch.j0_extras_ok 435 hi 1 (by decide) _ rfl
          (row_bm hq hx c1 (c489.trans (Int.cast_natCast _).symm) (c490.trans (Int.cast_natCast _).symm)
            (c492.trans (Int.cast_natCast _).symm) (c495.trans (Int.cast_natCast _).symm)
            (c498.trans (Int.cast_natCast _).symm) (j0Weight_nonneg d.D) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) ta al (deriv_int d low deriv) tax (Int.ofNat_le.mpr (finiteOne_le_n1 d.D)) hfail)
      · have h436 : i = 436 := by omega
        subst h436
        exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.J0.rows BetaKernel6410RowMatch.j0_extras BetaKernel6410RowMatch.j0_extras_ok 436 hi 2 (by decide) _ rfl
          (row_taxCap_7x2 hx c1 (c2.trans (Int.cast_natCast _).symm) (c489.trans (Int.cast_natCast _).symm)
            (c490.trans (Int.cast_natCast _).symm) (c491.trans (Int.cast_natCast _).symm)
            (c492.trans (Int.cast_natCast _).symm) (c495.trans (Int.cast_natCast _).symm)
            (c498.trans (Int.cast_natCast _).symm) taxT)
  -- 64.15 native ODE
  have coord (j : Fin 49) : x (500+j.val) = pointB S kd j := B.assignment_table kd j
  have table := realizeB_at S kd (nativeWindow low)
  clear_value x
  obtain ⟨o, hu, he⟩ := B6415Ode.native S kd (nativeWindow low)
  apply closeOdeJ0 _ x hx hsat coord table.1 table.2 o hu he
  · rw [c489, show x 500 = pointB S kd 0 from coord 0, show pointB S kd 0 = (d.D.n0 : ℚ)/(B6401Params.N : ℚ) from geometryCoord0 S kd]
    norm_num [B6401Params.N] <;> ring
  · rw [c495, show x 501 = pointB S kd 1 from coord 1, show pointB S kd 1 = (d.D.n1 : ℚ)/(B6401Params.N : ℚ) from geometryCoord1 S kd]
    norm_num [B6401Params.N] <;> ring
  · rw [c490, show x 503 = pointB S kd 3 from coord 3, show pointB S kd 3 = (d.D.n3 : ℚ)/(B6401Params.N : ℚ) from geometryCoord3 S kd]
    norm_num [B6401Params.N] <;> ring
  · rw [hx, c1, show x 548 = pointB S kd 48 from coord 48]
    have last : pointB S kd 48=(d.D.W_F:ℚ)/1048575 := geometryCoord9 S kd
    rw [last]
    simp only [j0Weight, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    ring
  · rw [c491,c495]
    have h : (J0Ledger.finiteOneCount d.D : ℚ) ≤ d.D.n1 := by exact_mod_cast sub
    linarith only [h]

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
