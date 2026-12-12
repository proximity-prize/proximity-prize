import ProximityPrize.SubmissionBinaryLower.PXLJ0Geometry
import ProximityPrize.SubmissionBinaryLower.PXLJ0Group0
import ProximityPrize.SubmissionBinaryLower.PXLJ0Group1
import ProximityPrize.SubmissionBinaryLower.PXLJ0Group2
import ProximityPrize.SubmissionBinaryLower.PXLJ0Group3
import ProximityPrize.SubmissionBinaryLower.PXLJ0Group4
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

private theorem J0_r12_scalar (x : ℕ → ℚ) (v : ℚ) (s : x 489 = v) (u : x 500 = v / 2097152) : (BetaKernel6410.J0Geom.r12).Holds x := by
  norm_num [BetaKernel6410.J0Geom.r12, BetaKernel6410.Row.Holds, BetaKernel6410.eval, s, u] <;> ring

private theorem J0_r13_scalar (x : ℕ → ℚ) (v : ℚ) (s : x 495 = v) (u : x 501 = v / 2097152) : (BetaKernel6410.J0Geom.r13).Holds x := by
  norm_num [BetaKernel6410.J0Geom.r13, BetaKernel6410.Row.Holds, BetaKernel6410.eval, s, u] <;> ring

private theorem J0_r14_scalar (x : ℕ → ℚ) (v : ℚ) (s : x 490 = v) (u : x 503 = v / 2097152) : (BetaKernel6410.J0Geom.r14).Holds x := by
  norm_num [BetaKernel6410.J0Geom.r14, BetaKernel6410.Row.Holds, BetaKernel6410.eval, s, u] <;> ring

private theorem J0_r15_scalar (x : ℕ → ℚ) (w : ℚ) (one : x 0 = 1) (s : x 1 = w-5242874) (u : x 548 = w / 1048575) : (BetaKernel6410.J0Geom.r15).Holds x := by
  norm_num [BetaKernel6410.J0Geom.r15, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, s, u] <;> ring

private theorem J0_r32_scalar (x : ℕ → ℚ) (h : 13*x 344 ≤ x 347) : (BetaKernel6410.J0Geom.r32).Holds x := by
  norm_num [BetaKernel6410.J0Geom.r32, BetaKernel6410.Row.Holds, BetaKernel6410.eval] <;> linarith only [h]


theorem native_level_zero_scored_6410 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (G : PlaceInputs d.D p q r) (p0 : S.P0 = 0)
    (diff : (data.d * data.e).derivative ≠ 0)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 45449)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 126853)
    (denDegree : ℕ) (stable : J0Ledger.taxDegree d.D = denDegree)
    (unpaid : ¬B6412ThirdMarked.Long.AffinePassFor f denDegree true) : False := by
  have sub : (nativeFiniteOneSites d.D).card ≤ d.D.n1 := finiteOne_le_n1 d.D
  have ta : 6 * (d.D.n0 : ℤ) + 3 * ((d.D.n1 : ℤ) - J0Ledger.finiteOneCount d.D) ≤ 45449 := by
    have h := Int.ofNat_le.mpr tangent
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub sub] at h
    exact h
  have al : (J0Ledger.finiteOneCount d.D : ℤ) + 2 * J0Ledger.exceptionalCount d.D + 6 * d.D.n3 ≤ 126853 := by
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
  have emb : ∀ i : Fin 49, x (500+i.val) = pointB S kd i := B.assignment_table kd
  obtain ⟨tb0,tb1,tb2,tb3,tb4,tb5,tb6,tb7,tb8,tb9,tb10,tb11,tb12,tb13,tb14,tb15,tb16,tb17,tb18,tb19,tb20,tb48⟩ := coordinatesB S kd
  have pole_count : x 344 = ((nodeBigTotals data 1).count : ℚ) := B.assignment_scalar kd 344 (by decide)
  have pole_order : x 347 = ((nodeBigTotals data 1).pole : ℚ) := B.assignment_scalar kd 347 (by decide)
  have pole_min : 13 * x 344 ≤ x 347 := by
    rw [pole_count, pole_order]
    exact_mod_cast (node_big_budgets data B.inputs B.cap 1).2.2.2.2.1
  clear_value x
  have geom_r12 : (BetaKernel6410.J0Geom.r12).Holds x := by
    exact J0_r12_scalar x _ c489 ((emb 0).trans tb0)
  have geom_r13 : (BetaKernel6410.J0Geom.r13).Holds x := by
    exact J0_r13_scalar x _ c495 ((emb 1).trans tb1)
  have geom_r14 : (BetaKernel6410.J0Geom.r14).Holds x := by
    exact J0_r14_scalar x _ c490 ((emb 3).trans tb3)
  have geom_r15 : (BetaKernel6410.J0Geom.r15).Holds x := by
    have weight : x 1 = (d.D.W_F : ℚ)-5242874 := c1.trans (by unfold j0Weight; push_cast; rfl)
    exact J0_r15_scalar x _ hx weight ((emb 48).trans tb48)
  have geom_r32 : (BetaKernel6410.J0Geom.r32).Holds x := by
    exact J0_r32_scalar x pole_min
  apply BetaKernel6410.J0Geom.impossible kd (nativeWindow low) x hx emb geom_r12 geom_r13 geom_r14 geom_r15 geom_r32
  · intro aux
    exact BetaKernel6410.J0.FullBGroup0.infeasible x hx (hsat.append aux)
  · intro aux
    exact BetaKernel6410.J0.FullBGroup1.infeasible x hx (hsat.append aux)
  · intro aux
    exact BetaKernel6410.J0.FullBGroup2.infeasible x hx (hsat.append aux)
  · intro aux
    exact BetaKernel6410.J0.FullBGroup3.infeasible x hx (hsat.append aux)
  · intro aux
    exact BetaKernel6410.J0.FullBGroup4.infeasible x hx (hsat.append aux)


end ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
