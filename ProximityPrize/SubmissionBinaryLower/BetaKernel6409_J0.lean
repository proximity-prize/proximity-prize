import ProximityPrize.SubmissionBinaryLower.BetaKernel6409_Common
import ProximityPrize.SubmissionBinaryLower.BetaKernel6409_MatchJ0
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Connected
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0_6409
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6409Models

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open BetaKernel BetaKernel6409 BetaKernel6409Bridge BetaKernel.NativeTypes BetaKernel.Table
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] BetaKernel6409.J0.rows j0Physical.rows

private theorem row_al {x : ℕ → ℚ} {k0 k1 k2 : ℕ} {n3 f1 ex : ℕ}
    (h0 : x 0 = 1) (hn3 : x k0 = n3) (hf1 : x k1 = f1) (hex : x k2 = ex)
    (hal : f1 + 2 * ex + 6 * n3 ≤ 73547) :
    (BetaKernel6409.Row.mk [(0, -73547), (k0, 6), (k1, 1), (k2, 2)] false).Holds x := by
  have hq : (f1 : ℚ) + 2 * ex + 6 * n3 ≤ 73547 := by exact_mod_cast hal
  simp only [BetaKernel6409.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6409.eval,
    List.map, List.sum_cons, List.sum_nil, h0, hn3, hf1, hex]
  norm_num; linarith only [hq]

private theorem row_le_nat {x : ℕ → ℚ} {k1 k2 : ℕ} {a b : ℕ}
    (h1 : x k1 = a) (h2 : x k2 = b) (hle : a ≤ b) :
    (BetaKernel6409.Row.mk [(k1, 1), (k2, -1)] false).Holds x := by
  simp only [BetaKernel6409.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6409.eval,
    List.map, List.sum_cons, List.sum_nil, h1, h2]
  norm_num; exact hle

private theorem row_nonneg_nat {x : ℕ → ℚ} {k1 : ℕ} {a : ℕ} (h1 : x k1 = a) :
    (BetaKernel6409.Row.mk [(k1, -1)] false).Holds x := by
  simp only [BetaKernel6409.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6409.eval,
    List.map, List.sum_cons, List.sum_nil, h1]
  norm_num

private theorem row_tan {x : ℕ → ℚ} {k0 k1 k2 : ℕ} {n0 f1 n1 : ℤ}
    (h0 : x 0 = 1) (hn0 : x k0 = n0) (hf1 : x k1 = f1) (hn1 : x k2 = n1)
    (hta : 6 * n0 + 3 * (n1 - f1) ≤ 26394) :
    (BetaKernel6409.Row.mk [(0, -8798), (k0, 2), (k1, -1), (k2, 1)] false).Holds x := by
  have hq : 6 * (n0 : ℚ) + 3 * ((n1 : ℚ) - f1) ≤ 26394 := by exact_mod_cast hta
  simp only [BetaKernel6409.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6409.eval,
    List.map, List.sum_cons, List.sum_nil, h0, hn0, hf1, hn1]
  norm_num; linarith only [hq]

private theorem row_deriv {x : ℕ → ℚ} {k0 k1 : ℕ} {t n0 n1 : ℤ}
    (h0 : x 0 = 1) (ht : x 1 = t) (hn0 : x k0 = n0) (hn1 : x k1 = n1)
    (hd : 3 * t + 4 * (n0 + n1) ≤ 1048575) :
    (BetaKernel6409.Row.mk [(0, -1048575), (1, 3), (k0, 4), (k1, 4)] false).Holds x := by
  have hq : 3 * (t : ℚ) + 4 * ((n0 : ℚ) + n1) ≤ 1048575 := by exact_mod_cast hd
  simp only [BetaKernel6409.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6409.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ht, hn0, hn1]
  norm_num; linarith only [hq]

private theorem row_wcap {x : ℕ → ℚ} {k0 : ℕ} {t n3 : ℤ}
    (h0 : x 0 = 1) (ht : x 1 = t) (hn3 : x k0 = n3)
    (hw : t ≤ 275668 + 2 * n3) :
    (BetaKernel6409.Row.mk [(0, -275668), (1, 1), (k0, -2)] false).Holds x := by
  have hq : (t : ℚ) ≤ 275668 + 2 * (n3 : ℚ) := by exact_mod_cast hw
  simp only [BetaKernel6409.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6409.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ht, hn3]
  norm_num; linarith only [hq]

/-! ### Model 1: J0 (`BetaKernel6409.J0`) -/

theorem native_level_zero_scored_6409 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (G : PlaceInputs d.D p q r) (p0 : S.P0 = 0)
    (diff : (data.d * data.e).derivative ≠ 0)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 26394)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 73547)
    (denDegree : ℕ) (stable : J0Ledger.taxDegree d.D = denDegree)
    (unpaid : ¬B6409BetaMarked.Long.AffinePassFor f denDegree true) : False := by
  have sub : (nativeFiniteOneSites d.D).card ≤ d.D.n1 := finiteOne_le_n1 d.D
  have ta : 6 * (d.D.n0 : ℤ) + 3 * ((d.D.n1 : ℤ) - J0Ledger.finiteOneCount d.D) ≤ 26394 := by
    have h := Int.ofNat_le.mpr tangent
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub sub] at h
    exact h
  have al : (J0Ledger.finiteOneCount d.D : ℤ) + 2 * J0Ledger.exceptionalCount d.D + 6 * d.D.n3 ≤ 73547 := by
    exact_mod_cast alphabet
  have g := (native_representative_beta_gates d low geom).2
  have m21 := native_M21_nonzero_of_middle S G.middle g
  let B := J0Ledger.native data G (fun i => (low.orderCap i).trans (by decide))
  let kd := mkKerD45KData S p0 m21
  let x := B.assignment kd
  have hx : x 0 = 1 := B.assignment_constant kd
  have c1 : x 1 = (j0Weight d.D : ℚ) := by
    have := B.assignment_scalar kd 1 (by decide)
    unfold j0Weight; push_cast; exact this
  have c489 : x 489 = (d.D.n0 : ℚ) := B.assignment_scalar kd 489 (by decide)
  have c490 : x 490 = (d.D.n3 : ℚ) := B.assignment_scalar kd 490 (by decide)
  have c491 : x 491 = (J0Ledger.finiteOneCount d.D : ℚ) := B.assignment_scalar kd 491 (by decide)
  have c492 : x 492 = (J0Ledger.exceptionalCount d.D : ℚ) := B.assignment_scalar kd 492 (by decide)
  have c495 : x 495 = (d.D.n1 : ℚ) := B.assignment_scalar kd 495 (by decide)
  have c498 : x 498 = (J0Ledger.taxDegree d.D : ℚ) := B.assignment_scalar kd 498 (by decide)
  have hsat : BetaKernel6409.Satisfies BetaKernel6409.J0.rows x := by
    intro i hi
    by_cases hskip : ([91, 435, 436, 437, 438, 439] : List ℕ).contains i = false
    · have hi' : i < 435 ∧ i ≠ 91 := by
        have hsz := BetaKernel6409RowMatch.j0_size9
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hskip
        clear * - hi hsz hskip; omega
      have hns : ([91] : List ℕ).contains i = false := by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne]
        exact hi'.2
      have h7sz : 0 + (i - 0) < j0Physical.rows.size := by
        have := BetaKernel6409RowMatch.j0_size7; omega
      exact BetaKernel6409RowMatch.holds_of_matchSlice j0Physical.rows BetaKernel6409.J0.rows 0 0 435 [91]
        BetaKernel6409RowMatch.match_j0 i (Nat.zero_le i) (by omega) hi h7sz hns
        (by rw [show 0 + (i - 0) = i by omega]; exact native_j0_old_holds d low geom deriv B p0 m21 diff ta al i hi'.1 hi'.2)
    · have hmem : i ∈ ([91, 435, 436, 437, 438, 439] : List ℕ) := List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false hskip)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.J0.rows BetaKernel6409RowMatch.j0_extras BetaKernel6409RowMatch.j0_extras_ok 91 hi _ (by simp [BetaKernel6409RowMatch.j0_extras])
          (row_al hx c490 c491 c492 alphabet)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.J0.rows BetaKernel6409RowMatch.j0_extras BetaKernel6409RowMatch.j0_extras_ok 435 hi _ (by simp [BetaKernel6409RowMatch.j0_extras])
          (row_le_nat c491 c495 sub)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.J0.rows BetaKernel6409RowMatch.j0_extras BetaKernel6409RowMatch.j0_extras_ok 436 hi _ (by simp [BetaKernel6409RowMatch.j0_extras])
          (row_nonneg_nat c490)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.J0.rows BetaKernel6409RowMatch.j0_extras BetaKernel6409RowMatch.j0_extras_ok 437 hi _ (by simp [BetaKernel6409RowMatch.j0_extras])
          (row_tan hx (c489.trans (Int.cast_natCast _).symm) (c491.trans (Int.cast_natCast _).symm) (c495.trans (Int.cast_natCast _).symm) ta)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.J0.rows BetaKernel6409RowMatch.j0_extras BetaKernel6409RowMatch.j0_extras_ok 438 hi _ (by simp [BetaKernel6409RowMatch.j0_extras])
          (row_deriv hx c1 (c489.trans (Int.cast_natCast _).symm) (c495.trans (Int.cast_natCast _).symm) (deriv_int d low deriv))
      · have hwi : j0Weight d.D ≤ 275668 + 2 * (d.D.n3 : ℤ) := by have := low.weightHi; unfold j0Weight; omega
        exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.J0.rows BetaKernel6409RowMatch.j0_extras BetaKernel6409RowMatch.j0_extras_ok 439 hi _ (by simp [BetaKernel6409RowMatch.j0_extras])
          (row_wcap hx c1 (c490.trans (Int.cast_natCast _).symm) hwi)
  have hfail := longPass_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaid)
  rcases hq with rfl | rfl
  · have htf := longFail_S1 489 hx c1 (c489.trans (Int.cast_natCast _).symm) (c490.trans (Int.cast_natCast _).symm)
        (c491.trans (Int.cast_natCast _).symm) (c492.trans (Int.cast_natCast _).symm)
        (c495.trans (Int.cast_natCast _).symm) (c498.trans (Int.cast_natCast _).symm) hfail
    rw [show longRow0 489 = BetaKernel6409.J0.Seed1.failure00 from rfl,
        show longRow1 489 = BetaKernel6409.J0.Seed1.failure01 from rfl,
        show longRow2S1 489 = BetaKernel6409.J0.Seed1.failure02 from rfl,
        show longRow3S1 489 = BetaKernel6409.J0.Seed1.failure03 from rfl,
        show longRow4S1 489 = BetaKernel6409.J0.Seed1.failure04 from rfl] at htf
    exact BetaKernel6409.J0.Seed1.infeasible x hx hsat htf
  · have htf := longFail_S2 489 hx c1 (c489.trans (Int.cast_natCast _).symm) (c490.trans (Int.cast_natCast _).symm)
        (c491.trans (Int.cast_natCast _).symm) (c492.trans (Int.cast_natCast _).symm)
        (c495.trans (Int.cast_natCast _).symm) (c498.trans (Int.cast_natCast _).symm) hfail
    rw [show longRow0 489 = BetaKernel6409.J0.Seed2.failure00 from rfl,
        show longRow1 489 = BetaKernel6409.J0.Seed2.failure01 from rfl,
        show longRow2S2 489 = BetaKernel6409.J0.Seed2.failure02 from rfl,
        show longRow3S2 489 = BetaKernel6409.J0.Seed2.failure03 from rfl,
        show longRow4S2 489 = BetaKernel6409.J0.Seed2.failure04 from rfl] at htf
    exact BetaKernel6409.J0.Seed2.infeasible x hx hsat htf

end ProximityPrize.SubmissionBinaryLower.BetaKernel6409Models
