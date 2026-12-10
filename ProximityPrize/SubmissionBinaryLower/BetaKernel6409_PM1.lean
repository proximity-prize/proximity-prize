import ProximityPrize.SubmissionBinaryLower.BetaKernel6409_Common
import ProximityPrize.SubmissionBinaryLower.BetaKernel6409_MatchPM1
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1Connected
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM1_6409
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
attribute [local irreducible] BetaKernel6409.PM1.rows positiveBeta1.rows

private theorem row_tan10 {x : ℕ → ℚ} {k0 k1 : ℕ} {n0 n1 f1 : ℤ}
    (h0 : x 0 = 1) (h10 : x 10 = (n0 : ℚ) + n1) (hn0 : x k0 = n0) (hf1 : x k1 = f1)
    (hta : 6 * n0 + 3 * (n1 - f1) ≤ 26394) :
    (BetaKernel6409.Row.mk [(0, -8798), (10, 1), (k0, 1), (k1, -1)] false).Holds x := by
  have hq : 6 * (n0 : ℚ) + 3 * ((n1 : ℚ) - f1) ≤ 26394 := by exact_mod_cast hta
  simp only [BetaKernel6409.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6409.eval,
    List.map, List.sum_cons, List.sum_nil, h0, h10, hn0, hf1]
  norm_num; linarith only [hq]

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

private theorem row_tax {x : ℕ → ℚ} {k0 k1 k2 k3 k4 k5 : ℕ} {t n0 n3 f1 ex n1 tau : ℤ}
    (h0 : x 0 = 1) (ht : x 1 = t) (hn0 : x k0 = n0) (hn3 : x k1 = n3)
    (hf1 : x k2 = f1) (hex : x k3 = ex) (hn1 : x k4 = n1) (htau : x k5 = tau)
    (htax : 27 * tau ≤ -3984642 + 25 * t + 42 * n0 + 16 * n1 - 16 * n3 + 16 * ex + 16 * f1) :
    (BetaKernel6409.Row.mk [(0, 3984642), (1, -25), (k0, -42), (k1, 16), (k2, -16), (k3, -16), (k4, -16), (k5, 27)] false).Holds x := by
  have hq : 27 * (tau : ℚ) ≤ -3984642 + 25 * t + 42 * n0 + 16 * n1 - 16 * n3 + 16 * ex + 16 * f1 := by exact_mod_cast htax
  simp only [BetaKernel6409.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6409.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ht, hn0, hn3, hf1, hex, hn1, htau]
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

/-! ### Model 3: PM1 (`BetaKernel6409.PM1`, level `j = 2`) -/

theorem native_pm1_excluded_6409 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {s : KerD45Syzygy d.D} (p0 : s.P0 = 0) {p Q r : Fld[X]}
    (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (F : NativeRootLevel data) (level : F.j = 2)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 26394)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 73547)
    (denDegree : ℕ) (stable : J0Ledger.taxDegree d.D = denDegree)
    (unpaid : ¬B6409BetaMarked.Long.AffinePassFor f denDegree true) : False := by
  have e : F.modeledOrder = positiveModeOrder 1 := by
    unfold NativeRootLevel.modeledOrder; rw [level]; decide
  let B := PositiveLedger.native data G (fun i => (low.orderCap i).trans (by decide)) F 1 e
  have hm : B.mode = 1 := rfl
  have gate := (native_representative_beta_gates d low geom).2
  have m21 := native_M21_nonzero_of_middle s G.middle gate
  have sub : (nativeFiniteOneSites d.D).card ≤ d.D.n1 := finiteOne_le_n1 d.D
  have ta : 6 * (d.D.n0 : ℤ) + 3 * ((d.D.n1 : ℤ) - J0Ledger.finiteOneCount d.D) ≤ 26394 := by
    have h := Int.ofNat_le.mpr tangent
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub sub] at h
    exact h
  have al : (J0Ledger.finiteOneCount d.D : ℤ) + 2 * J0Ledger.exceptionalCount d.D + 6 * d.D.n3 ≤ 73547 := by
    exact_mod_cast alphabet
  have tax := j0_native_tax d low geom s p0 G.middle
  let kd := mkKerD45KData s p0 m21
  let x := PositivePoint1.actual B hm kd
  have hx : x 0 = 1 := PositivePoint1.actual_zero B hm kd
  have c1 : x 1 = (j0Weight d.D : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 1 (by decide)]; rfl
  have c10 : x 10 = (d.D.n0 : ℚ) + d.D.n1 := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 10 (by decide)]; rfl
  have c673 : x 673 = (d.D.n0 : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 673 (by decide)]; rfl
  have c674 : x 674 = (d.D.n3 : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 674 (by decide)]; rfl
  have c675 : x 675 = (J0Ledger.finiteOneCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 675 (by decide)]; rfl
  have c676 : x 676 = (J0Ledger.exceptionalCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 676 (by decide)]; rfl
  have c679 : x 679 = (d.D.n1 : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 679 (by decide)]; rfl
  have c682 : x 682 = (J0Ledger.taxDegree d.D : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 682 (by decide)]; rfl
  have c10z : x 10 = ((d.D.n0 : ℤ) : ℚ) + ((d.D.n1 : ℤ) : ℚ) := by rw [c10, Int.cast_natCast, Int.cast_natCast]
  have hsat : BetaKernel6409.Satisfies BetaKernel6409.PM1.rows x := by
    intro i hi
    by_cases hskip : ([110, 123, 658, 659, 660, 661, 662] : List ℕ).contains i = false
    · have hi' : i < 658 ∧ i ≠ 110 ∧ i ≠ 123 := by
        have hsz := BetaKernel6409RowMatch.pm1_size9
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hskip
        clear * - hi hsz hskip; omega
      have hns : ([110, 123] : List ℕ).contains i = false := by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact hi'.2
      have h7sz : 0 + (i - 0) < positiveBeta1.rows.size := by
        have := BetaKernel6409RowMatch.pm1_size7; omega
      have h_old := PositivePoint1.native_old_holds B hm (nativeWindow low) p0 m21 low.orderCap
        (fun j _ => d.primitiveFibre j) ta al tax i hi'.1 hi'.2.1 hi'.2.2
      exact BetaKernel6409RowMatch.holds_of_matchSlice positiveBeta1.rows BetaKernel6409.PM1.rows 0 0 658 [110, 123]
        BetaKernel6409RowMatch.match_pm1 i (Nat.zero_le i) (by omega) hi h7sz hns
        (by rw [show 0 + (i - 0) = i by omega]; exact h_old)
    · have hmem : i ∈ ([110, 123, 658, 659, 660, 661, 662] : List ℕ) := List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false hskip)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM1.rows BetaKernel6409RowMatch.pm1_extras BetaKernel6409RowMatch.pm1_extras_ok 110 hi _ (by simp [BetaKernel6409RowMatch.pm1_extras])
          (row_tan10 hx c10z (c673.trans (Int.cast_natCast _).symm) (c675.trans (Int.cast_natCast _).symm) ta)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM1.rows BetaKernel6409RowMatch.pm1_extras BetaKernel6409RowMatch.pm1_extras_ok 123 hi _ (by simp [BetaKernel6409RowMatch.pm1_extras])
          (row_al hx c674 c675 c676 alphabet)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM1.rows BetaKernel6409RowMatch.pm1_extras BetaKernel6409RowMatch.pm1_extras_ok 658 hi _ (by simp [BetaKernel6409RowMatch.pm1_extras])
          (row_le_nat c675 c679 sub)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM1.rows BetaKernel6409RowMatch.pm1_extras BetaKernel6409RowMatch.pm1_extras_ok 659 hi _ (by simp [BetaKernel6409RowMatch.pm1_extras])
          (row_nonneg_nat c674)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM1.rows BetaKernel6409RowMatch.pm1_extras BetaKernel6409RowMatch.pm1_extras_ok 660 hi _ (by simp [BetaKernel6409RowMatch.pm1_extras])
          (row_tax hx c1 (c673.trans (Int.cast_natCast _).symm) (c674.trans (Int.cast_natCast _).symm)
            (c675.trans (Int.cast_natCast _).symm) (c676.trans (Int.cast_natCast _).symm)
            (c679.trans (Int.cast_natCast _).symm) (c682.trans (Int.cast_natCast _).symm) tax)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM1.rows BetaKernel6409RowMatch.pm1_extras BetaKernel6409RowMatch.pm1_extras_ok 661 hi _ (by simp [BetaKernel6409RowMatch.pm1_extras])
          (row_deriv hx c1 (c673.trans (Int.cast_natCast _).symm) (c679.trans (Int.cast_natCast _).symm) (deriv_int d low deriv))
      · have hwi : j0Weight d.D ≤ 275668 + 2 * (d.D.n3 : ℤ) := by have := low.weightHi; unfold j0Weight; omega
        exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM1.rows BetaKernel6409RowMatch.pm1_extras BetaKernel6409RowMatch.pm1_extras_ok 662 hi _ (by simp [BetaKernel6409RowMatch.pm1_extras])
          (row_wcap hx c1 (c674.trans (Int.cast_natCast _).symm) hwi)
  have hfail := longPass_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaid)
  rcases hq with rfl | rfl
  · have htf := longFail_S1 673 hx c1 (c673.trans (Int.cast_natCast _).symm) (c674.trans (Int.cast_natCast _).symm)
        (c675.trans (Int.cast_natCast _).symm) (c676.trans (Int.cast_natCast _).symm)
        (c679.trans (Int.cast_natCast _).symm) (c682.trans (Int.cast_natCast _).symm) hfail
    rw [show longRow0 673 = BetaKernel6409.PM1.Seed1.failure00 from rfl,
        show longRow1 673 = BetaKernel6409.PM1.Seed1.failure01 from rfl,
        show longRow2S1 673 = BetaKernel6409.PM1.Seed1.failure02 from rfl,
        show longRow3S1 673 = BetaKernel6409.PM1.Seed1.failure03 from rfl,
        show longRow4S1 673 = BetaKernel6409.PM1.Seed1.failure04 from rfl] at htf
    exact BetaKernel6409.PM1.Seed1.infeasible x hx hsat htf
  · have htf := longFail_S2 673 hx c1 (c673.trans (Int.cast_natCast _).symm) (c674.trans (Int.cast_natCast _).symm)
        (c675.trans (Int.cast_natCast _).symm) (c676.trans (Int.cast_natCast _).symm)
        (c679.trans (Int.cast_natCast _).symm) (c682.trans (Int.cast_natCast _).symm) hfail
    rw [show longRow0 673 = BetaKernel6409.PM1.Seed2.failure00 from rfl,
        show longRow1 673 = BetaKernel6409.PM1.Seed2.failure01 from rfl,
        show longRow2S2 673 = BetaKernel6409.PM1.Seed2.failure02 from rfl,
        show longRow3S2 673 = BetaKernel6409.PM1.Seed2.failure03 from rfl,
        show longRow4S2 673 = BetaKernel6409.PM1.Seed2.failure04 from rfl] at htf
    exact BetaKernel6409.PM1.Seed2.infeasible x hx hsat htf

end ProximityPrize.SubmissionBinaryLower.BetaKernel6409Models
