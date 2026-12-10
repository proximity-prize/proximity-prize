import ProximityPrize.SubmissionBinaryLower.BetaKernel6409_Common
import ProximityPrize.SubmissionBinaryLower.BetaKernel6409_MatchPM2
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel2Connected
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM2_6409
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
attribute [local irreducible] BetaKernel6409.PM2.rows positiveBeta2.rows

private theorem row_card {x : ℕ → ℚ} {k0 k1 k2 k3 : ℕ} {a0 a1 a2 a3 : ℕ}
    (h0 : x 0 = 1) (ha0 : x k0 = (a0 : ℚ) / 2097152) (ha1 : x k1 = (a1 : ℚ) / 2097152)
    (ha2 : x k2 = (a2 : ℚ) / 2097152) (ha3 : x k3 = (a3 : ℚ) / 2097152)
    (hcard : 1482188 ≤ a0 + a1 + a2 + a3) :
    (BetaKernel6409.Row.mk [(0, 370547), (k0, -524288), (k1, -524288), (k2, -524288), (k3, -524288)] false).Holds x := by
  have hq : (1482188 : ℚ) ≤ a0 + a1 + a2 + a3 := by exact_mod_cast hcard
  simp only [BetaKernel6409.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6409.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ha0, ha1, ha2, ha3]
  norm_num; linarith only [hq]

private theorem row_al {x : ℕ → ℚ} {k0 k1 k2 : ℕ} {n3 f1 ex : ℕ}
    (h0 : x 0 = 1) (hn3 : x k0 = n3) (hf1 : x k1 = f1) (hex : x k2 = ex)
    (hal : f1 + 2 * ex + 6 * n3 ≤ 73547) :
    (BetaKernel6409.Row.mk [(0, -73547), (k0, 6), (k1, 1), (k2, 2)] false).Holds x := by
  have hq : (f1 : ℚ) + 2 * ex + 6 * n3 ≤ 73547 := by exact_mod_cast hal
  simp only [BetaKernel6409.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6409.eval,
    List.map, List.sum_cons, List.sum_nil, h0, hn3, hf1, hex]
  norm_num; linarith only [hq]

private theorem row_deriv {x : ℕ → ℚ} {k0 k1 : ℕ} {t n0 n1 : ℤ}
    (h0 : x 0 = 1) (ht : x 1 = t) (hn0 : x k0 = n0) (hn1 : x k1 = n1)
    (hd : 3 * t + 4 * (n0 + n1) ≤ 1048575) :
    (BetaKernel6409.Row.mk [(0, -1048575), (1, 3), (k0, 4), (k1, 4)] false).Holds x := by
  have hq : 3 * (t : ℚ) + 4 * ((n0 : ℚ) + n1) ≤ 1048575 := by exact_mod_cast hd
  simp only [BetaKernel6409.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6409.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ht, hn0, hn1]
  norm_num; linarith only [hq]

private theorem row_wfcap {x : ℕ → ℚ} {k0 k1 : ℕ} {n3 wf : ℕ}
    (h0 : x 0 = 1) (hn3 : x k0 = n3) (hwf : x k1 = wf) (hhi : wf ≤ 5518542 + 2 * n3) :
    (BetaKernel6409.Row.mk [(0, -5518542), (k0, -2), (k1, 1)] false).Holds x := by
  have hq : (wf : ℚ) ≤ 5518542 + 2 * (n3 : ℚ) := by exact_mod_cast hhi
  simp only [BetaKernel6409.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6409.eval,
    List.map, List.sum_cons, List.sum_nil, h0, hn3, hwf]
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

private theorem row_tax {x : ℕ → ℚ} {k0 k1 k2 k3 k4 k5 : ℕ} {t n0 n3 f1 ex n1 tau : ℤ}
    (h0 : x 0 = 1) (ht : x 1 = t) (hn0 : x k0 = n0) (hn3 : x k1 = n3)
    (hf1 : x k2 = f1) (hex : x k3 = ex) (hn1 : x k4 = n1) (htau : x k5 = tau)
    (htax : 27 * tau ≤ -3984642 + 25 * t + 42 * n0 + 16 * n1 - 16 * n3 + 16 * ex + 16 * f1) :
    (BetaKernel6409.Row.mk [(0, 3984642), (1, -25), (k0, -42), (k1, 16), (k2, -16), (k3, -16), (k4, -16), (k5, 27)] false).Holds x := by
  have hq : 27 * (tau : ℚ) ≤ -3984642 + 25 * t + 42 * n0 + 16 * n1 - 16 * n3 + 16 * ex + 16 * f1 := by exact_mod_cast htax
  simp only [BetaKernel6409.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6409.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ht, hn0, hn3, hf1, hex, hn1, htau]
  norm_num; linarith only [hq]

private theorem shortFail_PM2_S1 {x : ℕ → ℚ} (hx : x 0 = 1)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht : x 1 = t) (hn0 : x 716 = n₀) (hn3 : x 717 = n₃)
    (hE : x 719 = E) (hn1 : x 722 = n₁) (htau : x 725 = tau)
    (hfail : ¬B6409BetaMarked.Short.AffinePass 1 t n₀ n₁ n₃ E f tau) :
    BetaKernel6409.PM2.Seed1.Ticket2Failed x := by
  rw [B6409BetaMarked.Short.affine_failure 1 (Or.inl rfl)] at hfail
  unfold BetaKernel6409.PM2.Seed1.Ticket2Failed
  rcases hfail with h | h | h | h | h
  · left
    unfold B6409BetaMarked.Short.affineWeight at h
    have hi : (175649122 : ℤ) - 1554 * n₀ - 1554 * E - 1554 * n₁ - 2349 * tau ≤ 0 := by omega
    have hq : ((175649122 - 1554 * n₀ - 1554 * E - 1554 * n₁ - 2349 * tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq
    simp only [BetaKernel6409.Row.Holds, BetaKernel6409.PM2.Seed1.failure10, BetaKernel6409.eval, List.map, List.sum_cons, List.sum_nil, hx, hn0, hE, hn1, htau]
    norm_num; linarith only [hq]
  · right; left
    unfold B6409BetaMarked.Short.affineWeight at h
    have hi : (175649123 : ℤ) - t - 1554 * n₀ - 1554 * E - 1554 * n₁ - 2348 * tau ≤ 0 := by omega
    have hq : ((175649123 - t - 1554 * n₀ - 1554 * E - 1554 * n₁ - 2348 * tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq
    simp only [BetaKernel6409.Row.Holds, BetaKernel6409.PM2.Seed1.failure11, BetaKernel6409.eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hE, hn1, htau]
    norm_num; linarith only [hq]
  · right; right; left
    have hq : ((B6409BetaMarked.Short.encodedCorner 1 0 t n₀ n₁ n₃ E f tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
    simp only [B6409BetaMarked.Short.encodedCorner, ↓reduceIte] at hq; push_cast at hq
    simp only [BetaKernel6409.Row.Holds, BetaKernel6409.PM2.Seed1.failure12, BetaKernel6409.eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn3, hE, hn1, htau]
    norm_num at hq ⊢; linarith only [hq]
  · right; right; right; left
    have hq : ((B6409BetaMarked.Short.encodedCorner 1 1 t n₀ n₁ n₃ E f tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
    simp only [B6409BetaMarked.Short.encodedCorner, ↓reduceIte] at hq; push_cast at hq
    simp only [BetaKernel6409.Row.Holds, BetaKernel6409.PM2.Seed1.failure13, BetaKernel6409.eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn3, hE, hn1, htau]
    norm_num at hq ⊢; linarith only [hq]
  · right; right; right; right
    have hq : ((B6409BetaMarked.Short.encodedCorner 1 2 t n₀ n₁ n₃ E f tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
    simp only [B6409BetaMarked.Short.encodedCorner, ↓reduceIte] at hq; push_cast at hq
    simp only [BetaKernel6409.Row.Holds, BetaKernel6409.PM2.Seed1.failure14, BetaKernel6409.eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn3, hE, hn1, htau]
    norm_num at hq ⊢; linarith only [hq]

private theorem shortFail_PM2_S2 {x : ℕ → ℚ} (hx : x 0 = 1)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht : x 1 = t) (hn0 : x 716 = n₀) (hn3 : x 717 = n₃)
    (hE : x 719 = E) (hn1 : x 722 = n₁) (htau : x 725 = tau)
    (hfail : ¬B6409BetaMarked.Short.AffinePass 2 t n₀ n₁ n₃ E f tau) :
    BetaKernel6409.PM2.Seed2.Ticket2Failed x := by
  rw [B6409BetaMarked.Short.affine_failure 2 (Or.inr rfl)] at hfail
  unfold BetaKernel6409.PM2.Seed2.Ticket2Failed
  rcases hfail with h | h | h | h | h
  · left
    unfold B6409BetaMarked.Short.affineWeight at h
    have hi : (175649122 : ℤ) - 1554 * n₀ - 1554 * E - 1554 * n₁ - 2349 * tau ≤ 0 := by omega
    have hq : ((175649122 - 1554 * n₀ - 1554 * E - 1554 * n₁ - 2349 * tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq
    simp only [BetaKernel6409.Row.Holds, BetaKernel6409.PM2.Seed2.failure10, BetaKernel6409.eval, List.map, List.sum_cons, List.sum_nil, hx, hn0, hE, hn1, htau]
    norm_num; linarith only [hq]
  · right; left
    unfold B6409BetaMarked.Short.affineWeight at h
    have hi : (175649123 : ℤ) - t - 1554 * n₀ - 1554 * E - 1554 * n₁ - 2348 * tau ≤ 0 := by omega
    have hq : ((175649123 - t - 1554 * n₀ - 1554 * E - 1554 * n₁ - 2348 * tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq
    simp only [BetaKernel6409.Row.Holds, BetaKernel6409.PM2.Seed2.failure11, BetaKernel6409.eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hE, hn1, htau]
    norm_num; linarith only [hq]
  · right; right; left
    have hq : ((B6409BetaMarked.Short.encodedCorner 2 0 t n₀ n₁ n₃ E f tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
    simp only [B6409BetaMarked.Short.encodedCorner, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hq; push_cast at hq
    simp only [BetaKernel6409.Row.Holds, BetaKernel6409.PM2.Seed2.failure12, BetaKernel6409.eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn3, hE, hn1, htau]
    norm_num at hq ⊢; linarith only [hq]
  · right; right; right; left
    have hq : ((B6409BetaMarked.Short.encodedCorner 2 1 t n₀ n₁ n₃ E f tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
    simp only [B6409BetaMarked.Short.encodedCorner, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hq; push_cast at hq
    simp only [BetaKernel6409.Row.Holds, BetaKernel6409.PM2.Seed2.failure13, BetaKernel6409.eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn3, hE, hn1, htau]
    norm_num at hq ⊢; linarith only [hq]
  · right; right; right; right
    have hq : ((B6409BetaMarked.Short.encodedCorner 2 2 t n₀ n₁ n₃ E f tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
    simp only [B6409BetaMarked.Short.encodedCorner, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hq; push_cast at hq
    simp only [BetaKernel6409.Row.Holds, BetaKernel6409.PM2.Seed2.failure14, BetaKernel6409.eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn3, hE, hn1, htau]
    norm_num at hq ⊢; linarith only [hq]

/-! ### Model 4: PM2 (`BetaKernel6409.PM2`, level `j = 3`, dual Long + Short tickets) -/

theorem native_pm2_excluded_6409 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {s : KerD45Syzygy d.D} (p0 : s.P0 = 0) {p Q r : Fld[X]}
    (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (F : NativeRootLevel data) (level : F.j = 3)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 26394)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 73547)
    (denDegree : ℕ) (stable : J0Ledger.taxDegree d.D = denDegree)
    (unpaidLong : ¬B6409BetaMarked.Long.AffinePassFor f denDegree true)
    (unpaidShort : ¬B6409BetaMarked.Short.AffinePassFor f denDegree true) : False := by
  have e : F.modeledOrder = positiveModeOrder 2 := by
    unfold NativeRootLevel.modeledOrder; rw [level]; decide
  let B := PositiveLedger.native data G (fun i => (low.orderCap i).trans (by decide)) F 2 e
  have hm : B.mode = 2 := rfl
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
  have force := B6407GateOrdinary.forced_a3 d (fun i => d.orders ▸ low.orderCap i)
  let kd := mkKerD45KData s p0 m21
  let x := PositivePoint2.actual B hm kd
  have hx : x 0 = 1 := PositivePoint2.actual_zero B hm kd
  have c1 : x 1 = (j0Weight d.D : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 1 (by decide)]; rfl
  have c4 : x 4 = (data.e.natDegree : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 4 (by decide)]; rfl
  have c716 : x 716 = (d.D.n0 : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 716 (by decide)]; rfl
  have c717 : x 717 = (d.D.n3 : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 717 (by decide)]; rfl
  have c718 : x 718 = (J0Ledger.finiteOneCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 718 (by decide)]; rfl
  have c719 : x 719 = (J0Ledger.exceptionalCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 719 (by decide)]; rfl
  have c720 : x 720 = (d.D.W_F : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 720 (by decide)]; rfl
  have c722 : x 722 = (d.D.n1 : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 722 (by decide)]; rfl
  have c725 : x 725 = (J0Ledger.taxDegree d.D : ℚ) := by dsimp only [x]; rw [PositivePoint2.actual_base B hm kd 725 (by decide)]; rfl
  have c732 : x 732 = (d.D.a0 : ℚ) / 2097152 := by
    have h := PositivePoint2.actual_table B hm kd 5
    have hpb := (coordinatesB s kd).2.2.2.2.2.1
    change x 732 = pointB s kd 5 at h; rw [h, hpb]; rfl
  have c733 : x 733 = (d.D.a1 : ℚ) / 2097152 := by
    have h := PositivePoint2.actual_table B hm kd 6
    have hpb := (coordinatesB s kd).2.2.2.2.2.2.1
    change x 733 = pointB s kd 6 at h; rw [h, hpb]; rfl
  have c734 : x 734 = (d.D.a2 : ℚ) / 2097152 := by
    have h := PositivePoint2.actual_table B hm kd 7
    have hpb := (coordinatesB s kd).2.2.2.2.2.2.2.1
    change x 734 = pointB s kd 7 at h; rw [h, hpb]; rfl
  have c735 : x 735 = (d.D.a3 : ℚ) / 2097152 := by
    have h := PositivePoint2.actual_table B hm kd 8
    have hpb := (coordinatesB s kd).2.2.2.2.2.2.2.2.1
    change x 735 = pointB s kd 8 at h; rw [h, hpb]; rfl
  have hcard : 1482188 ≤ d.D.a0 + d.D.a1 + d.D.a2 + d.D.a3 := by
    have h := d.D.hAz_card; rwa [← d.D.a_sum_eq_card] at h
  have hsat : BetaKernel6409.Satisfies BetaKernel6409.PM2.rows x := by
    intro i hi
    by_cases hskip : ([118, 124, 695, 696, 697, 698, 699, 700, 701] : List ℕ).contains i = false
    · have hi_info : i < 695 ∧ i ≠ 118 ∧ i ≠ 124 := by
        have hsz := BetaKernel6409RowMatch.pm2_size9
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hskip
        clear * - hi hsz hskip; omega
      have h7sz_all := BetaKernel6409RowMatch.pm2_size7
      by_cases h1 : i < 18
      · have hns : ([] : List ℕ).contains i = false := rfl
        have h_old := PositivePoint2.native_old_holds B hm (nativeWindow low) p0 m21 low.orderCap
          (fun j _ => d.primitiveFibre j) ta al tax force i (by omega) (by omega) (by omega)
        exact BetaKernel6409RowMatch.holds_of_matchSlice positiveBeta2.rows BetaKernel6409.PM2.rows 0 0 18 []
          BetaKernel6409RowMatch.match_pm2_a i (Nat.zero_le i) (by omega) hi (by omega) hns
          (by rw [show 0 + (i - 0) = i by omega]; exact h_old)
      · by_cases h2 : i < 602
        · have hns : ([118, 124] : List ℕ).contains i = false := by
            simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact hi_info.2
          have hidx : 19 + (i - 18) = i + 1 := by omega
          have h_old := PositivePoint2.native_old_holds B hm (nativeWindow low) p0 m21 low.orderCap
            (fun j _ => d.primitiveFibre j) ta al tax force (i + 1) (by omega) (by omega) (by omega)
          exact BetaKernel6409RowMatch.holds_of_matchSlice positiveBeta2.rows BetaKernel6409.PM2.rows 19 18 584 [118, 124]
            BetaKernel6409RowMatch.match_pm2_b i (by omega) (by omega) hi (by omega) hns
            (by rw [hidx]; exact h_old)
        · have hns : ([] : List ℕ).contains i = false := rfl
          have hidx : 605 + (i - 602) = i + 3 := by omega
          have h_old := PositivePoint2.native_old_holds B hm (nativeWindow low) p0 m21 low.orderCap
            (fun j _ => d.primitiveFibre j) ta al tax force (i + 3) (by omega) (by omega) (by omega)
          exact BetaKernel6409RowMatch.holds_of_matchSlice positiveBeta2.rows BetaKernel6409.PM2.rows 605 602 93 []
            BetaKernel6409RowMatch.match_pm2_c i (by omega) (by omega) hi (by omega) hns
            (by rw [hidx]; exact h_old)
    · have hmem : i ∈ ([118, 124, 695, 696, 697, 698, 699, 700, 701] : List ℕ) := List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false hskip)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM2.rows BetaKernel6409RowMatch.pm2_extras BetaKernel6409RowMatch.pm2_extras_ok 118 hi _ (by simp [BetaKernel6409RowMatch.pm2_extras])
          (row_card hx c732 c733 c734 c735 hcard)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM2.rows BetaKernel6409RowMatch.pm2_extras BetaKernel6409RowMatch.pm2_extras_ok 124 hi _ (by simp [BetaKernel6409RowMatch.pm2_extras])
          (row_al hx c717 c718 c719 alphabet)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM2.rows BetaKernel6409RowMatch.pm2_extras BetaKernel6409RowMatch.pm2_extras_ok 695 hi _ (by simp [BetaKernel6409RowMatch.pm2_extras])
          (row_deriv hx c1 (c716.trans (Int.cast_natCast _).symm) (c722.trans (Int.cast_natCast _).symm) (deriv_int d low deriv))
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM2.rows BetaKernel6409RowMatch.pm2_extras BetaKernel6409RowMatch.pm2_extras_ok 696 hi _ (by simp [BetaKernel6409RowMatch.pm2_extras])
          (row_wfcap hx c717 c720 low.weightHi)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM2.rows BetaKernel6409RowMatch.pm2_extras BetaKernel6409RowMatch.pm2_extras_ok 697 hi _ (by simp [BetaKernel6409RowMatch.pm2_extras])
          (row_le_nat c718 c722 sub)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM2.rows BetaKernel6409RowMatch.pm2_extras BetaKernel6409RowMatch.pm2_extras_ok 698 hi _ (by simp [BetaKernel6409RowMatch.pm2_extras])
          (row_nonneg_nat c717)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM2.rows BetaKernel6409RowMatch.pm2_extras BetaKernel6409RowMatch.pm2_extras_ok 699 hi _ (by simp [BetaKernel6409RowMatch.pm2_extras])
          (row_nonneg_nat c4)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM2.rows BetaKernel6409RowMatch.pm2_extras BetaKernel6409RowMatch.pm2_extras_ok 700 hi _ (by simp [BetaKernel6409RowMatch.pm2_extras])
          (row_tan hx (c716.trans (Int.cast_natCast _).symm) (c718.trans (Int.cast_natCast _).symm) (c722.trans (Int.cast_natCast _).symm) ta)
      · exact BetaKernel6409RowMatch.holds_of_checkExtras BetaKernel6409.PM2.rows BetaKernel6409RowMatch.pm2_extras BetaKernel6409RowMatch.pm2_extras_ok 701 hi _ (by simp [BetaKernel6409RowMatch.pm2_extras])
          (row_tax hx c1 (c716.trans (Int.cast_natCast _).symm) (c717.trans (Int.cast_natCast _).symm)
            (c718.trans (Int.cast_natCast _).symm) (c719.trans (Int.cast_natCast _).symm)
            (c722.trans (Int.cast_natCast _).symm) (c725.trans (Int.cast_natCast _).symm) tax)
  have hfailL := longPass_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaidLong)
  have hfailS := shortPass_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaidShort)
  rcases hq with rfl | rfl
  · have htfL := longFail_S1 716 hx c1 (c716.trans (Int.cast_natCast _).symm) (c717.trans (Int.cast_natCast _).symm)
        (c718.trans (Int.cast_natCast _).symm) (c719.trans (Int.cast_natCast _).symm)
        (c722.trans (Int.cast_natCast _).symm) (c725.trans (Int.cast_natCast _).symm) hfailL
    rw [show longRow0 716 = BetaKernel6409.PM2.Seed1.failure00 from rfl,
        show longRow1 716 = BetaKernel6409.PM2.Seed1.failure01 from rfl,
        show longRow2S1 716 = BetaKernel6409.PM2.Seed1.failure02 from rfl,
        show longRow3S1 716 = BetaKernel6409.PM2.Seed1.failure03 from rfl,
        show longRow4S1 716 = BetaKernel6409.PM2.Seed1.failure04 from rfl] at htfL
    exact BetaKernel6409.PM2.Seed1.infeasible x hx hsat htfL
      (shortFail_PM2_S1 hx c1 (c716.trans (Int.cast_natCast _).symm) (c717.trans (Int.cast_natCast _).symm)
        (c719.trans (Int.cast_natCast _).symm) (c722.trans (Int.cast_natCast _).symm)
        (c725.trans (Int.cast_natCast _).symm) hfailS)
  · have htfL := longFail_S2 716 hx c1 (c716.trans (Int.cast_natCast _).symm) (c717.trans (Int.cast_natCast _).symm)
        (c718.trans (Int.cast_natCast _).symm) (c719.trans (Int.cast_natCast _).symm)
        (c722.trans (Int.cast_natCast _).symm) (c725.trans (Int.cast_natCast _).symm) hfailL
    rw [show longRow0 716 = BetaKernel6409.PM2.Seed2.failure00 from rfl,
        show longRow1 716 = BetaKernel6409.PM2.Seed2.failure01 from rfl,
        show longRow2S2 716 = BetaKernel6409.PM2.Seed2.failure02 from rfl,
        show longRow3S2 716 = BetaKernel6409.PM2.Seed2.failure03 from rfl,
        show longRow4S2 716 = BetaKernel6409.PM2.Seed2.failure04 from rfl] at htfL
    exact BetaKernel6409.PM2.Seed2.infeasible x hx hsat htfL
      (shortFail_PM2_S2 hx c1 (c716.trans (Int.cast_natCast _).symm) (c717.trans (Int.cast_natCast _).symm)
        (c719.trans (Int.cast_natCast _).symm) (c722.trans (Int.cast_natCast _).symm)
        (c725.trans (Int.cast_natCast _).symm) hfailS)

end ProximityPrize.SubmissionBinaryLower.BetaKernel6409Models
