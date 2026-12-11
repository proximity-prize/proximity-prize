import ProximityPrize.SubmissionBinaryLower.BetaKernel6410Bridge
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Scalar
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

/-! ### Common arithmetic helpers -/

theorem finiteOne_le_n1 (D : KerD45Data) : J0Ledger.finiteOneCount D ≤ D.n1 := by
  unfold J0Ledger.finiteOneCount nativeFiniteOneSites KerD45Data.n1
  exact Finset.card_le_card (fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)

theorem j0Weight_nonneg (D : KerD45Data) : 0 ≤ j0Weight D := by
  have lo := D.hWF_lo
  change 5242875 ≤ D.W_F + 1 at lo
  unfold j0Weight
  omega

theorem deriv_int {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (deriv : B6407SmallGateOrdinary.DerivativeGate f) :
    3 * j0Weight d.D + 4 * ((d.D.n0 : ℤ) + d.D.n1) ≤ 1048575 := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  obtain ⟨c0, c1, _, _⟩ := same_counts d cap
  have lo := d.D.hWF_lo
  change 5242875 ≤ d.D.W_F + 1 at lo
  have w : 5242874 ≤ d.D.W_F := by omega
  have h : 3 * (d.D.W_F - 5242874) + 4 * (d.D.n0 + d.D.n1) < 1048576 := by
    rw [d.weight, c0, c1]; exact deriv
  have hZ : (3 : ℤ) * (d.D.W_F - 5242874 : ℕ) + 4 * (d.D.n0 + d.D.n1 : ℕ) < 1048576 := by exact_mod_cast h
  push_cast [Nat.cast_sub w] at hZ
  unfold j0Weight; omega

theorem longPass_to_native {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (tau : ℕ)
    (unpaid : ¬B6410BetaMarked.Long.AffinePassFor f tau true) :
    ¬B6410BetaMarked.Long.AffinePass seed (j0Weight d.D) d.D.n0 d.D.n1 d.D.n3
      (J0Ledger.exceptionalCount d.D) (J0Ledger.finiteOneCount d.D) tau := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  obtain ⟨c0, c1, _, c3⟩ := same_counts d cap
  have ex := B6407H16Total.exceptional_eq_native d
  have ff := congrArg Finset.card (native_representative_marker_sites d).1
  change J0Ledger.finiteOneCount d.D = (B6407BetaMarked.finiteOnes f true).card at ff
  change B6407H16Total.exceptionalCount f = J0Ledger.exceptionalCount d.D at ex
  unfold j0Weight
  rw [d.weight, c0, c1, c3, ← ex, ff]
  exact unpaid

/-! ### Common row-satisfaction helpers -/

theorem row_al {x : ℕ → ℚ} {k0 k1 k2 : ℕ} {n3 f1 ex : ℕ}
    (h0 : x 0 = 1) (hn3 : x k0 = n3) (hf1 : x k1 = f1) (hex : x k2 = ex)
    (hal : f1 + 2 * ex + 6 * n3 ≤ 89241) :
    (BetaKernel6410.Row.mk [(0, -89241), (k0, 6), (k1, 1), (k2, 2)] false).Holds x := by
  have hq : (f1 : ℚ) + 2 * ex + 6 * n3 ≤ 89241 := by exact_mod_cast hal
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, hn3, hf1, hex]
  norm_num; linarith only [hq]

theorem row_tan10 {x : ℕ → ℚ} {k0 k1 : ℕ} {n0 n1 f1 : ℤ}
    (h0 : x 0 = 1) (h10 : x 10 = (n0 : ℚ) + n1) (hn0 : x k0 = n0) (hf1 : x k1 = f1)
    (hta : 6 * n0 + 3 * (n1 - f1) ≤ 31829) :
    (BetaKernel6410.Row.mk [(0, -31829), (10, 3), (k0, 3), (k1, -3)] false).Holds x := by
  have hq : 6 * (n0 : ℚ) + 3 * ((n1 : ℚ) - f1) ≤ 31829 := by exact_mod_cast hta
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, h10, hn0, hf1]
  norm_num; linarith only [hq]

theorem row_card {x : ℕ → ℚ} {k0 k1 k2 k3 : ℕ} {a0 a1 a2 a3 : ℕ}
    (h0 : x 0 = 1) (ha0 : x k0 = (a0 : ℚ) / 2097152) (ha1 : x k1 = (a1 : ℚ) / 2097152)
    (ha2 : x k2 = (a2 : ℚ) / 2097152) (ha3 : x k3 = (a3 : ℚ) / 2097152)
    (hcard : 1482028 ≤ a0 + a1 + a2 + a3) :
    (BetaKernel6410.Row.mk [(0, 370507), (k0, -524288), (k1, -524288), (k2, -524288), (k3, -524288)] false).Holds x := by
  have hq : (1482028 : ℚ) ≤ a0 + a1 + a2 + a3 := by exact_mod_cast hcard
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ha0, ha1, ha2, ha3]
  norm_num; linarith only [hq]

theorem row_bm {x : ℕ → ℚ} {kn0 kn3 kE kn1 ktau : ℕ}
    {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {t n0 n1 n3 E f tau : ℤ}
    (h0 : x 0 = 1) (ht : x 1 = t) (hn0 : x kn0 = n0) (hn3 : x kn3 = n3)
    (hE : x kE = E) (hn1 : x kn1 = n1) (htau : x ktau = tau)
    (ht0 : 0 ≤ t) (hn00 : 0 ≤ n0) (hn10 : 0 ≤ n1) (hn30 : 0 ≤ n3)
    (hE0 : 0 ≤ E) (hf0 : 0 ≤ f) (htau0 : 0 ≤ tau)
    (htan : 6 * n0 + 3 * (n1 - f) ≤ 31829)
    (halp : f + 2 * E + 6 * n3 ≤ 89241)
    (hder : 3 * t + 4 * (n0 + n1) ≤ 1048575)
    (htax : 27 * tau ≤ -3964362 + 25 * t + 42 * n0 + 16 * n1 - 16 * n3 + 16 * E + 16 * f)
    (hfail : ¬B6410BetaMarked.Long.AffinePass seed t n0 n1 n3 E f tau) :
    (BetaKernel6410.Row.mk [(0, -250639921530), (1, 1000000), (kn0, 2028101),
      (kn3, -1058704), (kE, 33), (kn1, 1013974), (ktau, -144269)] false).Holds x := by
  have hi := B6410BetaMarked.Long.conservative_of_failure_polytope seed hq
    ht0 hn00 hn10 hn30 hE0 hf0 htau0 htan halp hder htax hfail
  have hr : ((-250639921530 + 1000000 * t + 2028101 * n0 + 1013974 * n1 - 1058692 * n3 +
      33 * E - 144290 * tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
  push_cast at hr
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ht, hn0, hn3, hE, hn1, htau]
  norm_num; linarith only [hr]


theorem row_tax {x : ℕ → ℚ} {kn0 kn3 kf1 kE kn1 ktau : ℕ}
    {t n0 n1 n3 E f tau : ℤ}
    (h0 : x 0 = 1) (ht : x 1 = t) (hn0 : x kn0 = n0) (hn3 : x kn3 = n3)
    (hf1 : x kf1 = f) (hE : x kE = E) (hn1 : x kn1 = n1) (htau : x ktau = tau)
    (htax : 27 * tau ≤ -3964362 + 25 * t + 42 * n0 + 16 * n1 - 16 * n3 + 16 * E + 16 * f) :
    (BetaKernel6410.Row.mk [(0, 3964362), (1, -25), (kn0, -42), (kn3, 16),
      (kf1, -16), (kE, -16), (kn1, -16), (ktau, 27)] false).Holds x := by
  have hr : ((3964362 - 25 * t - 42 * n0 + 16 * n3 - 16 * f - 16 * E - 16 * n1 + 27 * tau : ℤ) : ℚ) ≤ 0 := by
    exact_mod_cast (by linarith only [htax] : 3964362 - 25 * t - 42 * n0 + 16 * n3 - 16 * f - 16 * E - 16 * n1 + 27 * tau ≤ 0)
  push_cast at hr
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ht, hn0, hn3, hf1, hE, hn1, htau]
  norm_num; linarith only [hr]

theorem row_le_nat {x : ℕ → ℚ} {k1 k2 : ℕ} {a b : ℕ}
    (h1 : x k1 = a) (h2 : x k2 = b) (hle : a ≤ b) :
    (BetaKernel6410.Row.mk [(k1, 1), (k2, -1)] false).Holds x := by
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h1, h2]
  norm_num; exact hle

theorem row_nonneg_nat {x : ℕ → ℚ} {k1 : ℕ} {a : ℕ} (h1 : x k1 = a) :
    (BetaKernel6410.Row.mk [(k1, -1)] false).Holds x := by
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h1]
  norm_num

theorem row_nonneg_int {x : ℕ → ℚ} {k1 : ℕ} {a : ℤ} (h1 : x k1 = a) (ha : 0 ≤ a) :
    (BetaKernel6410.Row.mk [(k1, -1)] false).Holds x := by
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h1]
  norm_num; exact ha

theorem row_le_int_scale {x : ℕ → ℚ} {k1 k2 : ℕ} {c a b : ℤ}
    (h1 : x k1 = a) (h2 : x k2 = b) (hle : c * a ≤ b) :
    (BetaKernel6410.Row.mk [(k1, c), (k2, -1)] false).Holds x := by
  have hq : (c : ℚ) * a ≤ b := by exact_mod_cast hle
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h1, h2]
  push_cast; norm_num; linarith only [hq]

theorem row_le_int_rev {x : ℕ → ℚ} {k1 k2 : ℕ} {a b : ℤ}
    (h1 : x k1 = b) (h2 : x k2 = a) (hle : a ≤ b) :
    (BetaKernel6410.Row.mk [(k1, -1), (k2, 1)] false).Holds x := by
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h1, h2]
  norm_num; exact hle

theorem row_eq_scale {x : ℕ → ℚ} {k1 k2 : ℕ} {c a b : ℤ}
    (h1 : x k1 = a) (h2 : x k2 = b) (heq : b = c * a) :
    (BetaKernel6410.Row.mk [(k1, -c), (k2, 1)] true).Holds x := by
  have hq : (b : ℚ) = (c : ℚ) * a := by exact_mod_cast heq
  simp only [BetaKernel6410.Row.Holds, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h1, h2]
  push_cast; norm_num; linarith only [hq]

theorem row_5m {x : ℕ → ℚ} {kn ku ka kmid km : ℕ} {c n u a mid m : ℤ}
    (hn : x kn = n) (hu : x ku = u) (ha : x ka = a) (hmid : x kmid = mid) (hm : x km = m)
    (hle : 5 * m + c * n ≤ a + mid + 8 * u) :
    (BetaKernel6410.Row.mk [(kn, c), (ku, -8), (ka, -1), (kmid, -1), (km, 5)] false).Holds x := by
  have hq : 5 * (m : ℚ) + (c : ℚ) * n ≤ a + mid + 8 * u := by exact_mod_cast hle
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, hn, hu, ha, hmid, hm]
  push_cast; norm_num; linarith only [hq]

theorem row_4m_cap {x : ℕ → ℚ} {kn ka km : ℕ} {n a m : ℤ}
    (hn : x kn = n) (ha : x ka = a) (hm : x km = m)
    (hle : 4 * m + 3 * n ≤ a) :
    (BetaKernel6410.Row.mk [(kn, 3), (ka, -1), (km, 4)] false).Holds x := by
  have hq : 4 * (m : ℚ) + 3 * n ≤ a := by exact_mod_cast hle
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, hn, ha, hm]
  norm_num; linarith only [hq]

theorem row_B_eq_a4m {x : ℕ → ℚ} {kn ka kmid km : ℕ} {n a mid m : ℤ}
    (hn : x kn = n) (ha : x ka = a) (hmid : x kmid = mid) (hm : x km = m)
    (heq : n + mid - 2 * m = a - 4 * m) :
    (BetaKernel6410.Row.mk [(kn, 1), (ka, -1), (kmid, 1), (km, 2)] true).Holds x := by
  have hq : (n : ℚ) + mid - 2 * m = a - 4 * m := by exact_mod_cast heq
  simp only [BetaKernel6410.Row.Holds, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, hn, ha, hmid, hm]
  norm_num; linarith only [hq]

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
