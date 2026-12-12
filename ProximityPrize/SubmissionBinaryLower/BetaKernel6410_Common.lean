import ProximityPrize.SubmissionBinaryLower.MarkedThirdFamily6412
import ProximityPrize.SubmissionBinaryLower.MarkedThirdFamilyB6413
import ProximityPrize.SubmissionBinaryLower.MarkedThirdFamilyA6414
import ProximityPrize.SubmissionBinaryLower.MarkedThirdFamilyD6416
import ProximityPrize.SubmissionBinaryLower.BetaKernelSparseCore6410
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Scalar
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback B6407P0Profile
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

theorem j0_native_tax_tight {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (S : KerD45Syzygy d.D) (hP0 : S.P0 = 0) (middle : d.D.gj 1 ≠ 0) :
    let D := d.D
    27 * (J0Ledger.taxDegree D : ℤ) ≤ -3984642 + 18 * j0Weight D + 7 * (D.gj 2).natDegree +
      42 * D.n0 + 16 * D.n1 - 16 * D.n3 + 16 * J0Ledger.exceptionalCount D + 16 * J0Ledger.finiteOneCount D := by
  dsimp only
  obtain ⟨highGate, planeGate⟩ := native_representative_beta_gates d low geom
  have e := native_zero_P0_global_odd_bound S hP0 middle low.orderCap (fun i _ => d.primitiveFibre i) highGate planeGate
  rw [sum_nativeOddSite_base d.D low.orderCap, sum_nativeOddSite_allowance d.D low.orderCap] at e
  have r := d.D.natDegree_ResY_le
  have n := d.D.n_sum_eq_N
  have lo := d.D.hWF_lo
  have sx : d.D.W_F - wY + 1 - fitLoad d.D ≤ (G_val d.D.W_F d.D.k d.D.Az - ((d.D.Az.filter fun i => d.D.k i = 0).card : ℤ)).toNat :=
    fit_slack_le_signed_gap d.D
  have gy : (G_val d.D.W_F d.D.k d.D.Az - ((d.D.Az.filter fun i => d.D.k i = 0).card : ℤ)).toNat ≤ 20971 := by
    have hi := low.gapHi
    change G_val d.D.W_F d.D.k d.D.Az ≤ 20971 at hi
    omega
  have ex : (nativeExceptionalTwoSites d.D).card = J0Ledger.exceptionalCount d.D := by
    rw [nativeExceptionalTwoSites_fibre]; rfl
  change d.D.ResY.natDegree ≤ 9 * d.D.W_F - 26214375 + 5 at r
  change d.D.n0 + d.D.n1 + d.D.n2 + d.D.n3 = 2097152 at n
  change 5242875 ≤ d.D.W_F + 1 at lo
  rw [ex] at e
  change 27 * (J0Ledger.taxDegree d.D : ℤ) ≤ _ at e
  simp only [show wY = 1048575 from rfl] at e sx ⊢
  unfold j0Weight J0Ledger.finiteOneCount
  omega

theorem longPass_to_native {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (tau : ℕ)
    (unpaid : ¬B6412ThirdMarked.Long.AffinePassFor f tau true) :
    ¬B6412ThirdMarked.Long.AffinePass seed (j0Weight d.D) d.D.n0 d.D.n1 d.D.n3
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

theorem longPassB_to_native {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (tau : ℕ)
    (unpaid : ¬B6413ThirdMarkedB.Long.AffinePassFor f tau true) :
    ¬B6413ThirdMarkedB.Long.AffinePass seed (j0Weight d.D) d.D.n0 d.D.n1 d.D.n3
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

theorem longPassA_to_native {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (tau : ℕ)
    (unpaid : ¬B6414ThirdMarkedA.Long.AffinePassFor f tau true) :
    ¬B6414ThirdMarkedA.Long.AffinePass seed (j0Weight d.D) d.D.n0 d.D.n1 d.D.n3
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

theorem longPassD_to_native {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (tau : ℕ)
    (unpaid : ¬B6416ThirdMarkedD.Long.AffinePassFor f tau true) :
    ¬B6416ThirdMarkedD.Long.AffinePass seed (j0Weight d.D) d.D.n0 d.D.n1 d.D.n3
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

theorem g2_le_j0Weight (D : KerD45Data) : ((D.gj 2).natDegree : ℤ) ≤ j0Weight D := by
  have h := D.natDegree_gj_le 2
  have lo := D.hWF_lo
  change (D.gj 2).natDegree ≤ D.W_F + 1 - 5242875 at h
  change 5242875 ≤ D.W_F + 1 at lo
  unfold j0Weight; omega

theorem multibank4_payment_or_all_fail {Pay F1 F2 F3 F4 : Prop}
    (h1 : Pay ∨ F1) (h2 : Pay ∨ F2) (h3 : Pay ∨ F3) (h4 : Pay ∨ F4) :
    Pay ∨ (F1 ∧ F2 ∧ F3 ∧ F4) := by
  rcases h1 with p | f1; · exact Or.inl p
  rcases h2 with p | f2; · exact Or.inl p
  rcases h3 with p | f3; · exact Or.inl p
  rcases h4 with p | f4; · exact Or.inl p
  exact Or.inr ⟨f1, f2, f3, f4⟩

/-! ### Common row-satisfaction helpers -/

theorem row_al {x : ℕ → ℚ} {k0 k1 k2 : ℕ} {n3 f1 ex : ℕ}
    (h0 : x 0 = 1) (hn3 : x k0 = n3) (hf1 : x k1 = f1) (hex : x k2 = ex)
    (hal : f1 + 2 * ex + 6 * n3 ≤ 126769) :
    (BetaKernel6410.Row.mk [(0, -126769), (k0, 6), (k1, 1), (k2, 2)] false).Holds x := by
  have hq : (f1 : ℚ) + 2 * ex + 6 * n3 ≤ 126769 := by exact_mod_cast hal
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, hn3, hf1, hex]
  norm_num; linarith only [hq]

theorem row_tan10 {x : ℕ → ℚ} {k0 k1 : ℕ} {n0 n1 f1 : ℤ}
    (h0 : x 0 = 1) (h10 : x 10 = (n0 : ℚ) + n1) (hn0 : x k0 = n0) (hf1 : x k1 = f1)
    (hta : 6 * n0 + 3 * (n1 - f1) ≤ 43913) :
    (BetaKernel6410.Row.mk [(0, -43913), (10, 3), (k0, 3), (k1, -3)] false).Holds x := by
  have hq : 6 * (n0 : ℚ) + 3 * ((n1 : ℚ) - f1) ≤ 43913 := by exact_mod_cast hta
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, h10, hn0, hf1]
  norm_num; linarith only [hq]

theorem row_card {x : ℕ → ℚ} {k0 k1 k2 k3 : ℕ} {a0 a1 a2 a3 : ℕ}
    (h0 : x 0 = 1) (ha0 : x k0 = (a0 : ℚ) / 2097152) (ha1 : x k1 = (a1 : ℚ) / 2097152)
    (ha2 : x k2 = (a2 : ℚ) / 2097152) (ha3 : x k3 = (a3 : ℚ) / 2097152)
    (hcard : 1481627 ≤ a0 + a1 + a2 + a3) :
    (BetaKernel6410.Row.mk [(0, 1481627), (k0, -2097152), (k1, -2097152), (k2, -2097152), (k3, -2097152)] false).Holds x := by
  have hq : (1481627 : ℚ) ≤ a0 + a1 + a2 + a3 := by exact_mod_cast hcard
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ha0, ha1, ha2, ha3]
  norm_num; linarith only [hq]

theorem row_taxCap_7x2_at {x : ℕ → ℚ} {kn0 kn3 kf kE kn1 ktau : ℕ} {t g2 n0 n1 n3 E f tau : ℤ}
    (h0 : x 0 = 1) (ht : x 1 = t) (hg2 : x 2 = g2)
    (hn0 : x kn0 = n0) (hn3 : x kn3 = n3) (hf : x kf = f) (hE : x kE = E)
    (hn1 : x kn1 = n1) (htau : x ktau = tau)
    (htax : 27 * tau ≤ -3984642 + 18 * t + 7 * g2 + 42 * n0 + 16 * n1 - 16 * n3 + 16 * E + 16 * f) :
    (BetaKernel6410.Row.mk [(0, 3984642), (1, -18), (2, -7), (kn0, -42), (kn3, 16), (kf, -16), (kE, -16), (kn1, -16), (ktau, 27)] false).Holds x := by
  have hq : 27 * (tau : ℚ) ≤ -3984642 + 18 * t + 7 * g2 + 42 * n0 + 16 * n1 - 16 * n3 + 16 * E + 16 * f := by
    exact_mod_cast htax
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ht, hg2, hn0, hn3, hf, hE, hn1, htau]
  norm_num; linarith only [hq]

theorem row_bm {x : ℕ → ℚ} {kn0 kn3 kE kn1 ktau : ℕ}
    {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {t n0 n1 n3 E f tau : ℤ}
    (h0 : x 0 = 1) (ht : x 1 = t) (hn0 : x kn0 = n0) (hn3 : x kn3 = n3)
    (hE : x kE = E) (hn1 : x kn1 = n1) (htau : x ktau = tau)
    (ht0 : 0 ≤ t) (hn00 : 0 ≤ n0) (hn10 : 0 ≤ n1) (hn30 : 0 ≤ n3)
    (hE0 : 0 ≤ E) (hf0 : 0 ≤ f) (htau0 : 0 ≤ tau)
    (htan : 6 * n0 + 3 * (n1 - f) ≤ 43913)
    (halp : f + 2 * E + 6 * n3 ≤ 126769)
    (hder : 3 * t + 4 * (n0 + n1) ≤ 1048575)
    (htax : 27 * tau ≤ -3984642 + 25 * t + 42 * n0 + 16 * n1 - 16 * n3 + 16 * E + 16 * f)
    (hsub : f ≤ n1) (hfail : ¬B6412ThirdMarked.Long.AffinePass seed t n0 n1 n3 E f tau) :
    (BetaKernel6410.Row.mk [(0, -248365338485275), (1, 1000000000), (kn0, 1813694675),
      (kn3, -915886858), (kE, -10574647), (kn1, 901363204), (ktau, -192890926)] false).Holds x := by
  have hi := B6412ThirdMarked.Long.conservative_of_failure_polytope seed hq
    ht0 hn00 hn10 hn30 hE0 hf0 htau0 hsub htan halp hder htax hfail
  simp only [zero_mul, add_zero] at hi
  have hr : ((-248365338485275+1000000000*t+1813694675*n0+901363204*n1-915886858*n3-10574647*E-192890926*tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
  push_cast at hr
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ht, hn0, hn3, hE, hn1, htau]
  norm_num; linarith only [hr]

theorem row_bm_B {x : ℕ → ℚ} {kn0 kn3 kE kn1 ktau : ℕ}
    {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {t n0 n1 n3 E f tau : ℤ}
    (h0 : x 0 = 1) (ht : x 1 = t) (hn0 : x kn0 = n0) (hn3 : x kn3 = n3)
    (hE : x kE = E) (hn1 : x kn1 = n1) (htau : x ktau = tau)
    (ht0 : 0 ≤ t) (hn00 : 0 ≤ n0) (hn10 : 0 ≤ n1) (hn30 : 0 ≤ n3)
    (hE0 : 0 ≤ E) (hf0 : 0 ≤ f) (htau0 : 0 ≤ tau)
    (htan : 6 * n0 + 3 * (n1 - f) ≤ 43913)
    (halp : f + 2 * E + 6 * n3 ≤ 126769)
    (hder : 3 * t + 4 * (n0 + n1) ≤ 1048575)
    (htax : 27 * tau ≤ -3984642 + 25 * t + 42 * n0 + 16 * n1 - 16 * n3 + 16 * E + 16 * f)
    (hsub : f ≤ n1) (hfail : ¬B6413ThirdMarkedB.Long.AffinePass seed t n0 n1 n3 E f tau) :
    (BetaKernel6410.Row.mk [(0, -254657855587783), (1, 1000000000), (kn0, 2216114035),
      (kn3, -1095135619), (kE, 2261), (kn1, 1107787841), (ktau, -121674963)] false).Holds x := by
  have hi := B6413ThirdMarkedB.Long.conservative_of_failure_polytope seed hq
    ht0 hn00 hn10 hn30 hE0 hf0 htau0 hsub htan halp hder htax hfail
  simp only [zero_mul, add_zero] at hi
  have hr : ((-254657855587783+1000000000*t+2216114035*n0+1107787841*n1-1095135619*n3+2261*E-121674963*tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
  push_cast at hr
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ht, hn0, hn3, hE, hn1, htau]
  norm_num; linarith only [hr]

theorem row_bm_A {x : ℕ → ℚ} {kn0 kn3 kE kn1 ktau : ℕ}
    {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {t n0 n1 n3 E f tau : ℤ}
    (h0 : x 0 = 1) (ht : x 1 = t) (hn0 : x kn0 = n0) (hn3 : x kn3 = n3)
    (hE : x kE = E) (hn1 : x kn1 = n1) (htau : x ktau = tau)
    (ht0 : 0 ≤ t) (hn00 : 0 ≤ n0) (hn10 : 0 ≤ n1) (hn30 : 0 ≤ n3)
    (hE0 : 0 ≤ E) (hf0 : 0 ≤ f) (htau0 : 0 ≤ tau)
    (htan : 6 * n0 + 3 * (n1 - f) ≤ 43913)
    (halp : f + 2 * E + 6 * n3 ≤ 126769)
    (hder : 3 * t + 4 * (n0 + n1) ≤ 1048575)
    (htax : 27 * tau ≤ -3984642 + 25 * t + 42 * n0 + 16 * n1 - 16 * n3 + 16 * E + 16 * f)
    (hsub : f ≤ n1) (hfail : ¬B6414ThirdMarkedA.Long.AffinePass seed t n0 n1 n3 E f tau) :
    (BetaKernel6410.Row.mk [(0, -264126710817683), (1, 1000000000), (kn0, 2574276654),
      (kn3, -1083860566), (kE, 868), (kn1, 1286934429), (ktau, -51108885)] false).Holds x := by
  have hi := B6414ThirdMarkedA.Long.conservative_of_failure_polytope seed hq
    ht0 hn00 hn10 hn30 hE0 hf0 htau0 hsub htan halp hder htax hfail
  simp only [zero_mul, add_zero] at hi
  have hr : ((-264126710817683+1000000000*t+2574276654*n0+1286934429*n1-1083860566*n3+868*E-51108885*tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
  push_cast at hr
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ht, hn0, hn3, hE, hn1, htau]
  norm_num; linarith only [hr]

theorem row_bm_D {x : ℕ → ℚ} {kn0 kn3 kE kn1 ktau : ℕ}
    {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {t n0 n1 n3 E f tau : ℤ}
    (h0 : x 0 = 1) (ht : x 1 = t) (hn0 : x kn0 = n0) (hn3 : x kn3 = n3)
    (hE : x kE = E) (hn1 : x kn1 = n1) (htau : x ktau = tau)
    (ht0 : 0 ≤ t) (hn00 : 0 ≤ n0) (hn10 : 0 ≤ n1) (hn30 : 0 ≤ n3)
    (hE0 : 0 ≤ E) (hf0 : 0 ≤ f) (htau0 : 0 ≤ tau)
    (htan : 6 * n0 + 3 * (n1 - f) ≤ 43913)
    (halp : f + 2 * E + 6 * n3 ≤ 126769)
    (hder : 3 * t + 4 * (n0 + n1) ≤ 1048575)
    (htax : 27 * tau ≤ -3984642 + 25 * t + 42 * n0 + 16 * n1 - 16 * n3 + 16 * E + 16 * f)
    (hsub : f ≤ n1) (hfail : ¬B6416ThirdMarkedD.Long.AffinePass seed t n0 n1 n3 E f tau) :
    (BetaKernel6410.Row.mk [(0, -247521112836568), (1, 1000000000), (kn0, 1767742850),
      (kn3, -902515226), (kE, -19333690), (kn1, 873982652), (ktau, -205115001)] false).Holds x := by
  have hi := B6416ThirdMarkedD.Long.conservative_of_failure_polytope seed hq
    ht0 hn00 hn10 hn30 hE0 hf0 htau0 hsub htan halp hder htax hfail
  simp only [zero_mul, add_zero] at hi
  have hr : ((-247521112836568+1000000000*t+1767742850*n0+873982652*n1-902515226*n3-19333690*E-205115001*tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
  push_cast at hr
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, ht, hn0, hn3, hE, hn1, htau]
  norm_num; linarith only [hr]

theorem row_n3_le_N3 {x : ℕ → ℚ} {kn3 : ℕ} {n3 : ℕ}
    (h0 : x 0 = 1) (hn3 : x kn3 = n3) (hle : n3 ≤ 21128) :
    (BetaKernel6410.Row.mk [(0, -21128), (kn3, 1)] false).Holds x := by
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, h0, hn3]
  norm_num; exact hle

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

theorem row_le_int_fwd {x : ℕ → ℚ} {k1 k2 : ℕ} {a b : ℤ}
    (h1 : x k1 = a) (h2 : x k2 = b) (hle : a ≤ b) :
    (BetaKernel6410.Row.mk [(k1, 1), (k2, -1)] false).Holds x := by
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

theorem row_eq_scale_rev {x : ℕ → ℚ} {k1 k2 : ℕ} {c a b : ℤ}
    (h1 : x k1 = b) (h2 : x k2 = a) (heq : b = c * a) :
    (BetaKernel6410.Row.mk [(k1, 1), (k2, -c)] true).Holds x := by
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

theorem row_e5m {x : ℕ → ℚ} {ku ka kmid km : ℕ} {u a mid m : ℤ}
    (hu : x ku = u) (ha : x ka = a) (hmid : x kmid = mid) (hm : x km = m)
    (hle : 5 * m ≤ a + mid + 8 * u) :
    (BetaKernel6410.Row.mk [(ku, -8), (ka, -1), (kmid, -1), (km, 5)] false).Holds x := by
  have hq : 5 * (m : ℚ) ≤ a + mid + 8 * u := by exact_mod_cast hle
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, hu, ha, hmid, hm]
  push_cast; norm_num; linarith only [hq]

theorem row_det0 {x : ℕ → ℚ} {ka krho : ℕ} {a rho : ℤ}
    (ha : x ka = a) (hrho : x krho = rho) (hle : 0 ≤ a + 2 * rho) :
    (BetaKernel6410.Row.mk [(ka, -1), (krho, -2)] false).Holds x := by
  have hq : (0 : ℚ) ≤ a + 2 * rho := by exact_mod_cast hle
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, ha, hrho]
  norm_num; linarith only [hq]

theorem row_pl0 {x : ℕ → ℚ} {kn ka km krho : ℕ} {n a m rho : ℤ}
    (hn : x kn = n) (ha : x ka = a) (hm : x km = m) (hrho : x krho = rho)
    (hle : m ≤ 2 * a + 4 * rho - n) :
    (BetaKernel6410.Row.mk [(kn, 1), (ka, -2), (km, 1), (krho, -4)] false).Holds x := by
  have hq : (m : ℚ) ≤ 2 * a + 4 * rho - n := by exact_mod_cast hle
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, hn, ha, hm, hrho]
  norm_num; linarith only [hq]

theorem row_g52_0 {x : ℕ → ℚ} {ka krho : ℕ} {a rho : ℤ}
    (ha : x ka = a) (hrho : x krho = rho) (hle : 0 ≤ a + 4 * rho) :
    (BetaKernel6410.Row.mk [(ka, -1), (krho, -4)] false).Holds x := by
  have hq : (0 : ℚ) ≤ a + 4 * rho := by exact_mod_cast hle
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil, ha, hrho]
  norm_num; linarith only [hq]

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
