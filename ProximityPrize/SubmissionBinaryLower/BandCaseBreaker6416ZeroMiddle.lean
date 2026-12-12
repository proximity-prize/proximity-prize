import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6416NativePayer
import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile
import ProximityPrize.SubmissionBinaryLower.H16TotalDecision6407

set_option Elab.async false

/-! # Unconditional `64.16` `ZeroMiddle branch21` Breaker (`rGt=true, r4g4=true, bCase=3`)
Closes the ONLY `ZeroMiddle` branch failing at `64.16` (`A = 1,481,627, chg = 63,384, N3 = 21,128`)
using ONLY `H16Total` (`B6407H16Total.EncodedPass`) + `B6416RTNative` (`d = 1500, H ≤ 40*q`),
without needing `H16Extended` or `MarkedThird`. -/

namespace ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6416ZeroMiddle

open Polynomial B6401Params B6402HardFactor B6407IntFarkas
open B6407Table4Common B6407NativeLabelAssembly B6407NativePlace B6407ExteriorNative
open BetaKernel.Table BetaKernel.Table.ZeroMiddle
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000

def H16TotalFailure6416 (wf n0 n1 n3 E : ℚ) : Prop :=
  ((-21527169931644637801652 : ℚ) + 3897828614895838 * wf + 10733513081111996 * n0 + 5365823801004356 * n1 - 3415371313416986 * n3 + 4708424560 * E ≤ 0) ∨
  ((-21527137695824842725738 : ℚ) + 3897828177470696 * wf + 10733516270788754 * n0 + 5365827593057234 * n1 - 3415195363687052 * n3 + 9102643680 * E ≤ 0) ∨
  ((-43054339839370149367270 : ℚ) + 7795657225460734 * wf + 21467026150297830 * n0 + 10731647596046670 * n1 - 6830742623039108 * n3 + 9416849120 * E ≤ 0) ∨
  ((-43054275367730559215442 : ℚ) + 7795656350610450 * wf + 21467032529651346 * n0 + 10731655180152426 * n1 - 6830390723579240 * n3 + 18205287360 * E ≤ 0)

def RTNativeFailure6416 (wf n0 n1 n3 E : ℚ) : Prop :=
  ((-16398364975 : ℚ) + 3000 * wf - 510 * n0 - 510 * n1 + 3998 * n3 - 510 * E < 0) ∨
  ((-16393122100 : ℚ) + 2999 * wf - 510 * n0 - 510 * n1 + 3998 * n3 - 510 * E < 0) ∨
  ((-1902905769379347468363098 : ℚ) + 344897916609318760 * wf + 690198352624746548 * n0 + 412035110271035734 * n1 - 540671064916468080 * n3 + 438820020460 * E ≤ 0) ∨
  ((-1902989082364090073249178 : ℚ) + 344913493469585665 * wf + 690231672249892558 * n0 + 412054197830595474 * n1 - 540691545631130460 * n3 + 678862500760 * E ≤ 0) ∨
  ((-3805811536996721605312656 : ℚ) + 689795832899282003 * wf + 1380396704610416402 * n0 + 824070220160554452 * n1 - 1081342129332307906 * n3 + 877640040920 * E ≤ 0) ∨
  ((-3805978162966206815084816 : ℚ) + 689826986619815813 * wf + 1380463343860708422 * n0 + 824108395279673932 * n1 - 1081383090761632666 * n3 + 1357725001520 * E ≤ 0)

private theorem rat_pos {n : ℤ} (h : 0 < (n : ℚ)) : 0 < n := by exact_mod_cast h
private theorem rat_nonneg {n : ℤ} (h : 0 ≤ (n : ℚ)) : 0 ≤ n := by exact_mod_cast h

private theorem native_charge_6416 {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d) :
    exceptional d.D + 3 * d.D.n3 ≤ 63384 := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have n3 := (B6407GateOrdinary.same_counts d cap).2.2.2
  have ex := congrArg Finset.card (native_representative_marker_sites d).2
  rw [nativeExceptionalTwoSites_fibre] at ex
  change exceptional d.D = (B6407LabelAlphabet.exceptions f).card at ex
  change d.D.n3 = (B6407LabelAlphabet.forced f).card at n3
  have h := window.charge
  unfold B6407LabelAlphabet.charge at h
  rw [← ex, ← n3] at h
  omega

theorem encoded_rooms_pos_6416 {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d) :
    0 ≤ (207561319 : ℤ) - 160 * ((d.D.n0 : ℤ) + d.D.n1 + exceptional d.D) + 1940 * d.D.n3 ∧
    0 ≤ (212804194 : ℤ) - d.D.W_F - 160 * ((d.D.n0 : ℤ) + d.D.n1 + exceptional d.D) + 1940 * d.D.n3 := by
  have hsum := d.D.n_sum_eq_N
  have hacard : 1481627 ≤ d.D.a0 + d.D.a1 + d.D.a2 + d.D.a3 := by
    rw [d.D.a_sum_eq_card]; exact d.D.hAz_card
  have hshl : d.D.a0 + d.D.a1 + d.D.a2 + d.D.a3 ≤ 1482999 := by
    rw [d.D.a_sum_eq_card]; exact low.shell
  have hle := d.D.a_le_n
  have hgap := low.gapHi
  rw [gap_native] at hgap
  have hwlo : 5242874 ≤ d.D.W_F := by have := d.D.hWF_lo; change 5242875 ≤ d.D.W_F + 1 at this; omega
  have hwhi : d.D.W_F ≤ 5540540 := low.degreeHi
  have hn3 : d.D.n3 ≤ 21128 := low.n3Cap
  have hchg : exceptional d.D + 3 * d.D.n3 ≤ 63384 := native_charge_6416 d window low
  change d.D.n0 + d.D.n1 + d.D.n2 + d.D.n3 = 2097152 at hsum
  omega

theorem h16total_failure_of_encoded {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    (no : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    H16TotalFailure6416 d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) := by
  obtain ⟨hr1, hr2⟩ := encoded_rooms_pos_6416 d window low
  by_contra bad
  apply no
  unfold H16TotalFailure6416 at bad
  push_neg at bad
  obtain ⟨h1, h2, h3, h4⟩ := bad
  refine ⟨hr1, hr2, ?_⟩
  intro qp hq upper
  apply rat_pos
  rcases hq with rfl | rfl <;> cases upper <;>
    simp only [B6407H16Total.encodedMargin, ↓reduceIte, OfNat.ofNat_ne_one, Bool.false_eq_true] <;>
    push_cast <;> linarith only [h1, h2, h3, h4]

theorem rt_failure_of_encoded {wf n0 n1 n3 e : ℤ}
    (no : ¬B6416RTNative.EncodedPass wf n0 n1 n3 e) :
    RTNativeFailure6416 wf n0 n1 n3 e := by
  by_contra bad
  apply no
  unfold RTNativeFailure6416 at bad
  push_neg at bad
  obtain ⟨hr1, hr2, h1, h2, h3, h4⟩ := bad
  refine ⟨rat_nonneg (by push_cast; linarith only [hr1]),
    rat_nonneg (by push_cast; linarith only [hr2]), ?_⟩
  intro qp hq upper
  apply rat_pos
  rcases hq with rfl | rfl <;> cases upper <;>
    simp only [B6416RTNative.encodedMargin, ↓reduceIte, OfNat.ofNat_ne_one, Bool.false_eq_true] <;>
    push_cast <;> linarith only [h1, h2, h3, h4]

private lemma phys_whi {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} {d : NativeAt f z P Az} (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s) :
    (1048575 : ℚ) * w.point 20 - 4194304 * w.point 3 ≤ 5518542 := by
  have h1 : (d.D.W_F : ℚ) ≤ 5518542 + 2 * (d.D.n3 : ℚ) := by exact_mod_cast low.weightHi
  have hw := w.weight; have hn := w.n3
  simp only [show wY = 1048575 from rfl, show N = 2097152 from rfl, Nat.cast_ofNat] at hw hn
  linarith only [h1, hw, hn]

private lemma phys_wlo {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    {s : KerD45Syzygy d.D} (w : Witness d.D s) :
    (5242874 : ℚ) ≤ 1048575 * w.point 20 := by
  have h1 : 5242874 ≤ d.D.W_F := by have := d.D.hWF_lo; change 5242875 ≤ d.D.W_F + 1 at this; omega
  have h1q : (5242874 : ℚ) ≤ (d.D.W_F : ℚ) := by exact_mod_cast h1
  have hw := w.weight
  simp only [show wY = 1048575 from rfl, Nat.cast_ofNat] at hw
  linarith only [h1q, hw]

private lemma phys_dhi {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} {d : NativeAt f z P Az} (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s) :
    (1048575 : ℚ) * w.point 20 ≤ 5540540 := by
  have h1 : (d.D.W_F : ℚ) ≤ 5540540 := by exact_mod_cast low.degreeHi
  have hw := w.weight
  simp only [show wY = 1048575 from rfl, Nat.cast_ofNat] at hw
  linarith only [h1, hw]

private lemma phys_chg {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s) :
    (exceptional d.D : ℚ) + 6291456 * w.point 3 ≤ 63384 := by
  have h : (exceptional d.D : ℚ) + 3 * (d.D.n3 : ℚ) ≤ 63384 := by exact_mod_cast native_charge_6416 d window low
  have hn := w.n3
  simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at hn
  linarith only [h, hn]

private def p_21_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_21_0 : checkPick (rows true true 3) p_21_0 (1, 1) = true := by decide +kernel
private theorem r_21_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_0
  norm_num [p_21_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_21_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_21_1 : checkPick (rows true true 3) p_21_1 (2, 0) = true := by decide +kernel
private theorem r_21_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_1
  norm_num [p_21_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_21_2 : SparseRow := ⟨[(11, 67108864), (17, 8388608), (10, -8388608), (20, -33554432)], -83885960, 8388608⟩
private theorem c_21_2 : checkPick (rows true true 3) p_21_2 (0, 14) = true := by decide +kernel
private theorem r_21_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (10 : Fin 21) + (8388608 : ℚ) * x (11 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-4194304 : ℚ) * x (20 : Fin 21) ≤ (-10485745 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_2
  norm_num [p_21_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_21_3 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_21_3 : checkPick (rows true true 3) p_21_3 (0, 17) = true := by decide +kernel
private theorem r_21_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_3
  norm_num [p_21_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_21_4 : SparseRow := ⟨[(1, 8388608), (2, 50331648), (3, 100663296), (4, 50331648), (11, -25165824), (17, -8388608)], 120, 8388608⟩
private theorem c_21_4 : checkPick (rows true true 3) p_21_4 (0, 24) = true := by decide +kernel
private theorem r_21_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (1 : Fin 21) + (6291456 : ℚ) * x (2 : Fin 21) + (12582912 : ℚ) * x (3 : Fin 21) + (6291456 : ℚ) * x (4 : Fin 21) + (-3145728 : ℚ) * x (11 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_4
  norm_num [p_21_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_21_5 : SparseRow := ⟨[(0, -50331648), (1, -33554432), (14, -16777216), (15, -50331648), (9, -41943040), (11, -16777216)], -25165704, 8388608⟩
private theorem c_21_5 : checkPick (rows true true 3) p_21_5 (0, 29) = true := by decide +kernel
private theorem r_21_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (-6291456 : ℚ) * x (0 : Fin 21) + (-4194304 : ℚ) * x (1 : Fin 21) + (-5242880 : ℚ) * x (9 : Fin 21) + (-2097152 : ℚ) * x (11 : Fin 21) + (-2097152 : ℚ) * x (14 : Fin 21) + (-6291456 : ℚ) * x (15 : Fin 21) ≤ (-3145713 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_5
  norm_num [p_21_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_21_6 : SparseRow := ⟨[(9, 33554432), (0, -67108864), (1, -25165824), (14, -41943040), (15, -92274688), (16, -67108864), (10, -16777216), (17, -8388608), (2, 25165824), (3, 25165824)], 120, 8388608⟩
private theorem c_21_6 : checkPick (rows true true 3) p_21_6 (0, 30) = true := by decide +kernel
private theorem r_21_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (-8388608 : ℚ) * x (0 : Fin 21) + (-3145728 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (4194304 : ℚ) * x (9 : Fin 21) + (-2097152 : ℚ) * x (10 : Fin 21) + (-5242880 : ℚ) * x (14 : Fin 21) + (-11534336 : ℚ) * x (15 : Fin 21) + (-8388608 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_6
  norm_num [p_21_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]



/-- Unconditional `64.16` closure of `ZeroMiddle branch21` (`rGt=true, r4g4=true, bCase=3`)
from `H16Total` failure + `B6416RTNative` failure. -/
theorem branch21_excluded_6416 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = true) (hb : w.r4g4 = true) (hc : w.bCase = 3)
    (unpaidTotal : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (unpaidRT : ¬B6416RTNative.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) : False := by
  have fail := h16total_failure_of_encoded d window low unpaidTotal
  have rtFail := rt_failure_of_encoded unpaidRT
  unfold RTNativeFailure6416 at rtFail
  push_cast at rtFail
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  have hw := w.weight; have hn0 := w.n0; have hn1 := w.n1; have hn3 := w.n3
  have hE0 : (0 : ℚ) ≤ exceptional d.D := Nat.cast_nonneg _
  simp only [show wY = 1048575 from rfl, show N = 2097152 from rfl, Nat.cast_ofNat] at hw hn0 hn1 hn3
  rcases rtFail with hRT | hRT | hRT | hRT | hRT | hRT <;>
    rcases fail with hfail | hfail | hfail | hfail <;>
    linarith only [hRT, hfail, hw, hn0, hn1, hn3, hE0,
      r_21_0 w.point ub eq, r_21_1 w.point ub eq, r_21_2 w.point ub eq,
      r_21_3 w.point ub eq, r_21_4 w.point ub eq, r_21_5 w.point ub eq, r_21_6 w.point ub eq,
      phys_whi low w, phys_wlo d w, phys_dhi low w, phys_chg d window low w,
      w.nonnegative 0, w.nonnegative 1, w.nonnegative 3, w.nonnegative 4,
      w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]

/-- Direct drop-in payment-or-impossible theorem on `ZeroMiddle branch21` at `64.16`. -/
theorem branch21_payment_6416 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, B6401FactorBound.G_val f.WF f.k (Az z) < 20972)
    (z : K) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = true) (hb : w.r4g4 = true) (hc : w.bCase = 3)
    (unpaidTotal : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q) := by
  rcases B6416RTNative.either_payment_or_failed_with_reserve hq f window S P Az native gap z d low with pay | failed
  · exact pay
  · exact (branch21_excluded_6416 d window low w ha hb hc unpaidTotal
      (B6416RTNative.failed_at_native d low failed)).elim

end ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6416ZeroMiddle
