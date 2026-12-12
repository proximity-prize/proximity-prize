import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleCases
import ProximityPrize.SubmissionBinaryLower.H16TotalDecision6407
import ProximityPrize.SubmissionBinaryLower.H16Total6410
import ProximityPrize.SubmissionBinaryLower.MarkedThird6412
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle

open Polynomial B6402HardFactor B6407Table4Common B6407NativeLabelAssembly B6407NativePlace
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

private theorem rat_pos {n : ℤ} (h : 0 < (n : ℚ)) : 0 < n := by exact_mod_cast h

theorem encoded_rooms_pos {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d) :
    0 ≤ (207561319 : ℤ) - 160 * ((d.D.n0 : ℤ) + d.D.n1 + exceptional d.D) + 1940 * d.D.n3 ∧
    0 ≤ (212804194 : ℤ) - d.D.W_F - 160 * ((d.D.n0 : ℤ) + d.D.n1 + exceptional d.D) + 1940 * d.D.n3 := by
  have hsum := d.D.n_sum_eq_N
  have hacard : 1481627 ≤ d.D.a0 + d.D.a1 + d.D.a2 + d.D.a3 := by
    rw [d.D.a_sum_eq_card]; exact le_trans (by decide : 1481627 ≤ B6407HybridP64.A) d.D.hAz_card
  have hshl : d.D.a0 + d.D.a1 + d.D.a2 + d.D.a3 ≤ 1482999 := by
    rw [d.D.a_sum_eq_card]; exact low.shell
  have hle := d.D.a_le_n
  have hgap := low.gapHi
  rw [gap_native] at hgap
  have hwlo : 5242874 ≤ d.D.W_F := by have := d.D.hWF_lo; change 5242875 ≤ d.D.W_F + 1 at this; omega
  have hwhi : d.D.W_F ≤ 5540540 := low.degreeHi
  have hn3 : d.D.n3 ≤ 21128 := low.n3Cap.trans (by decide)
  have hchg : exceptional d.D + 3 * d.D.n3 ≤ 63384 := native_charge d window low
  change d.D.n0 + d.D.n1 + d.D.n2 + d.D.n3 = 2097152 at hsum
  omega

theorem failure_of_encoded {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    (no : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    PriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) := by
  obtain ⟨hr1, hr2⟩ := encoded_rooms_pos d window low
  by_contra bad
  apply no
  unfold PriceFailure at bad
  push Not at bad
  obtain ⟨h₁, h₂, h₃, h₄⟩ := bad
  refine ⟨hr1, hr2, ?_⟩
  intro qp hq upper
  apply rat_pos
  rcases hq with rfl | rfl <;> cases upper <;>
    simp only [B6407H16Total.encodedMargin, ↓reduceIte, OfNat.ofNat_ne_one, Bool.false_eq_true] <;>
    push_cast <;>
    linarith only [h₁, h₂, h₃, h₄]

private theorem rat_nonneg {n : ℤ} (h : (0 : ℚ) ≤ n) : 0 ≤ n := by exact_mod_cast h

theorem extFailure_of_encoded {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (no : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    ExtPriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) := by
  by_contra bad
  apply no
  left
  unfold ExtPriceFailure at bad
  push Not at bad
  obtain ⟨hr1, hr2, h₁, h₂, h₃, h₄⟩ := bad
  refine ⟨rat_nonneg (by push_cast; linarith only [hr1]),
    rat_nonneg (by push_cast; linarith only [hr2]), ?_⟩
  intro qp hq upper
  apply rat_pos
  rcases hq with rfl | rfl <;> cases upper <;>
    simp only [B6412H16Total.encodedMargin, ↓reduceIte, OfNat.ofNat_ne_one, Bool.false_eq_true] <;>
    push_cast <;>
    linarith only [h₁, h₂, h₃, h₄]

private lemma sub_mul_le_zero {x c a b : ℚ} (hc : 0 ≤ c) (hab : a ≤ b) (h : x - c * a ≤ 0) :
    x - c * b ≤ 0 :=
  (sub_le_sub_left (mul_le_mul_of_nonneg_left hab hc) x).trans h

private lemma br1_step {a c u v b d : ℚ} (hc : 0 ≤ c) (huv : u ≤ v)
    (h : a - c * u - b - d ≤ 0) : a - c * v - b - d ≤ 0 :=
  (sub_le_sub_right (sub_le_sub_right (sub_le_sub_left (mul_le_mul_of_nonneg_left huv hc) a) b) d).trans h

private theorem shearBound_int (q : ℕ) (hq : q = 1 ∨ q = 2)
    (wf n0 n1 n3 E f_cnt tau : ℕ)
    (hfail : ¬B6412ThirdMarked.Long.AffinePass q ((wf : ℤ) - 5242874) n0 n1 n3 E f_cnt tau) :
    ((980366150 : ℤ) - 3595 * (tau : ℤ) - 2688 * ((n0 : ℤ) + n1 + E) - 2288 * (n3 : ℤ) ≤ 0) ∨
    ((980366151 : ℤ) - 3594 * (tau : ℤ) - 2688 * ((n0 : ℤ) + n1 + E) - 2288 * (n3 : ℤ) - ((wf : ℤ) - 5242874) ≤ 0) ∨
    ((-248365338485275 : ℤ) + 1000000000 * ((wf : ℤ) - 5242874) + 1813694675 * (n0 : ℤ) + 901363204 * (n1 : ℤ) - 915886858 * (n3 : ℤ) - 10574647 * (E : ℤ) - 192890926 * (tau : ℤ) ≤ 0) := by
  rw [B6412ThirdMarked.Long.affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · left; unfold B6412ThirdMarked.Long.affineWeight at hS; omega
  · right; left; unfold B6412ThirdMarked.Long.affineWeight at hC; omega
  · right; right
    have hi := B6412ThirdMarked.Long.conservative_of_encodedCorner q hq 0
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) h0
    simp only [zero_mul, add_zero] at hi
    exact hi
  · right; right
    have hi := B6412ThirdMarked.Long.conservative_of_encodedCorner q hq 1
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) h1
    simp only [zero_mul, add_zero] at hi
    exact hi
  · right; right
    have hi := B6412ThirdMarked.Long.conservative_of_encodedCorner q hq 2
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) h2
    simp only [zero_mul, add_zero] at hi
    exact hi

private theorem shearBound_br1 (wf n0 n1 n3 E tau : ℕ)
    (htau : (tau : ℚ) ≤ (((wf : ℚ) - 5242874) + 2 * ((n0 : ℚ) + n1 + n3 + 20971)) / 3)
    (hZ : (980366150 : ℤ) - 3595 * (tau : ℤ) - 2688 * ((n0 : ℤ) + n1 + E) - 2288 * (n3 : ℤ) ≤ 0) :
    (980366150 : ℚ) - 3595 * ((((wf : ℚ) - 5242874) + 2 * ((n0 : ℚ) + n1 + n3 + 20971)) / 3) - 2688 * ((n0 : ℚ) + n1 + E) - 2288 * (n3 : ℚ) ≤ 0 := by
  have hq' := (Int.cast_le (R := ℚ)).mpr hZ
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero] at hq'
  exact br1_step (by decide : (0 : ℚ) ≤ 3595) htau hq'

private theorem shearBound_br2 (wf n0 n1 n3 E tau : ℕ)
    (htau : (tau : ℚ) ≤ (((wf : ℚ) - 5242874) + 2 * ((n0 : ℚ) + n1 + n3 + 20971)) / 3)
    (hZ : (980366151 : ℤ) - 3594 * (tau : ℤ) - 2688 * ((n0 : ℤ) + n1 + E) - 2288 * (n3 : ℤ) - ((wf : ℤ) - 5242874) ≤ 0) :
    (980366151 : ℚ) - 3594 * ((((wf : ℚ) - 5242874) + 2 * ((n0 : ℚ) + n1 + n3 + 20971)) / 3) - 2688 * ((n0 : ℚ) + n1 + E) - 2288 * (n3 : ℚ) - ((wf : ℚ) - 5242874) ≤ 0 := by
  have hq' := (Int.cast_le (R := ℚ)).mpr hZ
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero] at hq'
  exact (sub_le_sub_right (sub_le_sub_right (sub_le_sub_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left htau (by decide : (0 : ℚ) ≤ 3594)) _) _) _) _).trans hq'

private theorem shearBound_br3 (wf n0 n1 n3 E tau : ℕ)
    (htau : (tau : ℚ) ≤ (((wf : ℚ) - 5242874) + 2 * ((n0 : ℚ) + n1 + n3 + 20971)) / 3)
    (hZ : (-248365338485275 : ℤ) + 1000000000 * ((wf : ℤ) - 5242874) + 1813694675 * (n0 : ℤ) + 901363204 * (n1 : ℤ) - 915886858 * (n3 : ℤ) - 10574647 * (E : ℤ) - 192890926 * (tau : ℤ) ≤ 0) :
    (-248365338485275 : ℚ) + 1000000000 * ((wf : ℚ) - 5242874) + 1813694675 * (n0 : ℚ) + 901363204 * (n1 : ℚ) - 915886858 * (n3 : ℚ) - 10574647 * (E : ℚ) - 192890926 * ((((wf : ℚ) - 5242874) + 2 * ((n0 : ℚ) + n1 + n3 + 20971)) / 3) ≤ 0 := by
  have hq' : (-248365338485275 : ℚ) + 1000000000 * ((wf : ℚ) - 5242874) + 1813694675 * (n0 : ℚ) + 901363204 * (n1 : ℚ) - 915886858 * (n3 : ℚ) - 10574647 * (E : ℚ) - 192890926 * (tau : ℚ) ≤ 0 := by
    exact_mod_cast hZ
  exact sub_mul_le_zero (by norm_num) htau hq'

private theorem shearBound_aux (q : ℕ) (hq : q = 1 ∨ q = 2)
    (wf n0 n1 n3 E f_cnt tau : ℕ)
    (h3tax : 3 * (tau : ℤ) ≤ (wf : ℤ) - 5242874 + 2 * ((n0 : ℤ) + n1 + n3 + 20971))
    (hfail : ¬B6412ThirdMarked.Long.AffinePass q ((wf : ℤ) - 5242874) n0 n1 n3 E f_cnt tau) :
    ShearBound wf n0 n1 n3 E := by
  have h3q : (tau : ℚ) * 3 ≤ ((wf : ℚ) - 5242874) + 2 * ((n0 : ℚ) + n1 + n3 + 20971) := by
    rw [mul_comm]
    exact_mod_cast h3tax
  have htau : (tau : ℚ) ≤ (((wf : ℚ) - 5242874) + 2 * ((n0 : ℚ) + n1 + n3 + 20971)) / 3 :=
    (le_div_iff₀ (by norm_num : (0 : ℚ) < 3)).2 h3q
  rcases shearBound_int q hq wf n0 n1 n3 E f_cnt tau hfail with h1 | h2 | h3
  · exact Or.inl (shearBound_br1 wf n0 n1 n3 E tau htau h1)
  · exact Or.inr (Or.inl (shearBound_br2 wf n0 n1 n3 E tau htau h2))
  · exact Or.inr (Or.inr (shearBound_br3 wf n0 n1 n3 E tau htau h3))

theorem shearBound_of_affine {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2) {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (middle : d.D.gj 1 = 0) {tau : ℕ} (htau : tax d.D = tau)
    (affine : ¬B6412ThirdMarked.Long.AffinePassFor f tau true) :
    ShearBound d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  obtain ⟨hn0, hn1, _, hn3⟩ := B6407GateOrdinary.same_counts d cap
  have hexc := B6407H16Total.exceptional_eq_native d
  have hwf := d.weight
  have hfail : ¬B6412ThirdMarked.Long.AffinePass q ((d.D.W_F : ℤ) - 5242874) d.D.n0 d.D.n1 d.D.n3
      (exceptional d.D) (B6407BetaMarked.finiteOnes f true).card (tax d.D) := by
    unfold B6412ThirdMarked.Long.AffinePassFor at affine
    rw [← hwf, ← hn0, ← hn1, ← hn3, hexc, ← htau] at affine
    exact affine
  have h3tax : 3 * (tax d.D : ℤ) ≤ (d.D.W_F : ℤ) - 5242874 + 2 * ((d.D.n0 : ℤ) + d.D.n1 + d.D.n3 + 20971) := by
    have ht := (native_three_tax d low geom middle).2
    have hgap := low.gapHi
    have ha1 := d.D.a_le_n.2.1
    have hgj := d.D.natDegree_gj_le 2
    have hlo := d.D.hWF_lo
    change (d.D.gj 2).natDegree ≤ d.D.W_F + 1 - 5242875 at hgj
    change 5242875 ≤ d.D.W_F + 1 at hlo
    unfold tax; omega
  exact shearBound_aux q hq d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)
    (B6407BetaMarked.finiteOnes f true).card (tax d.D) h3tax hfail

/-- When the scored D2 ticket fails, the native witness lands in one of
the five listed branch patterns. -/
theorem native_remaining {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0) (m21 : s.M21 = 0)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (unpaid6410 : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (shear : ShearBound d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    ∃ w : Witness d.D s, Remaining w := by
  obtain ⟨w⟩ := realize s p0 m21 (nativeWindow low)
  exact ⟨w, remaining_of_failure d window low w (failure_of_encoded d window low unpaid)
    (extFailure_of_encoded d unpaid6410) shear⟩

theorem remaining_of_middle_zero {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2) {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f)
    (s : KerD45Syzygy d.D) (middle : d.D.gj 1 = 0)
    {tau : ℕ} (htau : tax d.D = tau)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (unpaid6410 : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (affine : ¬B6412ThirdMarked.Long.AffinePassFor f tau true) :
    ∃ w : Witness d.D s, Remaining w := by
  let delta := s.p.comp ((Polynomial.X : K[X]) ^ 2)
  have hd : delta ≠ 0 := fun h => s.hp ((comp_X_sq_eq_zero_iff _).mp h)
  have wr := (native_Wronskians s).1
  change (d.D.gj 2 * d.D.gj 1).derivative = delta * s.M21.comp (Polynomial.X ^ 2) at wr
  rw [middle, mul_zero, derivative_zero] at wr
  have m21 := (comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp wr.symm).resolve_left hd)
  exact native_remaining d window low s (native_P0_zero_of_middle_zero s middle) m21 unpaid unpaid6410
    (shearBound_of_affine hq d low geom middle htau affine)

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
