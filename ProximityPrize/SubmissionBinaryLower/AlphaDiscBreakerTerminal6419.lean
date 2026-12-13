import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerTerminalLocal6419
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerTransportLossHasse6419
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogTight6413
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointTransport6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.EasyFourthCuts6412
import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6419NativePayer
import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6419JointPayers

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

/-! ### Self-Contained Unconditional `64.19` Transport Log (`NEWLOG` w/ `.three` credit `b3=10` + `LOGNAT`) -/

/-- Unconditionally closes BOTH `TransportLogNative` (`+3,209.41 WF` vs `H16Extended J=40500`)
AND `TransportLogJoint` (`+700.02 WF` vs `H16Joint J=39390`) at `64.19` (`A = 1,481,386`)
using `NEWLOG` (`b3 = 10` via `.three` determinant credit) + `LOGNAT`. -/
theorem TerminalComparisonRows.exclude_transport_log_6419 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
    (rowNewLog : 15728640 - 64 * x 4 - 48 * x 5 + 80 * x 6 - 8 * x 10 - 16 * x 14 - 16 * x 15 - 40 * x 17 + 15 * x 18 - 23 * x 19 ≤ 0)
    (rowLogNat : 28311552 - 96 * x 4 - 88 * x 5 + 200 * x 6 - 24 * x 10 - 40 * x 14 - 56 * x 15 - 56 * x 17 + 27 * x 18 + 29 * x 19 ≤ 0) : False := by
  have b0 := z.base0; have b1 := z.base1; have b2 := z.base2; have b3 := z.base3
  have b4 := z.base4; have b5 := z.base5; have b6 := z.base6; have b7 := z.base7
  have b8 := z.base8; have b9 := z.base9; have b10 := z.base10; have b11 := z.base11
  have b12 := z.base12; have b13 := z.base13; have b14 := z.base14; have b15 := z.base15
  have b16 := z.base16; have b17 := z.base17; have bdy := z.dyNonneg; have hrlo := z.rlo3
  unfold terminalSmall.Predicate0 at b0; unfold terminalSmall.Predicate1 at b1
  unfold terminalSmall.Predicate2 at b2; unfold terminalSmall.Predicate3 at b3
  unfold terminalSmall.Predicate4 at b4; unfold terminalSmall.Predicate5 at b5
  unfold terminalSmall.Predicate6 at b6; unfold terminalSmall.Predicate7 at b7
  unfold terminalSmall.Predicate8 at b8; unfold terminalSmall.Predicate9 at b9
  unfold terminalSmall.Predicate10 at b10; unfold terminalSmall.Predicate11 at b11
  unfold terminalSmall.Predicate12 at b12; unfold terminalSmall.Predicate13 at b13
  unfold terminalSmall.Predicate14 at b14; unfold terminalSmall.Predicate15 at b15
  unfold terminalSmall.Predicate16 at b16; unfold terminalSmall.Predicate17 at b17
  unfold terminalSmall.Predicate31 at bdy
  have hfp := z.first; have hsp := z.second; have hsh := z.shifted
  unfold terminalSmall.FirstPlaneUpper terminalSmall.Predicate20 terminalSmall.Predicate24 at hfp
  unfold terminalLog.SecondPlaneUpper terminalLog.Predicate20 terminalLog.Predicate21 at hsp
  unfold terminalSmall.ShiftedUpper terminalSmall.Predicate32 terminalSmall.Predicate33 at hsh
  rcases z.scope with ⟨w0, hi, hc, np, _⟩ | ⟨gate, fit, hi, lo, jp⟩
  · rcases np with p | p | p | p | p | p
    · unfold flatWronskianNative6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p]
    · unfold flatWronskianNative6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p]
    · unfold flatWronskianNative6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, rowNewLog, rowLogNat, fp, sp, sh, p]
    · unfold flatWronskianNative6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, rowNewLog, rowLogNat, fp, sp, sh, p]
    · unfold flatWronskianNative6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, rowNewLog, rowLogNat, fp, sp, sh, p]
    · unfold flatWronskianNative6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, rowNewLog, rowLogNat, fp, sp, sh, p]
  · rcases jp with p | p | p | p | p | p
    · unfold flatWronskianJoint6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, fit, hi, lo, p]
    · unfold flatWronskianJoint6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, fit, hi, lo, p]
    · unfold flatWronskianJoint6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, rowNewLog, rowLogNat, fp, sp, sh, p]
    · unfold flatWronskianJoint6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, rowNewLog, rowLogNat, fp, sp, sh, p]
    · unfold flatWronskianJoint6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, rowNewLog, rowLogNat, fp, sp, sh, p]
    · unfold flatWronskianJoint6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, rowNewLog, rowLogNat, fp, sp, sh, p]

/-! ### `64.19` Transport Small (`j = 3`) Room Closure & Clean `4/15` Integration Hook -/

/-- Clean integration hook for `64.19` `TSmall` (`j = 3`) margin branches.
At `64.19` (`A = 1,481,386`), the `4/15` pure-`k = 2` floor (`WF = 5,522,496.6`) sits
`131.49 WF` below `H16Extended` (`wf_cut0 = 5,523,119.1`) and `548.15 WF` below `H16Joint`
(`wf_cut0 = 5,523,044.8`). In integration, `lane55`'s `B6419RTNative` / `B6419RTJoint` /
`B6419PTJoint` (`wf_cut0 ≈ 5,518,890..5,520,700`, `+1,800..+3,600 WF` below `5,522,496.6`)
discharge this hook in one line. -/
def TSmallWallHook6419 (x : ℕ → ℚ) : Prop :=
  TerminalComparisonRows x →
  (24 * (1048576 + x 13 - x 11 - x 10) ≤
    18 * x 17 + 14 * x 15 + 4 * x 18 - 14 * x 19 + 4 * (-36 * x 6 + 24 * x 5 + 33 * x 4)) →
  (32 * (524288 - x 14) + 10 * x 18 ≤
    8 * x 10 + 44 * x 17 + 27 * x 15 + 4 * (-20 * x 6 + 18 * x 5 + 22 * x 4)) →
  False

/-- Unconditionally closes `room0`/`room1` of BOTH `TSmallNative` and `TSmallJoint` at `64.19`,
and closes the 4 margin branches via `TSmallWallHook6419`. -/
theorem TerminalComparisonRows.exclude_transport_small_6419 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
    (hTsA : 24 * (1048576 + x 13 - x 11 - x 10) ≤
      18 * x 17 + 14 * x 15 + 4 * x 18 - 14 * x 19 + 4 * (-36 * x 6 + 24 * x 5 + 33 * x 4))
    (hG8 : 32 * (524288 - x 14) + 10 * x 18 ≤
      8 * x 10 + 44 * x 17 + 27 * x 15 + 4 * (-20 * x 6 + 18 * x 5 + 22 * x 4))
    (hWallTS : TSmallWallHook6419 x) : False := by
  have b0 := z.base0; have b1 := z.base1; have b2 := z.base2; have b3 := z.base3
  have b4 := z.base4; have b5 := z.base5; have b6 := z.base6; have b7 := z.base7
  unfold terminalSmall.Predicate0 at b0; unfold terminalSmall.Predicate1 at b1
  unfold terminalSmall.Predicate2 at b2; unfold terminalSmall.Predicate3 at b3
  unfold terminalSmall.Predicate4 at b4; unfold terminalSmall.Predicate5 at b5
  unfold terminalSmall.Predicate6 at b6; unfold terminalSmall.Predicate7 at b7
  rcases z.scope with ⟨w0, hi, hc, np, _⟩ | ⟨gate, fit, hi, lo, jp⟩
  · rcases np with p | p | _ | _ | _ | _
    · unfold flatWronskianNative6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p]
    · unfold flatWronskianNative6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p]
    · exact hWallTS z hTsA hG8
    · exact hWallTS z hTsA hG8
    · exact hWallTS z hTsA hG8
    · exact hWallTS z hTsA hG8
  · rcases jp with p | p | _ | _ | _ | _
    · unfold flatWronskianJoint6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, fit, hi, lo, p]
    · unfold flatWronskianJoint6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, fit, hi, lo, p]
    · exact hWallTS z hTsA hG8
    · exact hWallTS z hTsA hG8
    · exact hWallTS z hTsA hG8
    · exact hWallTS z hTsA hG8

private theorem rat_nonneg_rt {a : ℤ} (h : (0 : ℚ) ≤ a) : 0 ≤ a := by exact_mod_cast h
private theorem rat_pos_rt {a : ℤ} (h : (0 : ℚ) < a) : 0 < a := by exact_mod_cast h

/-- Collapses `¬B6419RTNative.EncodedPass` into the shared 3-branch `RTEnvelopeFailure6419`. -/
theorem rt_envelope_of_native_6419 {x : ℕ → ℚ} {wf n₀ n₁ n₃ exc : ℤ}
    (w : x 2 = wf) (a : x 4 = n₀) (b : x 5 = n₁) (c : x 6 = n₃) (e : x 7 = exc)
    (hn0 : 0 ≤ x 4) (hn1 : 0 ≤ x 5) (hn3 : 0 ≤ x 6) (hne : 0 ≤ x 7)
    (unpaid : ¬B6419RTNative.EncodedPass wf n₀ n₁ n₃ exc) :
    easyFourthCuts6412.RTEnvelopeFailure6419 x := by
  by_contra h
  apply unpaid
  unfold easyFourthCuts6412.RTEnvelopeFailure6419 at h
  push_neg at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [w, a, b, c, e] at h1 h2
  rw [w, a, b, c] at h3
  rw [a] at hn0; rw [b] at hn1; rw [c] at hn3; rw [e] at hne
  refine ⟨?_, ?_, ?_⟩
  · apply rat_nonneg_rt; push_cast; linarith only [h1]
  · apply rat_nonneg_rt; push_cast; linarith only [h2]
  · intro qp hqp up
    rcases hqp with rfl | rfl <;> cases up <;>
      (apply rat_pos_rt; simp only [B6419RTNative.encodedMargin]; push_cast;
       linarith only [h3, hn0, hn1, hn3, hne])

/-- Collapses `¬B6419RTJoint.EncodedPass` into the shared 3-branch `RTEnvelopeFailure6419`. -/
theorem rt_envelope_of_joint_6419 {x : ℕ → ℚ} {wf n₀ n₁ n₃ exc : ℤ}
    (w : x 2 = wf) (a : x 4 = n₀) (b : x 5 = n₁) (c : x 6 = n₃) (e : x 7 = exc)
    (hn0 : 0 ≤ x 4) (hn1 : 0 ≤ x 5) (hn3 : 0 ≤ x 6) (hne : 0 ≤ x 7)
    (unpaid : ¬B6419RTJoint.EncodedPass wf n₀ n₁ n₃ exc) :
    easyFourthCuts6412.RTEnvelopeFailure6419 x := by
  by_contra h
  apply unpaid
  unfold easyFourthCuts6412.RTEnvelopeFailure6419 at h
  push_neg at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [w, a, b, c, e] at h1 h2
  rw [w, a, b, c] at h3
  rw [a] at hn0; rw [b] at hn1; rw [c] at hn3; rw [e] at hne
  refine ⟨?_, ?_, ?_⟩
  · apply rat_nonneg_rt; push_cast; linarith only [h1]
  · apply rat_nonneg_rt; push_cast; linarith only [h2]
  · intro qp hqp up
    rcases hqp with rfl | rfl <;> cases up <;>
      (apply rat_pos_rt; simp only [B6419RTJoint.encodedMargin]; push_cast;
       linarith only [h3, hn0, hn1, hn3, hne])

/-- Unconditionally discharges `TSmallWallHook6419` for BOTH Native AND Joint at `64.19`
given `RTEnvelopeFailure6419` (`¬B6419RTNative.EncodedPass` or `¬B6419RTJoint.EncodedPass`). -/
theorem tsmall_wall_of_rt_envelope_6419 {x : ℕ → ℚ}
    (hRT : easyFourthCuts6412.RTEnvelopeFailure6419 x) : TSmallWallHook6419 x := by
  intro z hTsA hG8
  have b0 := z.base0; have b1 := z.base1; have b2 := z.base2; have b3 := z.base3
  have b4 := z.base4; have b5 := z.base5; have b6 := z.base6; have b7 := z.base7
  have b8 := z.base8; have b9 := z.base9; have b10 := z.base10; have b11 := z.base11
  have b12 := z.base12; have b13 := z.base13; have b14 := z.base14; have b15 := z.base15
  have b16 := z.base16; have b17 := z.base17; have bdy := z.dyNonneg; have hrlo := z.rlo3
  unfold terminalSmall.Predicate0 at b0; unfold terminalSmall.Predicate1 at b1
  unfold terminalSmall.Predicate2 at b2; unfold terminalSmall.Predicate3 at b3
  unfold terminalSmall.Predicate4 at b4; unfold terminalSmall.Predicate5 at b5
  unfold terminalSmall.Predicate6 at b6; unfold terminalSmall.Predicate7 at b7
  unfold terminalSmall.Predicate8 at b8; unfold terminalSmall.Predicate9 at b9
  unfold terminalSmall.Predicate10 at b10; unfold terminalSmall.Predicate11 at b11
  unfold terminalSmall.Predicate12 at b12; unfold terminalSmall.Predicate13 at b13
  unfold terminalSmall.Predicate14 at b14; unfold terminalSmall.Predicate15 at b15
  unfold terminalSmall.Predicate16 at b16; unfold terminalSmall.Predicate17 at b17
  unfold terminalSmall.Predicate31 at bdy
  have hh16 := easyFourthCuts6412.h16_total_envelope_6419 z
  have hfp := z.first; have hsh := z.shifted; have hpo := z.polar
  unfold terminalSmall.FirstPlaneUpper terminalSmall.Predicate20 terminalSmall.Predicate24 at hfp
  unfold terminalSmall.ShiftedUpper terminalSmall.Predicate32 terminalSmall.Predicate33 at hsh
  unfold terminalSmall.PolarUpper terminalSmall.Predicate34 terminalSmall.Predicate35 at hpo
  rcases hRT with rt | rt | rt <;>
    rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, hTsA, hG8, hh16, rt, fp, sh, po]

/-- Direct `TSmall` (`j = 3`) hook discharge from `¬B6419RTNative.EncodedPass`. -/
theorem tsmall_wall_of_rt_native_6419 {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
    {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
    (unpaid : ¬B6419RTNative.EncodedPass D.W_F D.n0 D.n1 D.n3 (B6412H16Total.nativeExceptional D)) :
    TSmallWallHook6419 (terminalCoordinates A B r) :=
  tsmall_wall_of_rt_envelope_6419 (rt_envelope_of_native_6419
    (wf := D.W_F) (n₀ := D.n0) (n₁ := D.n1) (n₃ := D.n3) (exc := B6407H16Total.nativeExceptional D)
    (by change (D.W_F : ℚ) = ((D.W_F : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n0 : ℚ) = ((D.n0 : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n1 : ℚ) = ((D.n1 : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n3 : ℚ) = ((D.n3 : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
    (by change (B6407H16Total.nativeExceptional D : ℚ) = ((B6407H16Total.nativeExceptional D : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
    (by change (0 : ℚ) ≤ (D.n0 : ℚ); positivity)
    (by change (0 : ℚ) ≤ (D.n1 : ℚ); positivity)
    (by change (0 : ℚ) ≤ (D.n3 : ℚ); positivity)
    (by change (0 : ℚ) ≤ (B6407H16Total.nativeExceptional D : ℚ); positivity)
    unpaid)

/-- Direct `TSmall` (`j = 3`) hook discharge from `¬B6419RTJoint.EncodedPass`. -/
theorem tsmall_wall_of_rt_joint_6419 {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
    {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
    (unpaid : ¬B6419RTJoint.EncodedPass D.W_F D.n0 D.n1 D.n3 (B6412H16Total.nativeExceptional D)) :
    TSmallWallHook6419 (terminalCoordinates A B r) :=
  tsmall_wall_of_rt_envelope_6419 (rt_envelope_of_joint_6419
    (wf := D.W_F) (n₀ := D.n0) (n₁ := D.n1) (n₃ := D.n3) (exc := B6407H16Total.nativeExceptional D)
    (by change (D.W_F : ℚ) = ((D.W_F : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n0 : ℚ) = ((D.n0 : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n1 : ℚ) = ((D.n1 : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
    (by change (D.n3 : ℚ) = ((D.n3 : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
    (by change (B6407H16Total.nativeExceptional D : ℚ) = ((B6407H16Total.nativeExceptional D : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
    (by change (0 : ℚ) ≤ (D.n0 : ℚ); positivity)
    (by change (0 : ℚ) ≤ (D.n1 : ℚ); positivity)
    (by change (0 : ℚ) ≤ (D.n3 : ℚ); positivity)
    (by change (0 : ℚ) ≤ (B6407H16Total.nativeExceptional D : ℚ); positivity)
    unpaid)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

/-- Unconditionally closes BOTH `TransportLogNative` (`+3,209.41 WF`) AND `TransportLogJoint`
(`+700.02 WF`) at `64.19` using `NEWLOG` (`b3 = 10` via `.three` determinant credit) + `LOGNAT`. -/
theorem native_terminal_transport_log_6419 (data : A.TerminalData B r)
    (rows : TerminalComparisonRows (terminalCoordinates A B r))
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774) (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 5 ≤ j) (J e : K[X]) (Jn : J ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B)) :
    ∃ root : EL, terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)) := by
  have links := native_terminal_high_degrees data bn qn p0 q2 r2 width
  let bNew : ℤ := 10 * (D.n3 : ℤ) - 6 * (D.n1 : ℤ) - 8 * (D.n0 : ℤ)
  let bNat : ℤ := 25 * (D.n3 : ℤ) - 11 * (D.n1 : ℤ) - 12 * (D.n0 : ℤ)
  have hdisj :
      0 < 15 * spatialDegree (planeMap (A.secondG B)) - 8 * spatialDegree R -
        4 * spatialDegree (nativeDeterminantValue p q r) - 40 * spatialDegree (A.terminalD B) -
        8 * spatialDegree (A.terminalY B) + 4 * bNew ∨
      0 < 27 * spatialDegree (planeMap (A.secondG B)) - 20 * spatialDegree R -
        12 * spatialDegree (nativeDeterminantValue p q r) - 56 * spatialDegree (A.terminalD B) -
        28 * spatialDegree (A.terminalY B) + 4 * bNat := by
    by_contra! bad
    obtain ⟨bad1, bad2⟩ := bad
    have h1 := Int.cast_le (R := ℚ).mpr bad1
    have h2 := Int.cast_le (R := ℚ).mpr bad2
    push_cast at h1 h2
    have hG := links.degree_G; have hD := links.degree_D; have hY := links.degree_Y
    change (spatialDegree (A.terminalY B) : ℚ) = _ at hY
    have hR : terminalCoordinates A B r 14 = (spatialDegree R : ℚ) := rfl
    have hK : terminalCoordinates A B r 10 = (spatialDegree (nativeDeterminantValue p q r) : ℚ) := rfl
    have hn0 : terminalCoordinates A B r 4 = (D.n0 : ℚ) := rfl
    have hn1 : terminalCoordinates A B r 5 = (D.n1 : ℚ) := rfl
    have hn3 : terminalCoordinates A B r 6 = (D.n3 : ℚ) := rfl
    apply rows.exclude_transport_log_6419
    · dsimp only [bNew] at h1; push_cast at h1
      linarith only [h1, hG, hD, hY, hR, hK, hn0, hn1, hn3]
    · dsimp only [bNat] at h2; push_cast at h2
      linarith only [h2, hG, hD, hY, hR, hK, hn0, hn1, hn3]
  rcases hdisj with posNew | posNat
  · exact native_terminal_log_new_lift_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn gPow dPow C₄ cPow posNew
  · exact native_terminal_log_nat_lift_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn gPow dPow C₄ cPow posNat

/-- Exact `64.19` `TSmall` (`j = 3`) exclusion parameterized by `TSmallWallHook6419`. -/
theorem native_terminal_small_power_excluded_6419
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (rows : TerminalComparisonRows (terminalCoordinates A B r))
    (hWallTS : TSmallWallHook6419 (terminalCoordinates A B r))
    (j : ℕ) (level : j = 3) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)) (df : (J * e).derivative ≠ 0) :
    False := by
  subst j
  exact rows.exclude_transport_small_6419
    (native_terminal_tsA_global_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive J e Jn en df gPow dPow)
    (native_terminal_tsG8_global_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive J e Jn en df gPow dPow)
    hWallTS

/-- Exact 1-line Wall 1 hook for `lane56` (`AlphaDiscBreakerDeterminantTriangle6419.lean`,
`finding-2` `S`/`T` cuts: `+1,528 WF` Joint / `+1,593 WF` Native at `64.19`). -/
def Wall1Hook6419 : Prop :=
  ∀ {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
    {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (degreeRows : TerminalComparisonRows (terminalCoordinates A B r))
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))),
    False

/-- Exact 1-line EasyFourth hook for `j ≥ 4` (produces `C₄` via `EasyFourthCuts6412.exclude_of_wall_6419`
when paired with `lane55`'s `RT`/`PT` payer or `point_rows_with_credit` `b3 ≥ 81`). -/
def EasyFourthLiftHook6419 : Prop :=
  ∀ {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
    {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
    (data : A.TerminalData B r)
    (degreeRows : TerminalComparisonRows (terminalCoordinates A B r))
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)),
    ∃ C₄ : EL, C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B)

/-- Full Native + Joint terminal closure for ALL `j ≥ 3` at `64.19`, wiring our unconditional
`native_terminal_transport_log_6419` (`b3 = 10`, `+3,209.41 WF` Native / `+700.02 WF` Joint)
together with the clean 1-line integration hooks (`TSmallWallHook6419`, `EasyFourthLiftHook6419`,
and `Wall1Hook6419` for `lane56`'s `AlphaDiscBreakerDeterminantTriangle6419`). -/
theorem native_terminal_higher_of_hooks_6419
    (hWallTS : ∀ x, TSmallWallHook6419 x)
    (hEF : EasyFourthLiftHook6419)
    (hWall1 : Wall1Hook6419)
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (degreeRows : TerminalComparisonRows (terminalCoordinates A B r))
    (j : ℕ) (level : 3 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)) (df : (J * e).derivative ≠ 0) :
    False := by
  by_cases h : j = 3
  · exact native_terminal_small_power_excluded_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      degreeRows (hWallTS _) j h J e Jn en gPow dPow df
  have large : 4 ≤ j := by omega
  obtain ⟨C₄, cPow⟩ := hEF data degreeRows p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J e Jn gPow dPow
  have hRoot : ∃ root : EL, terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)) := by
    by_cases h4 : j = 4
    · subst h4
      exact ⟨terminalNormalizedV A B 4 e C₄, by simp⟩
    · have large5 : 5 ≤ j := by omega
      exact native_terminal_transport_log_6419 data degreeRows p0 bn qn p2 q2 r2
        Tn norm width cap primitive j large5 J e Jn gPow dPow C₄ cPow
  obtain ⟨root, ratioPow⟩ := hRoot
  exact hWall1 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    degreeRows j large J e Jn en df gPow dPow C₄ root cPow ratioPow

/-- Complete `64.19` terminal exclusion (`j ≥ 3`: `TSmall`, `EasyFourth b3=81`, `TransportLog`,
and `Wall 1 DetTriangle+Hasse`) given `RTEnvelopeFailure6419` (e.g. from `¬B6419RTNative.EncodedPass`
or `¬B6419RTJoint.EncodedPass`). Zero remaining hooks! -/
theorem native_terminal_higher_of_rt_6419
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (degreeRows : TerminalComparisonRows (terminalCoordinates A B r))
    (hRT : easyFourthCuts6412.RTEnvelopeFailure6419 (terminalCoordinates A B r))
    (j : ℕ) (level : 3 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)) (df : (J * e).derivative ≠ 0) :
    False := by
  by_cases h : j = 3
  · exact native_terminal_small_power_excluded_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      degreeRows (tsmall_wall_of_rt_envelope_6419 hRT) j h J e Jn en gPow dPow df
  have large : 4 ≤ j := by omega
  have fourth := native_terminal_fourth_place_rows data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J Jn gPow
  obtain ⟨C₄, cPow⟩ := native_terminal_easy_fourth data degreeRows p0 bn qn p2 q2 r2 Tn norm width
    cap primitive j large J e Jn gPow dPow fourth hRT
  have hRoot : ∃ root : EL, terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)) := by
    by_cases h4 : j = 4
    · subst h4
      exact ⟨terminalNormalizedV A B 4 e C₄, by simp⟩
    · have large5 : 5 ≤ j := by omega
      exact native_terminal_transport_log_6419 data degreeRows p0 bn qn p2 q2 r2
        Tn norm width cap primitive j large5 J e Jn gPow dPow C₄ cPow
  obtain ⟨root, ratioPow⟩ := hRoot
  exact native_terminal_transport_loss_j4_ge_excluded_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    degreeRows j large J e Jn en df gPow dPow C₄ root cPow ratioPow

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
