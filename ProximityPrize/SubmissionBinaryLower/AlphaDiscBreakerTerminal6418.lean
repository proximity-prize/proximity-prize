import ProximityPrize.SubmissionBinaryLower.TerminalTsCGlobal6419
import ProximityPrize.SubmissionBinaryLower.TerminalLossM7Global6419
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerTerminalLocal6418
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerTransportLossHasse6418
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogTight6413
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointTransport6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.EasyFourthCuts6412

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

/-! ### Core 8-Branch Global Contradictions at `64.18` (`TSmall`, `TransportLog`) -/

/-- Closes BOTH `TSmallNative` AND `TSmallJoint` at `64.18`
using only the 8 branches (`FirstPlaneUpper × ShiftedUpper × PolarUpper`) and the three small-power transport bounds. -/
theorem TerminalComparisonRows.exclude_transport_small_6418 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
    (hTsC : 32 * (1048576 + x 13 - x 11 - x 10) - 4 * (524288 - x 14) - 2 * (x 18 - x 19) + 32 * x 10 ≤
      32 * (x 15 - 2 * x 19) + 78 * (x 17 + x 19) + 3 * (x 15 + 2 * x 18 - 4 * x 19) +
      4 * (-30 * x 6 + 39 * x 5 + 39 * x 4))
    (hTsA : 24 * (1048576 + x 13 - x 11 - x 10) ≤
      18 * x 17 + 14 * x 15 + 4 * x 18 - 14 * x 19 + 4 * (-36 * x 6 + 24 * x 5 + 33 * x 4))
    (hG8 : 32 * (524288 - x 14) + 10 * x 18 ≤
      8 * x 10 + 44 * x 17 + 27 * x 15 + 4 * (-20 * x 6 + 18 * x 5 + 22 * x 4)) : False := by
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
  have hfp := z.first; have hsh := z.shifted; have hpo := z.polar
  unfold terminalSmall.FirstPlaneUpper terminalSmall.Predicate20 terminalSmall.Predicate24 at hfp
  unfold terminalSmall.ShiftedUpper terminalSmall.Predicate32 terminalSmall.Predicate33 at hsh
  unfold terminalSmall.PolarUpper terminalSmall.Predicate34 terminalSmall.Predicate35 at hpo
  rcases z.scope with ⟨w0, hi, hc, np, fpFlat⟩ | ⟨gate, fit, hi, lo, jp⟩
  · rcases np with p | p | p | p | p | p
    · unfold flatWronskianNative6412.Predicate13 at p
      rcases fpFlat with q | q | q | q | q | q
      · unfold flatWronskianNative6412.P200 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P201 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P202 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, hTsC, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P203 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, hTsC, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P204 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, hTsC, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P205 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, hTsC, fp, sh, po, p, q]
    · unfold flatWronskianNative6412.Predicate18 at p
      rcases fpFlat with q | q | q | q | q | q
      · unfold flatWronskianNative6412.P200 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P201 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P202 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, hTsC, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P203 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, hTsC, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P204 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, hTsC, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P205 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, hTsC, fp, sh, po, p, q]
    · unfold flatWronskianNative6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, hTsC, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, hTsC, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, hTsC, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, hTsC, fp, sh, po, p]
  · rcases jp with p | p | p | p | p | p
    · unfold flatWronskianJoint6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, fit, hi, lo, p]
    · unfold flatWronskianJoint6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, fit, hi, lo, p]
    · unfold flatWronskianJoint6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hTsA, hG8, hTsC, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hTsA, hG8, hTsC, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hTsA, hG8, hTsC, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hTsA, hG8, hTsC, fp, sh, po, p]

/-! ### Self-Contained 64.18 Transport Log (`NEWLOG` w/ `.three` credit `b3=10` + `LOGNAT`) -/

theorem TerminalComparisonRows.exclude_transport_log_6418 {x : ℕ → ℚ}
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
  rcases z.scope with ⟨w0, hi, hc, np, fpFlat⟩ | ⟨gate, fit, hi, lo, jp⟩
  · rcases np with p | p | p | p | p | p
    · unfold flatWronskianNative6412.Predicate13 at p
      rcases fpFlat with q | q | q | q | q | q
      · unfold flatWronskianNative6412.P200 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P201 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P202 at q
        rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, rowNewLog, rowLogNat, fp, sp, sh, p, q]
      · unfold flatWronskianNative6412.P203 at q
        rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, rowNewLog, rowLogNat, fp, sp, sh, p, q]
      · unfold flatWronskianNative6412.P204 at q
        rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, rowNewLog, rowLogNat, fp, sp, sh, p, q]
      · unfold flatWronskianNative6412.P205 at q
        rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, rowNewLog, rowLogNat, fp, sp, sh, p, q]
    · unfold flatWronskianNative6412.Predicate18 at p
      rcases fpFlat with q | q | q | q | q | q
      · unfold flatWronskianNative6412.P200 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P201 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P202 at q
        rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, rowNewLog, rowLogNat, fp, sp, sh, p, q]
      · unfold flatWronskianNative6412.P203 at q
        rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, rowNewLog, rowLogNat, fp, sp, sh, p, q]
      · unfold flatWronskianNative6412.P204 at q
        rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, rowNewLog, rowLogNat, fp, sp, sh, p, q]
      · unfold flatWronskianNative6412.P205 at q
        rcases hfp with fp | fp <;> rcases hsp with sp | sp <;> rcases hsh with sh | sh <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, rowNewLog, rowLogNat, fp, sp, sh, p, q]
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

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

/-- Closes BOTH `TransportLogNative` (`+4,404.76 WF`) AND `TransportLogJoint` (`+3,158.51 WF`) at `64.18`
using `NEWLOG` (`b3=10` via `.three` determinant credit) + `LOGNAT`. -/
theorem native_terminal_transport_log_6418 (data : A.TerminalData B r)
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
    apply rows.exclude_transport_log_6418
    · dsimp only [bNew] at h1; push_cast at h1
      linarith only [h1, hG, hD, hY, hR, hK, hn0, hn1, hn3]
    · dsimp only [bNat] at h2; push_cast at h2
      linarith only [h2, hG, hD, hY, hR, hK, hn0, hn1, hn3]
  rcases hdisj with posNew | posNat
  · exact native_terminal_log_new_lift_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn gPow dPow C₄ cPow posNew
  · exact native_terminal_log_nat_lift_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn gPow dPow C₄ cPow posNat

/-- Exact drop-in replacement for `native_terminal_small_power_excluded` (closes BOTH Native & Joint `TSmall` at 64.18). -/
theorem native_terminal_small_power_excluded_6418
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
    (j : ℕ) (level : j = 3) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)) (df : (J * e).derivative ≠ 0) :
    False := by
  subst j
  exact rows.exclude_transport_small_6418
    (native_terminal_tsC_global_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive J e Jn en df gPow dPow)
    (native_terminal_tsA_global_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive J e Jn en df gPow dPow)
    (native_terminal_tsG8_global_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive J e Jn en df gPow dPow)

/-! ### `64.18` Native Transport Loss Closure with Lane 40 `B6418RTNative` -/

/-- Exact `64.18` `B6418RTNative` encoded margin matching Lane 40 `BandCaseBreaker6418NativePayer`. -/
def RTNativeEncodedMargin6418 (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper then
      (-1933360590953788841925522:ℤ)+350349102482787278*WF+716259312323645686*n₀+421957678442943486*n₁-542684550791748296*n₃+911811642560*nₑ
    else
      (-1933259298222571856325762:ℤ)+350330105958863348*WF+716217760837042556*n₀+421934156909851856*n₁-542660866752937136*n₃+582159056360*nₑ
  else
    if upper then
      (-3866721179872534292918390:ℤ)+700698204596797954*WF+1432518623893371570*n₀+843915356441741270*n₁-1085369101012264888*n₃+1823623285120*nₑ
    else
      (-3866518594410100321718870:ℤ)+700660211548950094*WF+1432435520920165310*n₀+843868313375558010*n₁-1085321732934642568*n₃+1164318112720*nₑ

def RTNativeEncodedPass6418 (WF n₀ n₁ n₃ nₑ : ℤ) : Prop :=
  0 ≤ (-16406516881:ℤ)+3000*WF-560*(n₀+n₁+nₑ)+5040*n₃ ∧
  0 ≤ (-16401274006:ℤ)+2999*WF-560*(n₀+n₁+nₑ)+5040*n₃ ∧
  (∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < RTNativeEncodedMargin6418 qp upper WF n₀ n₁ n₃ nₑ)

def RTNat6418_R1 (x : ℕ → ℚ) : Prop := (-16406516881:ℚ)+3000*x 2-560*(x 4+x 5+x 7)+5040*x 6 < 0
def RTNat6418_R2 (x : ℕ → ℚ) : Prop := (-16401274006:ℚ)+2999*x 2-560*(x 4+x 5+x 7)+5040*x 6 < 0
def RTNat6418_Q1T (x : ℕ → ℚ) : Prop := (-1933360590953788841925522:ℚ)+350349102482787278*x 2+716259312323645686*x 4+421957678442943486*x 5-542684550791748296*x 6+911811642560*x 7 ≤ 0
def RTNat6418_Q1F (x : ℕ → ℚ) : Prop := (-1933259298222571856325762:ℚ)+350330105958863348*x 2+716217760837042556*x 4+421934156909851856*x 5-542660866752937136*x 6+582159056360*x 7 ≤ 0
def RTNat6418_Q2T (x : ℕ → ℚ) : Prop := (-3866721179872534292918390:ℚ)+700698204596797954*x 2+1432518623893371570*x 4+843915356441741270*x 5-1085369101012264888*x 6+1823623285120*x 7 ≤ 0
def RTNat6418_Q2F (x : ℕ → ℚ) : Prop := (-3866518594410100321718870:ℚ)+700660211548950094*x 2+1432435520920165310*x 4+843868313375558010*x 5-1085321732934642568*x 6+1164318112720*x 7 ≤ 0

def RTNativePriceFailure6418 (x : ℕ → ℚ) : Prop :=
  RTNat6418_R1 x ∨ RTNat6418_R2 x ∨ RTNat6418_Q1T x ∨ RTNat6418_Q1F x ∨ RTNat6418_Q2T x ∨ RTNat6418_Q2F x

theorem rt_native_price_failure_6418 {x : ℕ → ℚ} {w n₀ n₁ n₃ e : ℤ}
    (wf : x 2 = w) (a : x 4 = n₀) (b : x 5 = n₁) (c : x 6 = n₃) (ex : x 7 = e)
    (no : ¬RTNativeEncodedPass6418 w n₀ n₁ n₃ e) : RTNativePriceFailure6418 x := by
  by_contra h
  unfold RTNativePriceFailure6418 at h
  push_neg at h
  obtain ⟨r1, r2, q1t, q1f, q2t, q2f⟩ := h
  unfold RTNat6418_R1 at r1; unfold RTNat6418_R2 at r2
  unfold RTNat6418_Q1T at q1t; unfold RTNat6418_Q1F at q1f
  unfold RTNat6418_Q2T at q2t; unfold RTNat6418_Q2F at q2f
  rw [wf, a, b, c, ex] at r1 r2 q1t q1f q2t q2f
  apply no
  refine ⟨?_, ?_, ?_⟩
  · exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
  · exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r2])
  · intro qp hqp upper
    apply (Int.cast_pos (R := ℚ)).mp
    rcases hqp with rfl | rfl <;> cases upper <;>
      norm_num [RTNativeEncodedMargin6418] <;> push_cast <;>
      linarith only [q1t, q1f, q2t, q2f]

/-- Closes `TransportLossNative` at `64.18` for ALL `j ≥ 4` using `LossE` + `M6` + M7 + `H16Extended` + Lane 40 `B6418RTNative`. -/
theorem TerminalComparisonRows.exclude_transport_loss_native_with_rt_6418 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
    (hNat : 0 ≤ x 1 ∧ x 2 ≤ 5544499 ∧ x 2 ≤ 5518542 + 2 * x 6 ∧ flatWronskianNative6412.PriceFailure x)
    (hRT : RTNativePriceFailure6418 x)
    (hLossM7 : 116 * (1048576 + x 13 - x 11 - x 10) - 80 * (524288 - x 14) - 40 * (x 18 - x 19) + 84 * x 10 + 116 * (x 15 - 2 * x 19) ≤
      116 * (x 17 + x 19) + 4 * (x 15 + 2 * x 18 - 4 * x 19) +
      4 * (-58 * x 6 + 58 * x 5 + 58 * x 4))
    (hLossE : 44 * (524288 - x 14) + 16 * x 18 - 22 * x 19 ≤
      12 * x 10 + 60 * x 17 + 27 * x 15 + 4 * (-13 * x 6 + 28 * x 5 + 30 * x 4))
    (hLossM6 : 36 * (524288 - x 14) + 14 * x 18 + 2 * x 19 ≤
      8 * x 10 + 52 * x 17 + 34 * x 15 + 4 * (-24 * x 6 + 15 * x 5 + 23 * x 4)) : False := by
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
  have hfp := z.first; have hsh := z.shifted; have hpo := z.polar
  unfold terminalSmall.FirstPlaneUpper terminalSmall.Predicate20 terminalSmall.Predicate24 at hfp
  unfold terminalSmall.ShiftedUpper terminalSmall.Predicate32 terminalSmall.Predicate33 at hsh
  unfold terminalSmall.PolarUpper terminalSmall.Predicate34 terminalSmall.Predicate35 at hpo
  obtain ⟨w0, hi, hc, np⟩ := hNat
  have hExt : (-982569771645058403211498 : ℚ) + 177898567021214546 * x 2 + 482752056481741874 * x 4 +
      241368735608200274 * x 5 - 192267887665847912 * x 6 + 1533442233680 * x 7 ≤ 10000000000000000 ∨
      (-982579823699215850898762 : ℚ) + 177898585300154348 * x 2 + 482751154800452556 * x 4 +
      241367809125138856 * x 5 - 192309215935519136 * x 6 + 582159056360 * x 7 ≤ 10000000000000000 := by
    rcases np with p | p | p | p | p | p
    · unfold flatWronskianNative6412.Predicate13 at p
      exfalso
      rcases z.scope with ⟨_, _, _, _, fpFlat⟩ | ⟨gate, _, _, lo, _⟩
      · rcases fpFlat with q | q | q | q | q | q
        · unfold flatWronskianNative6412.P200 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
        · unfold flatWronskianNative6412.P201 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
        · unfold flatWronskianNative6412.P202 at q
          rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
            linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, p, q]
        · unfold flatWronskianNative6412.P203 at q
          rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
            linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, p, q]
        · unfold flatWronskianNative6412.P204 at q
          rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
            linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, p, q]
        · unfold flatWronskianNative6412.P205 at q
          rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
            linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, p, q]
      · linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, lo, p]
    · unfold flatWronskianNative6412.Predicate18 at p
      exfalso
      rcases z.scope with ⟨_, _, _, _, fpFlat⟩ | ⟨gate, _, _, lo, _⟩
      · rcases fpFlat with q | q | q | q | q | q
        · unfold flatWronskianNative6412.P200 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
        · unfold flatWronskianNative6412.P201 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
        · unfold flatWronskianNative6412.P202 at q
          rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
            linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, p, q]
        · unfold flatWronskianNative6412.P203 at q
          rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
            linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, p, q]
        · unfold flatWronskianNative6412.P204 at q
          rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
            linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, p, q]
        · unfold flatWronskianNative6412.P205 at q
          rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
            linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, p, q]
      · linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, lo, hi, p]
    · unfold flatWronskianNative6412.Predicate19 at p; exact Or.inr (by linarith only [p])
    · unfold flatWronskianNative6412.Predicate20 at p; exact Or.inl (by linarith only [p])
    · unfold flatWronskianNative6412.Predicate21 at p
      exact Or.inr (by linarith only [p, b0, b1, b2, b3, b4, b5, b6, b7, w0, hi])
    · unfold flatWronskianNative6412.Predicate22 at p
      exact Or.inl (by linarith only [p, b0, b1, b2, b3, b4, b5, b6, b7, w0, hi])
  rcases hRT with rt | rt | rt | rt | rt | rt
  · unfold RTNat6418_R1 at rt
    rcases hExt with pe | pe <;> rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, pe, rt]
  · unfold RTNat6418_R2 at rt
    rcases hExt with pe | pe <;> rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, pe, rt]
  · unfold RTNat6418_Q1T at rt
    rcases hExt with pe | pe <;> rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, pe, rt]
  · unfold RTNat6418_Q1F at rt
    rcases hExt with pe | pe <;> rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, pe, rt]
  · unfold RTNat6418_Q2T at rt
    rcases hExt with pe | pe <;> rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, pe, rt]
  · unfold RTNat6418_Q2F at rt
    rcases hExt with pe | pe <;> rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, hLossM7, fp, sh, po, pe, rt]

/-- Closes `TransportLossNative` at `64.18` for ALL `j ≥ 4` with Lane 40 `B6418RTNative`. -/
theorem native_terminal_transport_loss_native_with_rt_excluded_6418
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
    (hNat : 0 ≤ terminalCoordinates A B r 1 ∧ terminalCoordinates A B r 2 ≤ 5544499 ∧
      terminalCoordinates A B r 2 ≤ 5518542 + 2 * terminalCoordinates A B r 6 ∧
      flatWronskianNative6412.PriceFailure (terminalCoordinates A B r))
    (unpaidRT : ¬RTNativeEncodedPass6418 D.W_F D.n0 D.n1 D.n3 (B6407H16Total.nativeExceptional D))
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    False :=
  rows.exclude_transport_loss_native_with_rt_6418 hNat
    (rt_native_price_failure_6418
      (by change (D.W_F : ℚ) = ((D.W_F : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n0 : ℚ) = ((D.n0 : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n1 : ℚ) = ((D.n1 : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
      (by change (D.n3 : ℚ) = ((D.n3 : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
      (by change (B6407H16Total.nativeExceptional D : ℚ) = ((B6407H16Total.nativeExceptional D : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
      unpaidRT)
    (native_terminal_lossM7_global_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en df gPow dPow C₄ root cPow ratioPow)
    (native_terminal_lossE_global_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en df gPow dPow C₄ root cPow ratioPow)
    (native_terminal_lossM6_global_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en df gPow dPow C₄ root cPow ratioPow)

/-- Full Native terminal closure for ALL `j ≥ 3` at `64.18` (`TSmallNative` + `EasyFourth` + `TransportLogNative` + `TransportLossNative` w/ `B6418RTNative`). -/
theorem native_terminal_higher_native_with_rt_excluded_6418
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
    (hNat : 0 ≤ terminalCoordinates A B r 1 ∧ terminalCoordinates A B r 2 ≤ 5544499 ∧
      terminalCoordinates A B r 2 ≤ 5518542 + 2 * terminalCoordinates A B r 6 ∧
      flatWronskianNative6412.PriceFailure (terminalCoordinates A B r))
    (unpaidRT : ¬RTNativeEncodedPass6418 D.W_F D.n0 D.n1 D.n3 (B6407H16Total.nativeExceptional D))
    (j : ℕ) (level : 3 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)) (df : (J * e).derivative ≠ 0) :
    False := by
  by_cases h : j = 3
  · exact native_terminal_small_power_excluded_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      degreeRows j h J e Jn en gPow dPow df
  have large : 4 ≤ j := by omega
  have fourth := native_terminal_fourth_place_rows data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J Jn gPow
  obtain ⟨C₄, cPow⟩ := native_terminal_easy_fourth data degreeRows p0 bn qn p2 q2 r2 Tn norm width
    cap primitive j large J e Jn gPow dPow fourth
  have hRoot : ∃ root : EL, terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)) := by
    by_cases h4 : j = 4
    · subst h4
      exact ⟨terminalNormalizedV A B 4 e C₄, by simp⟩
    · have large5 : 5 ≤ j := by omega
      exact native_terminal_transport_log_6418 data degreeRows p0 bn qn p2 q2 r2
        Tn norm width cap primitive j large5 J e Jn gPow dPow C₄ cPow
  obtain ⟨root, ratioPow⟩ := hRoot
  exact native_terminal_transport_loss_native_with_rt_excluded_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    degreeRows hNat unpaidRT j large J e Jn en df gPow dPow C₄ root cPow ratioPow

/-- Exact 1-line Wall 1 hook for `lane46` (`AlphaDiscBreakerTransportLossHasse6418.lean`).
Matches `native_terminal_transport_loss_j4_ge_excluded_6418` for all `j ≥ 4`. -/
def JointTransportLossWall1Hook6418 : Prop :=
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

/-- Full Native + Joint terminal closure for ALL `j ≥ 3` at `64.18` parameterized by `lane46`'s
single `j ≥ 4` Wall 1 theorem (`JointTransportLossWall1Hook6418`). -/
theorem native_terminal_higher_of_wall1_6418
    (hWall1 : JointTransportLossWall1Hook6418)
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
  · exact native_terminal_small_power_excluded_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      degreeRows j h J e Jn en gPow dPow df
  have large : 4 ≤ j := by omega
  have fourth := native_terminal_fourth_place_rows data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J Jn gPow
  obtain ⟨C₄, cPow⟩ := native_terminal_easy_fourth data degreeRows p0 bn qn p2 q2 r2 Tn norm width
    cap primitive j large J e Jn gPow dPow fourth
  have hRoot : ∃ root : EL, terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)) := by
    by_cases h4 : j = 4
    · subst h4
      exact ⟨terminalNormalizedV A B 4 e C₄, by simp⟩
    · have large5 : 5 ≤ j := by omega
      exact native_terminal_transport_log_6418 data degreeRows p0 bn qn p2 q2 r2
        Tn norm width cap primitive j large5 J e Jn gPow dPow C₄ cPow
  obtain ⟨root, ratioPow⟩ := hRoot
  exact hWall1 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    degreeRows j large J e Jn en df gPow dPow C₄ root cPow ratioPow

/-- Unconditional full Native + Joint terminal closure for ALL `j ≥ 3` at `64.18`. -/
theorem native_terminal_higher_excluded_6418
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
    False :=
  native_terminal_higher_of_wall1_6418
    (fun data p0 bn qn p2 q2 r2 Tn norm width cap primitive degreeRows j level J e Jn en df gPow dPow C₄ root cPow ratioPow =>
      native_terminal_transport_loss_j4_ge_excluded_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
        degreeRows j level J e Jn en df gPow dPow C₄ root cPow ratioPow)
    data p0 bn qn p2 q2 r2 Tn norm width cap primitive degreeRows j level J e Jn en gPow dPow df

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
