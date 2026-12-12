import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerTerminalLocal6416
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerTransportLossHasse6416
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogTight6413
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointTransport6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical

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

/-! ### Core 8-Branch Global Contradictions at `64.16` (`TSmall`, `TransportLoss`, `TransportLog`) -/

/-- Closes BOTH `TSmallNative` (`+2,404.85 WF` at 64.16) AND `TSmallJoint` (`+1,871.15 WF` at 64.16)
using only the 8 branches (`FirstPlaneUpper × ShiftedUpper × PolarUpper`) and the Line-100 cuts `TS_A` + `G8`. -/
theorem TerminalComparisonRows.exclude_transport_small_6416 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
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
  rcases z.scope with ⟨w0, hi, hc, np, _⟩ | ⟨gate, fit, hi, lo, jp⟩
  · rcases np with p | p | p | p | p | p
    · unfold flatWronskianNative6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b6, b7, w0, p]
    · unfold flatWronskianNative6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, p]
    · unfold flatWronskianNative6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, fp, sh, po, p]
  · rcases jp with p | p | p | p | p | p
    · unfold flatWronskianJoint6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, gate, lo, p]
    · unfold flatWronskianJoint6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, gate, lo, hi, p]
    · unfold flatWronskianJoint6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hTsA, hG8, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hTsA, hG8, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hTsA, hG8, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hTsA, hG8, fp, sh, po, p]

/-- Closes BOTH `TransportLossNative` (`+12,657 WF`) AND `TransportLossJoint` (`+11,067 WF`) at `j = 4` (`H = 16`)
using the new `LOSSJ4` cut `11*(g1 - R) ≤ 3*k + 28*x + 11*zz + 3*chg` (`bonuses: three=-37, one=20, zero=20`). -/
theorem TerminalComparisonRows.exclude_transport_loss_j4_6416 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
    (hLossE : 44 * (524288 - x 14) + 16 * x 18 - 22 * x 19 ≤
      12 * x 10 + 60 * x 17 + 27 * x 15 + 4 * (-13 * x 6 + 28 * x 5 + 30 * x 4))
    (hLossJ4 : 44 * (524288 - x 14) + 16 * x 18 + 22 * x 19 ≤
      12 * x 10 + 56 * x 17 + 47 * x 15 + 4 * (-37 * x 6 + 20 * x 5 + 20 * x 4)) : False := by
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
  rcases z.scope with ⟨w0, hi, hc, np, _⟩ | ⟨gate, fit, hi, lo, jp⟩
  · rcases np with p | p | p | p | p | p
    · unfold flatWronskianNative6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b6, b7, w0, p]
    · unfold flatWronskianNative6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, p]
    · unfold flatWronskianNative6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossJ4, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossJ4, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossJ4, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossJ4, fp, sh, po, p]
  · rcases jp with p | p | p | p | p | p
    · unfold flatWronskianJoint6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, gate, lo, p]
    · unfold flatWronskianJoint6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, gate, lo, hi, p]
    · unfold flatWronskianJoint6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hLossJ4, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hLossJ4, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hLossJ4, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hLossJ4, fp, sh, po, p]

/-- Closes `TransportLossNative` (`+159.48 WF` at 64.16) for ALL `j ≥ 4` using `LossE` + `M6`. -/
theorem TerminalComparisonRows.exclude_transport_loss_native_6416 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
    (hNat : 0 ≤ x 1 ∧ x 2 ≤ 5540540 ∧ x 2 - 2 * x 6 ≤ 5518542 ∧ flatWronskianNative6412.PriceFailure x)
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
  rcases np with p | p | p | p | p | p
  · unfold flatWronskianNative6412.Predicate13 at p
    linarith only [b0, b1, b2, b3, b4, b6, b7, w0, p]
  · unfold flatWronskianNative6412.Predicate18 at p
    linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, p]
  · unfold flatWronskianNative6412.Predicate19 at p
    rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, fp, sh, po, p]
  · unfold flatWronskianNative6412.Predicate20 at p
    rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, fp, sh, po, p]
  · unfold flatWronskianNative6412.Predicate21 at p
    rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, fp, sh, po, p]
  · unfold flatWronskianNative6412.Predicate22 at p
    rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, fp, sh, po, p]

/-! ### Self-Contained 64.16 Transport Log (`NEWLOG` + `LOGNAT`: `+1,409.7 WF` Native / `+2,031.6 WF` Joint!) -/

theorem TerminalComparisonRows.exclude_transport_log_6416 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
    (rowNewLog : 15728640 - 64 * x 4 - 48 * x 5 + 48 * x 6 - 8 * x 10 - 16 * x 14 - 16 * x 15 - 40 * x 17 + 15 * x 18 - 23 * x 19 ≤ 0)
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
      linarith only [b0, b1, b2, b3, b4, b6, b7, w0, p]
    · unfold flatWronskianNative6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, p]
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
      linarith only [b0, b1, b2, b3, b4, b5, b6, gate, lo, p]
    · unfold flatWronskianJoint6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, gate, lo, hi, p]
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

/-- Closes BOTH `TransportLogNative` (`+1,409.7 WF`) AND `TransportLogJoint` (`+2,031.6 WF`) at `64.16`
(and `+497.7 WF` / `+581.1 WF` at `64.17`!) using `NEWLOG` + `LOGNAT`. -/
theorem native_terminal_transport_log_6416 (data : A.TerminalData B r)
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
  let bNew : ℤ := 6 * (D.n3 : ℤ) - 6 * (D.n1 : ℤ) - 8 * (D.n0 : ℤ)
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
    apply rows.exclude_transport_log_6416
    · dsimp only [bNew] at h1; push_cast at h1
      linarith only [h1, hG, hD, hY, hR, hK, hn0, hn1, hn3]
    · dsimp only [bNat] at h2; push_cast at h2
      linarith only [h2, hG, hD, hY, hR, hK, hn0, hn1, hn3]
  rcases hdisj with posNew | posNat
  · exact native_terminal_log_new_lift_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn gPow dPow C₄ cPow posNew
  · exact native_terminal_log_nat_lift_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn gPow dPow C₄ cPow posNat

/-! ### Exact Drop-In Replacement Theorems at `64.16` -/

/-- Exact drop-in replacement for `native_terminal_small_power_excluded` (closes BOTH Native & Joint `TSmall` at 64.16). -/
theorem native_terminal_small_power_excluded_6416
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
  exact rows.exclude_transport_small_6416
    (native_terminal_tsA_global_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive J e Jn en df gPow dPow)
    (native_terminal_tsG8_global_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive J e Jn en df gPow dPow)

/-- Closes `TransportLossNative` (`+159.5 WF` at 64.16) for ALL `j ≥ 4`. -/
theorem native_terminal_transport_loss_native_excluded_6416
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
    (hNat : 0 ≤ terminalCoordinates A B r 1 ∧ terminalCoordinates A B r 2 ≤ 5540540 ∧
      terminalCoordinates A B r 2 - 2 * terminalCoordinates A B r 6 ≤ 5518542 ∧
      flatWronskianNative6412.PriceFailure (terminalCoordinates A B r))
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    False :=
  rows.exclude_transport_loss_native_6416 hNat
    (native_terminal_lossE_global_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en df gPow dPow C₄ root cPow ratioPow)
    (native_terminal_lossM6_global_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en df gPow dPow C₄ root cPow ratioPow)

/-- Full Native terminal closure for ALL `j ≥ 3` at `64.16` (with ZERO imports of any blocked LP file!). -/
theorem native_terminal_higher_native_excluded_6416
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
    (hNat : 0 ≤ terminalCoordinates A B r 1 ∧ terminalCoordinates A B r 2 ≤ 5540540 ∧
      terminalCoordinates A B r 2 - 2 * terminalCoordinates A B r 6 ≤ 5518542 ∧
      flatWronskianNative6412.PriceFailure (terminalCoordinates A B r))
    (j : ℕ) (level : 3 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)) (df : (J * e).derivative ≠ 0) :
    False := by
  by_cases h : j = 3
  · exact native_terminal_small_power_excluded_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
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
      exact native_terminal_transport_log_6416 data degreeRows p0 bn qn p2 q2 r2
        Tn norm width cap primitive j large5 J e Jn gPow dPow C₄ cPow
  obtain ⟨root, ratioPow⟩ := hRoot
  exact native_terminal_transport_loss_native_excluded_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    degreeRows hNat j large J e Jn en df gPow dPow C₄ root cPow ratioPow

/-- Full Native + Joint terminal closure for ALL `j ≥ 3` at `64.16` (drop-in replacement for
`native_terminal_higher_excluded`, closing Wall 1 `TransportLossJoint` via `Even` + `Hasse`). -/
theorem native_terminal_higher_excluded_6416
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
  · exact native_terminal_small_power_excluded_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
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
      exact native_terminal_transport_log_6416 data degreeRows p0 bn qn p2 q2 r2
        Tn norm width cap primitive j large5 J e Jn gPow dPow C₄ cPow
  obtain ⟨root, ratioPow⟩ := hRoot
  exact native_terminal_transport_loss_j4_ge_excluded_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    degreeRows j large J e Jn en df gPow dPow C₄ root cPow ratioPow

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
