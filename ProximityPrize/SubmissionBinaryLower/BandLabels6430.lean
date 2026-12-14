import ProximityPrize.SubmissionBinaryLower.Band0X42Labels6430
import ProximityPrize.SubmissionBinaryLower.Band1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.Band2X42Labels6430

namespace ProximityPrize.SubmissionBinaryLower.B6440Band

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407NativeLabelAssembly
open P64LineOrder BCHKSSubstitutionVanish
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable abbrev orderCount := BBand0X42.orderCount

theorem labels {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (lo : 5242874 ≤ f.WF) (hi : f.WF < 5872020)
    (height : mixed q f.F < 41 * q) (charge : B6407LabelAlphabet.charge f < 161895)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (profile : 321000 + 0 * orderCount f.k 3 ≤
      f.WF - 5242874 + 4 * orderCount f.k 0 + 2 * orderCount f.k 1)
    (gap : ∀ z ∈ S, 55001 ≤ G_val f.WF f.k (Az z)) :
    S.card ≤ 200000000000000000 * q := by
  by_cases h0 : f.WF < 5547875
  · exact BBand0X42.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) profile gap
  by_cases h1 : f.WF < 5587875
  · exact BBand1X42.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) profile gap
  exact BBand2X42.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) profile gap

end ProximityPrize.SubmissionBinaryLower.B6440Band
