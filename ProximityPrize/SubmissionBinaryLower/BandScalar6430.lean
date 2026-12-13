import ProximityPrize.SubmissionBinaryLower.Band0X42Scalar6430
import ProximityPrize.SubmissionBinaryLower.Band1X42Scalar6430
import ProximityPrize.SubmissionBinaryLower.Band2X42Scalar6430
import ProximityPrize.SubmissionBinaryLower.BandLabels6430

namespace ProximityPrize.SubmissionBinaryLower.B6440Band

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ)
open B6407HybridP64 (A eval_linePow)
open B6407HardScalarResidual (fits)
open B6407LabelFibre (exceptional order_three_exceptional leading leading_ne leading_seed_cap order_three_fits)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

theorem scalar_card_le_ordinate {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀)
    (lo : 5242874 ≤ f.WF) (hi : f.WF < 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (many : ∀ P ∈ S, A ≤ (fits u P).card)
    (roots : ∀ P ∈ S, evalContact F₀ P = 0)
    (profile : 321000 + 0 * orderCount f.k 3 ≤
      f.WF - 5242874 + 4 * orderCount f.k 0 + 2 * orderCount f.k 1)
    (gap : ∀ P ∈ S, 55001 ≤ G_val f.WF f.k (fits u P)) :
    S.card ≤ 4202 := by
  by_cases h0 : f.WF < 5547875
  · exact (BBand0X42.scalar_card_le_ordinate f lift lo hi S deg many roots (by omega) (by omega) profile gap).trans (by decide)
  by_cases h1 : f.WF < 5587875
  · exact (BBand1X42.scalar_card_le_ordinate f lift lo hi S deg many roots (by omega) (by omega) profile gap).trans (by decide)
  exact (BBand2X42.scalar_card_le_ordinate f lift lo hi S deg many roots (by omega) (by omega) profile gap).trans (by decide)

end ProximityPrize.SubmissionBinaryLower.B6440Band
