import ProximityPrize.SubmissionLower.R6960HelperPrefix
import ProximityPrize.SubmissionLower.R6960PrefixReceipt
import ProximityPrize.SubmissionLower.Band78_ShaveS2Weighted

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-!
# Universal Pencil Annihilator and Axis-Degree Closure (`Band78_Pencil`)

Shared across all near-band windows `[2356, 2491]` at `A = 179623`.
Given an `FX`-submodule `V : Submodule FX Jet` with unique common prime `G` and any nonzero
`Q : Jet` avoiding `G`, builds a `Prepared` object on `W := V ⊔ Submodule.span FX {Q}` with
`out.exception = 1`, `RowCaps` bounded by `maxShape sV sQ`, contact transfer, and
per-axis seed degree preservation under `V ⊔ Submodule.span FX {Q}`.
-/

namespace Koala6978.Band78.Pencil
noncomputable section

open Polynomial
open K1_14 (FX Seeds Equation Jet Shape)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_3 (shiftedWord)
open K1_14_3 (NoMovingCommon)
open Lower6960.DifferentialContact (Native)
open Lower6960.PrefixRows (Common Prepared power_caps)
open Koala6978.ShaveS2Core (axisRowMap)
open Koala6978.ShaveS2Weighted (axisRowMap_deg0_add axisRowMap_deg0_smul)
open scoped Classical

/-- Componentwise maximum of two `Shape`s (`m, B, J, U`). -/
def maxShape (s t : Shape) : Shape :=
  ⟨max s.m t.m, max s.B t.B, max s.J t.J, max s.U t.U⟩


































































































































































































end
end Koala6978.Band78.Pencil
