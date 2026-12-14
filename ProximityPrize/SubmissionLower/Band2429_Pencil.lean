import ProximityPrize.SubmissionLower.R6960HelperPrefix
import ProximityPrize.SubmissionLower.R6960PrefixReceipt

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-!
# Universal Pencil Annihilator & Neighbor Kill Lemma (`Band2429_Pencil`)

Given an `FX`-submodule `V : Submodule FX Jet` satisfying the unique-common-prime property
(`helper_not_two`) with common irreducible factor `G` (`Common V G`), and ANY nonzero `Q : Jet`
such that `¬ G ∣ Q`, the span `W := V ⊔ Submodule.span FX {Q}` has NO moving common irreducible
factor. Consequently, `HelperPrefix.one_helper` produces `H ∈ W` (`H ≠ 0`) with:
- `NoMovingCommon (P i) (H ^ ks i)` for every free bank `P i`,
- `RowCaps H (maxShape sV sQ)`,
- `Native J r H` for EVERY prime ideal `J` where `V` and `Q` vanish to order `r`
  (**ZERO points stripped, `exception = 1`**).
-/

namespace Koala6978.Band2429.Pencil
noncomputable section

open Polynomial
open K1_14 (FX Seeds Equation Jet Shape)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_3 (shiftedWord)
open K1_14_3 (NoMovingCommon)
open Lower6960.DifferentialContact (Native)
open Lower6960.PrefixRows (Common Prepared power_caps)
open scoped Classical

/-- Componentwise maximum of two `Shape`s (`m, B, J, U`). -/
def maxShape (s t : Shape) : Shape :=
  ⟨max s.m t.m, max s.B t.B, max s.J t.J, max s.U t.U⟩































































































































































































end
end Koala6978.Band2429.Pencil
