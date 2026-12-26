import ProximityPrize.SubmissionLower.SixBoost
import ProximityPrize.SubmissionLower.LinearGraph
set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Tests
open Layers Raw Census
theorem priceSixteen :
    564400000000000*firstCost 15 4 + discard 16 6 ≤ (sixBudget : ℚ) := by
  have h : 564400000000000*180*(6*15*4^2)+fee 16 6 16 6 ≤
      720*sixBudget+564400000000000*180*(3*4^3) := by decide +kernel
  have hh := graph_cleared h
  push_cast at hh
  unfold firstCost
  norm_num at hh ⊢
  exact hh
end Aster71.Tests

namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP E 2130706433] [Infinite E]
  {fam : Family} {y : K → Coord → E} {R H : Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

theorem PrimeCase.close_sixteen (hh : PrimeCase fam y R H)
    (table : Concrete k fam y) (seed : Seed fam y R)
    (hi : Raw.index H = 6) (hl : 4 ≤ H.totalDegree) (hr : H.totalDegree ≤ 16)
    (ht : Clipped.endWeight (toE H) ≤ 1)
    (hd : pderiv 2 (pderiv 3 (toE H)) = 0) : False := by
  let m := max 4 (H.totalDegree-1)
  have hf := hh.full.graph_countC table (hh.toAtom.short seed)
    (show Raw.index H = 4+2 from hi) (show m≤17 by unfold m;omega)
    (by decide) (by decide) ht hd (by unfold m;omega) (by unfold m;omega)
    (show firstCost m 4 ≤ firstCost m 4 from le_rfl)
  rcases le_or_gt H.totalDegree 15 with he|he
  · have hb : (hits fam y H).card ≤ income H.totalDegree (Raw.index H) := by
      rw [hi] at hf ⊢
      exact (Nat.cast_le (α:=ℚ)).mp (hf.trans (sixth_cost hl he))
    exact hh.large.not_ge hb
  have hb : H.totalDegree = 16 := by omega
  have hm : m = 15 := by unfold m;omega
  rw [hi,hb,hm] at hf
  apply (hh.toRich.boost_six table seed hb hi).not_ge
  exact (Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only [Nat.cast_ofNat] using priceSixteen))

end Aster71.Contact
end
end
