import ProximityPrize.SubmissionLower.Ledger88Bill3
import ProximityPrize.SubmissionLower.Ledger88Bill4
import ProximityPrize.SubmissionLower.Ledger88Bill5
import ProximityPrize.SubmissionLower.Ledger88Bill6
import ProximityPrize.SubmissionLower.Ledger88Bill7
import ProximityPrize.SubmissionLower.Ledger88Bill8
import ProximityPrize.SubmissionLower.Ledger88Bill9
import ProximityPrize.SubmissionLower.Ledger88Bill10
import ProximityPrize.SubmissionLower.Ledger88Bill11
import ProximityPrize.SubmissionLower.Ledger88Bill12
import ProximityPrize.SubmissionLower.Ledger88Bill13
import ProximityPrize.SubmissionLower.Aug88

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Solve12
noncomputable section
open Join03
open K1_13 (Shape InBox)
open Part41 (residual clip bank)
open Part41.Slices88 (test88 shrink88)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Proof07 (dot Packing)
open Pass86 (floorV floorL floorX tilted)
open Proof08 (Certified LowCertified pref)
theorem ledger {b j:ℕ} (hs:State b j):Settled b j:=by
  rcases hs with ⟨rfl,rfl⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · exact ⟨by decide,Route.initial (by decide)⟩
  interval_cases j
  · exact bill3 h₃ h₄
  · exact bill4 h₃ h₄
  · exact bill5 h₃ h₄
  · exact bill6 h₃ h₄
  · exact bill7 h₃ h₄
  · exact bill8 h₃ h₄
  · exact bill9 h₃ h₄
  · exact bill10 h₃ h₄
  · exact bill11 h₃ h₄
  · exact bill12 h₃ h₄
  · exact bill13 h₃ h₄

theorem head_fee {w:Word} (H:Head w) :
    splitCharge (shape4 H.product).b (shape4 H.product).j ≤ Part27.combinedBudget:=
  (ledger (head_state H)).1

theorem head_route {w:Word} (H:Head w) :
    Route (shape4 H.product).b (shape4 H.product).j
      (Part27.combinedBudget - splitCharge (shape4 H.product).b (shape4 H.product).j):=
  (ledger (head_state H)).2

end
end Koala6979.Solve12
