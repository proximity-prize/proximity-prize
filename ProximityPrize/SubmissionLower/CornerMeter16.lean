import ProximityPrize.SubmissionLower.PeakMeter7114
import ProximityPrize.SubmissionLower.CornerLane16
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor
theorem approvedCorner {L : Layers (value 11360328)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 5135242 (cb0::cornerLane)) s) :
    Ticketed L (available feesPeak) s :=
  from_prices (by decide +kernel) (by decide +kernel) h
end Iris71.Certificate.Corridor
noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical
variable {N : Net Ω (Fin 5)} {G h b₀ : ℕ}
local notation "unitC" => Atlas71.Physical.factor
theorem boundsCorner {L : Layers (value 11360328)}
    (m : Meter N h b₀ L) (pr : Presented N (3*h*b₀)) (hd : G ≤ b₀*(47*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, Located N (3*h*b₀) L (Prices 5135242 (cb0::cornerLane)) (cb0::cornerLane) i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  obtain ⟨i,j,a⟩ := locate firstCorner routeCorner hL hR
  exact ⟨i,j,a,m.enhanced_bounded pr (gate_of_chosen a.chosen (by decide +kernel))
    (approvedCorner a.good) hd chargesPeak q⟩
end Iris71.Certificate.Corridor
end
