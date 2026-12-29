import ProximityPrize.SubmissionLower.P16Vale6x11
import ProximityPrize.SubmissionLower.P16RillSide8x12p1
import ProximityPrize.SubmissionLower.P16Shore6x18p1q6
import ProximityPrize.SubmissionLower.P16RillLane

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Pine71.Swell
open Bevel
theorem lane6_18 : ShorePlan 18 6 := by
  intro r f q hr hb hq hu hf hp he
  refine ShoreLane.join ?_ (ShoreLane.lift (BrookLane.lift (RillLane.plain card_Rill6x18p0k0 edge_Rill6x18p0k0)))
  have h : r ≤ 2 := by omega
  interval_cases r
  · exact (ShoreLane.join (ShoreLane.line card_Shore6x18p1q6k0 edge_Shore6x18p1q6k0 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore6x18p1q6k1 edge_Shore6x18p1q6k1 (by omega) (by decide +kernel) (by omega)))
  · exact (ShoreLane.join (ShoreLane.short card_Shore6x18p2q6k0 edge_Shore6x18p2q6k0 (by omega)) (ShoreLane.short card_Shore6x18p2q6k1 edge_Shore6x18p2q6k1 (by omega)))
theorem lane7_20 : ShorePlan 20 7 := by
  intro r f q hr hb hq hu hf hp he
  refine ShoreLane.join ?_ (ShoreLane.lift (BrookLane.lift (RillLane.plain card_Rill7x20p0k0 edge_Rill7x20p0k0)))
  have h : r ≤ 2 := by omega
  interval_cases r
  · exact (ShoreLane.join (ShoreLane.line card_Shore7x20p1q7k0 edge_Shore7x20p1q7k0 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x20p1q7k1 edge_Shore7x20p1q7k1 (by omega) (by decide +kernel) (by omega)))
  · exact (ShoreLane.join (ShoreLane.short card_Shore7x20p2q7k0 edge_Shore7x20p2q7k0 (by omega)) (ShoreLane.short card_Shore7x20p2q7k1 edge_Shore7x20p2q7k1 (by omega)))
end Pine71.Swell
