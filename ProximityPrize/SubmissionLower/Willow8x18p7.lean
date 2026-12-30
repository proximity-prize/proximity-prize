import ProximityPrize.SubmissionLower.RillLane
import ProximityPrize.SubmissionLower.LinearGraph
import ProximityPrize.SubmissionLower.BevelQuartic
import ProximityPrize.SubmissionLower.Brook8x20p1q6f0
import ProximityPrize.SubmissionLower.Brook8x20p2q8f4
import ProximityPrize.SubmissionLower.Brook8x15p2q7f3
import ProximityPrize.SubmissionLower.Brook8x18p1q7f0
import ProximityPrize.SubmissionLower.RillSide8x14p2

set_option linter.all false
set_option Elab.async false

section UnitWillow8x18p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x18p7k0 : List Node := [⟨825,5180181⟩,⟨1079,5263887⟩,⟨1671,5549734⟩,⟨2263,5894174⟩,⟨3053,6405005⟩,⟨3478,6451176⟩,⟨3721,6518918⟩,⟨4046,6644987⟩,⟨4614,6938789⟩,⟨4938,7137906⟩,⟨5372,7431616⟩,⟨5750,7707602⟩,⟨6256,8100199⟩,⟨6346,8172374⟩,⟨6887,8709637⟩,⟨8466,10305106⟩,⟨9531,11394497⟩,⟨10951,12856630⟩,⟨12371,14325857⟩,⟨14266,16293544⟩,⟨17581,19747062⟩,⟨22001,24363735⟩]
theorem card_Willow8x18p7k0 : Willow 18 8 7 39500 16501 169840 346 55642539615860787249 := by
  have hp : pageMix 18 8 39500 16501 169840 346 636 5154343 ns_Willow8x18p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x18p7k0_0 : Coverage 18 8 39500 16501 16501 16501 8 8 169840 346 55642539615860787249 2359278 4636425 0 8 :=
  agree (xs:=[⟨37007,525,2660442,79404449670202801,0⟩,⟨37040,501,2801583,81437687435734490,0⟩,⟨37286,492,2942725,83557203536095874,0⟩,⟨37659,491,3083866,85702339774805760,0⟩,⟨37865,481,3225008,87809626324169747,0⟩,⟨38036,470,3366149,89913188526748889,0⟩,⟨38209,460,3507291,92021215457313691,0⟩,⟨38367,450,3648432,94135152255108974,0⟩,⟨38767,452,3789574,96286701500630970,0⟩,⟨38925,443,3930715,98393888466525755,0⟩,⟨39068,434,4071857,100499117064281993,0⟩,⟨39197,425,4212998,102606745126686318,0⟩,⟨39337,417,4354140,104724372522321646,0⟩,⟨39719,419,4495282,106874287554025876,0⟩,⟨39815,410,4636424,108975874941269171,0⟩]) (by decide +kernel)

theorem edge_Willow8x18p7k0 : Coverage 18 8 39500 16501 16501 16501 8 8 169840 346 55642539615860787249 2359278 4636425 0 8 :=
  pass_Willow8x18p7k0_0
end Aster71.Bevel
end UnitWillow8x18p7

section UnitWillow8x18p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x18p8k0 : List Node := [⟨825,5180181⟩,⟨1079,5263887⟩,⟨1671,5549734⟩,⟨2263,5894174⟩,⟨3053,6405005⟩,⟨3478,6451176⟩,⟨3721,6518918⟩,⟨4046,6644987⟩,⟨4614,6938789⟩,⟨4938,7137906⟩,⟨5372,7431616⟩,⟨5750,7707602⟩,⟨6256,8100199⟩,⟨6346,8172374⟩,⟨6887,8709637⟩,⟨8466,10305106⟩,⟨9531,11394497⟩,⟨10951,12856630⟩,⟨12371,14325857⟩,⟨14266,16293544⟩,⟨17581,19747062⟩,⟨22001,24363735⟩]
theorem card_Willow8x18p8k0 : Willow 18 8 8 39500 16501 169840 346 53713279034146390566 := by
  have hp : pageMix 18 8 39500 16501 169840 346 636 5154343 ns_Willow8x18p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x18p8k0_0 : Coverage 18 8 39500 16501 16501 16501 8 8 169840 346 53713279034146390566 2359278 4636425 0 8 :=
  agree (xs:=[⟨37007,525,2660442,79404449670202801,0⟩,⟨37040,501,2801583,81437687435734490,0⟩,⟨37286,492,2942725,83557203536095874,0⟩,⟨37659,491,3083866,85702339774805760,0⟩,⟨37865,481,3225008,87809626324169747,0⟩,⟨38036,470,3366149,89913188526748889,0⟩,⟨38209,460,3507291,92021215457313691,0⟩,⟨38367,450,3648432,94135152255108974,0⟩,⟨38767,452,3789574,96286701500630970,0⟩,⟨38925,443,3930715,98393888466525755,0⟩,⟨39068,434,4071857,100499117064281993,0⟩,⟨39197,425,4212998,102606745126686318,0⟩,⟨39337,417,4354140,104724372522321646,0⟩,⟨39719,419,4495282,106874287554025876,0⟩,⟨39815,410,4636424,108975874941269171,0⟩]) (by decide +kernel)

theorem edge_Willow8x18p8k0 : Coverage 18 8 39500 16501 16501 16501 8 8 169840 346 53713279034146390566 2359278 4636425 0 8 :=
  pass_Willow8x18p8k0_0
end Aster71.Bevel
end UnitWillow8x18p8

section UnitGroveEast
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Aster71.Swell
open Bevel
theorem lane8_15 : GrovePlan 15 8 := by
  intro r f q hr hb hq hu hf hp he
  by_cases test2 : r=2 ∧ f=3 ∧ q=8
  · obtain ⟨rfl,rfl,rfl⟩ := test2
    exact GroveLane.willow card_Willow8x15p8k0 edge_Willow8x15p8k0 (by unfold PoleShape;omega)
  by_cases test1 : r=1 ∧ f=3 ∧ q=7
  · obtain ⟨rfl,rfl,rfl⟩ := test1
    exact GroveLane.willow card_Willow8x15p7k0 edge_Willow8x15p7k0 (by unfold PoleShape;omega)
  apply GroveLane.lift
  have ht : RillLane 15 8 r 2311800 4101453 := (RillLane.join (RillLane.join (RillLane.plain card_Rill8x15p0k0 edge_Rill8x15p0k0) (RillLane.plain card_Rill8x15p0k1 edge_Rill8x15p0k1)) (RillLane.join (RillLane.plain card_Rill8x15p0k2 edge_Rill8x15p0k2) (RillLane.plain card_Rill8x15p0k3 edge_Rill8x15p0k3)))
  refine BrookLane.join ?_ (BrookLane.lift ht)
  have h : r ≤ 2 := by omega
  interval_cases r
  · by_cases hsmall : q≤6
    · exact (BrookLane.join (BrookLane.short card_Brook8x15p1q6f0k0 edge_Brook8x15p1q6f0k0 hsmall) (BrookLane.short card_Brook8x15p1q6f0k1 edge_Brook8x15p1q6f0k1 hsmall))
    have hbig : 7≤q := by omega
    interval_cases q
    · have h₀ : 3≤f := by omega
      have h₁ : f≤3 := by omega
      interval_cases f
      · omega
    · have h₀ : 4≤f := by omega
      have h₁ : f≤4 := by omega
      interval_cases f
      · exact (BrookLane.join (BrookLane.both card_Brook8x15p1q8f4k0 edge_Brook8x15p1q8f4k0) (BrookLane.both card_Brook8x15p1q8f4k1 edge_Brook8x15p1q8f4k1))
  · by_cases hsmall : q≤6
    · exact (BrookLane.join (BrookLane.short card_Brook8x15p2q6f0k0 edge_Brook8x15p2q6f0k0 hsmall) (BrookLane.short card_Brook8x15p2q6f0k1 edge_Brook8x15p2q6f0k1 hsmall))
    have hbig : 7≤q := by omega
    interval_cases q
    · have h₀ : 3≤f := by omega
      have h₁ : f≤3 := by omega
      interval_cases f
      · exact (BrookLane.join (BrookLane.both card_Brook8x15p2q7f3k0 edge_Brook8x15p2q7f3k0) (BrookLane.both card_Brook8x15p2q7f3k1 edge_Brook8x15p2q7f3k1))
    · have h₀ : 3≤f := by omega
      have h₁ : f≤4 := by omega
      interval_cases f
      · omega
      · exact (BrookLane.join (BrookLane.both card_Brook8x15p2q8f4k0 edge_Brook8x15p2q8f4k0) (BrookLane.both card_Brook8x15p2q8f4k1 edge_Brook8x15p2q8f4k1))

theorem lane8_18 : GrovePlan 18 8 := by
  intro r f q hr hb hq hu hf hp he
  by_cases test2 : r=2 ∧ f=3 ∧ q=8
  · obtain ⟨rfl,rfl,rfl⟩ := test2
    exact GroveLane.willow card_Willow8x18p8k0 edge_Willow8x18p8k0 (by unfold PoleShape;omega)
  by_cases test1 : r=1 ∧ f=3 ∧ q=7
  · obtain ⟨rfl,rfl,rfl⟩ := test1
    exact GroveLane.willow card_Willow8x18p7k0 edge_Willow8x18p7k0 (by unfold PoleShape;omega)
  apply GroveLane.lift
  have ht : RillLane 18 8 r 2708160 4636425 := (RillLane.plain card_Rill8x18p0k0 edge_Rill8x18p0k0)
  refine BrookLane.join ?_ (BrookLane.lift ht)
  have h : r ≤ 2 := by omega
  interval_cases r
  · by_cases hsmall : q≤7
    · exact (BrookLane.join (BrookLane.short card_Brook8x18p1q7f0k0 edge_Brook8x18p1q7f0k0 hsmall) (BrookLane.short card_Brook8x18p1q7f0k1 edge_Brook8x18p1q7f0k1 hsmall))
    have hbig : 8≤q := by omega
    interval_cases q
    · have h₀ : 4≤f := by omega
      have h₁ : f≤4 := by omega
      interval_cases f
      · exact (BrookLane.join (BrookLane.both card_Brook8x18p1q8f4k0 edge_Brook8x18p1q8f4k0) (BrookLane.both card_Brook8x18p1q8f4k1 edge_Brook8x18p1q8f4k1))
  · by_cases hsmall : q≤7
    · exact (BrookLane.join (BrookLane.short card_Brook8x18p2q7f0k0 edge_Brook8x18p2q7f0k0 hsmall) (BrookLane.short card_Brook8x18p2q7f0k1 edge_Brook8x18p2q7f0k1 hsmall))
    have hbig : 8≤q := by omega
    interval_cases q
    · have h₀ : 3≤f := by omega
      have h₁ : f≤4 := by omega
      interval_cases f
      · omega
      · exact (BrookLane.join (BrookLane.both card_Brook8x18p2q8f4k0 edge_Brook8x18p2q8f4k0) (BrookLane.both card_Brook8x18p2q8f4k1 edge_Brook8x18p2q8f4k1))

end Aster71.Swell
end UnitGroveEast
