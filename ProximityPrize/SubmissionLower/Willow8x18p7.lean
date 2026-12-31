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
private def qL0 : List Node := [⟨825,5134803⟩,⟨1079,5217141⟩,⟨1671,5498270⟩,⟨2263,5856465⟩,⟨3053,6355014⟩,⟨3478,6394641⟩,⟨3721,6458602⟩,⟨4046,6579584⟩,⟨4614,6864437⟩,⟨4938,7058426⟩,⟨5372,7345252⟩,⟨5750,7615230⟩,⟨6256,7999773⟩,⟨6346,8070515⟩,⟨6887,8576793⟩,⟨8466,10147927⟩,⟨9531,11220702⟩,⟨10951,12660533⟩,⟨12371,14107351⟩,⟨14266,16045025⟩,⟨17581,19445868⟩,⟨22001,23992125⟩]
theorem card_Willow8x18p7k0 : Willow 18 8 7 39500 16501 169840 346 55286811279397289115 := by
  have hp : pageMix 18 8 39500 16501 169840 346 636 5109386 qL0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem qL1 : Coverage 18 8 39500 16501 16501 16501 8 8 169840 346 55286811279397289115 2359278 4636425 0 8 :=
  agree (xs:=[⟨37009,525,2660442,79414998737286338,0⟩,⟨37042,501,2801583,81448429279554033,0⟩,⟨37288,492,2942725,83568146402226099,0⟩,⟨37661,491,3083866,85713487644933515,0⟩,⟨37867,481,3225008,87820896780028664,0⟩,⟨38038,470,3366149,89924660205004362,0⟩,⟨38211,460,3507291,92032890988063044,0⟩,⟨38369,450,3648432,94147034157015398,0⟩,⟨38769,452,3789574,96298793735105161,0⟩,⟨38927,443,3930715,98406086827559604,0⟩,⟨39070,434,4071857,100511522341558358,0⟩,⟨39199,425,4212998,102619359388121587,0⟩,⟨39339,417,4354140,104737198045765985,0⟩,⟨39721,419,4495282,106887209671822898,0⟩,⟨39817,410,4636424,108989128626802378,0⟩]) (by decide +kernel)

theorem edge_Willow8x18p7k0 : Coverage 18 8 39500 16501 16501 16501 8 8 169840 346 55286811279397289115 2359278 4636425 0 8 :=
  qL1
end Aster71.Bevel
end UnitWillow8x18p7

section UnitWillow8x18p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def qL2 : List Node := [⟨825,5134803⟩,⟨1079,5217141⟩,⟨1671,5498270⟩,⟨2263,5856465⟩,⟨3053,6355014⟩,⟨3478,6394641⟩,⟨3721,6458602⟩,⟨4046,6579584⟩,⟨4614,6864437⟩,⟨4938,7058426⟩,⟨5372,7345252⟩,⟨5750,7615230⟩,⟨6256,7999773⟩,⟨6346,8070515⟩,⟨6887,8576793⟩,⟨8466,10147927⟩,⟨9531,11220702⟩,⟨10951,12660533⟩,⟨12371,14107351⟩,⟨14266,16045025⟩,⟨17581,19445868⟩,⟨22001,23992125⟩]
theorem card_Willow8x18p8k0 : Willow 18 8 8 39500 16501 169840 346 53369884654078050180 := by
  have hp : pageMix 18 8 39500 16501 169840 346 636 5109386 qL2=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem qL3 : Coverage 18 8 39500 16501 16501 16501 8 8 169840 346 53369884654078050180 2359278 4636425 0 8 :=
  agree (xs:=[⟨37009,525,2660442,79414998737286338,0⟩,⟨37042,501,2801583,81448429279554033,0⟩,⟨37288,492,2942725,83568146402226099,0⟩,⟨37661,491,3083866,85713487644933515,0⟩,⟨37867,481,3225008,87820896780028664,0⟩,⟨38038,470,3366149,89924660205004362,0⟩,⟨38211,460,3507291,92032890988063044,0⟩,⟨38369,450,3648432,94147034157015398,0⟩,⟨38769,452,3789574,96298793735105161,0⟩,⟨38927,443,3930715,98406086827559604,0⟩,⟨39070,434,4071857,100511522341558358,0⟩,⟨39199,425,4212998,102619359388121587,0⟩,⟨39339,417,4354140,104737198045765985,0⟩,⟨39721,419,4495282,106887209671822898,0⟩,⟨39817,410,4636424,108989128626802378,0⟩]) (by decide +kernel)

theorem edge_Willow8x18p8k0 : Coverage 18 8 39500 16501 16501 16501 8 8 169840 346 53369884654078050180 2359278 4636425 0 8 :=
  qL3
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
