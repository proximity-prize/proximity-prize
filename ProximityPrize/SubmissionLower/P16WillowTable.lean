import ProximityPrize.SubmissionLower.P16SideTables

set_option linter.all false
set_option Elab.async false

section UnitWillow8x18p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x18p7k0 : List Node := [⟨825,5129032⟩,⟨1079,5211199⟩,⟨1671,5491758⟩,⟨2263,5829740⟩,⟨3053,6330866⟩,⟨3079,6348898⟩,⟨3080,6348898⟩,⟨3478,6387501⟩,⟨3721,6451014⟩,⟨4046,6571387⟩,⟨4614,6855153⟩,⟨4938,7048515⟩,⟨5372,7334491⟩,⟨5750,7603725⟩,⟨6256,7987268⟩,⟨6346,8057832⟩,⟨6887,8560629⟩,⟨8466,10128686⟩,⟨9531,11199368⟩,⟨10951,12636398⟩,⟨12371,14080402⟩,⟨14266,16014315⟩,⟨17581,19408561⟩,⟨22001,23946005⟩]
theorem card_Willow8x18p7k0 : Willow 18 8 7 39500 16501 169840 346 54895411495906252475 := by
  have hp : pageMix 18 8 39500 16501 169840 346 636 5103675 ns_Willow8x18p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x18p7k0_0 : Coverage 18 8 39500 16501 16501 16501 8 8 169840 346 54895411495906252475 2359278 4636425 0 8 :=
  agree (xs:=[⟨37011,525,2660442,79425548486044966,0⟩,⟨37044,501,2801583,81459171796140947,0⟩,⟨37290,492,2942725,83579089932633500,0⟩,⟨37663,491,3083866,85724636171327684,0⟩,⟨37869,481,3225008,87832167883596705,0⟩,⟨38040,470,3366149,89936132522763671,0⟩,⟨38213,460,3507291,92044567150654814,0⟩,⟨38192,450,3577862,93097911769399011,0⟩,⟨38371,450,3648432,94158916683587256,0⟩,⟨38592,452,3719003,95236863499595331,0⟩,⟨38771,452,3789574,96310886587323114,0⟩,⟨38929,443,3930715,98418285794029299,0⟩,⟨39072,434,4071857,100523928217347503,0⟩,⟨39202,425,4212998,102638281890300827,0⟩,⟨39341,417,4354140,104750024155101740,0⟩,⟨39723,419,4495282,106900132360326025,0⟩,⟨39819,410,4636424,109002382886941881,0⟩]) (by decide +kernel)

theorem edge_Willow8x18p7k0 : Coverage 18 8 39500 16501 16501 16501 8 8 169840 346 54895411495906252475 2359278 4636425 0 8 :=
  pass_Willow8x18p7k0_0
end Pine71.Bevel
end UnitWillow8x18p7

section UnitWillow8x18p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x18p8k0 : List Node := [⟨825,5129032⟩,⟨1079,5211199⟩,⟨1671,5491758⟩,⟨2263,5829740⟩,⟨3053,6330866⟩,⟨3079,6348898⟩,⟨3080,6348898⟩,⟨3478,6387501⟩,⟨3721,6451014⟩,⟨4046,6571387⟩,⟨4614,6855153⟩,⟨4938,7048515⟩,⟨5372,7334491⟩,⟨5750,7603725⟩,⟨6256,7987268⟩,⟨6346,8057832⟩,⟨6887,8560629⟩,⟨8466,10128686⟩,⟨9531,11199368⟩,⟨10951,12636398⟩,⟨12371,14080402⟩,⟨14266,16014315⟩,⟨17581,19408561⟩,⟨22001,23946005⟩]
theorem card_Willow8x18p8k0 : Willow 18 8 8 39500 16501 169840 346 53012642374239549271 := by
  have hp : pageMix 18 8 39500 16501 169840 346 636 5103675 ns_Willow8x18p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x18p8k0_0 : Coverage 18 8 39500 16501 16501 16501 8 8 169840 346 53012642374239549271 2359278 4636425 0 8 :=
  agree (xs:=[⟨37011,525,2660442,79425548486044966,0⟩,⟨37044,501,2801583,81459171796140947,0⟩,⟨37290,492,2942725,83579089932633500,0⟩,⟨37663,491,3083866,85724636171327684,0⟩,⟨37869,481,3225008,87832167883596705,0⟩,⟨38040,470,3366149,89936132522763671,0⟩,⟨38213,460,3507291,92044567150654814,0⟩,⟨38371,450,3648432,94158916683587256,0⟩,⟨38771,452,3789574,96310886587323114,0⟩,⟨38929,443,3930715,98418285794029299,0⟩,⟨39072,434,4071857,100523928217347503,0⟩,⟨39202,425,4212998,102638281890300827,0⟩,⟨39341,417,4354140,104750024155101740,0⟩,⟨39723,419,4495282,106900132360326025,0⟩,⟨39819,410,4636424,109002382886941881,0⟩]) (by decide +kernel)

theorem edge_Willow8x18p8k0 : Coverage 18 8 39500 16501 16501 16501 8 8 169840 346 53012642374239549271 2359278 4636425 0 8 :=
  pass_Willow8x18p8k0_0
end Pine71.Bevel
end UnitWillow8x18p8

section UnitGroveEast
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Pine71.Swell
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

end Pine71.Swell
end UnitGroveEast
