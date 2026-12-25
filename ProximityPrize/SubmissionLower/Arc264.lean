import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 24000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
theorem sail8_10 : Page .std 10 8 7000 2611 31500 77 42150043497912540 := by
  refine run_page (i:=213) (x:=704829) (xs:=[
    ⟨240,707607⟩,
    ⟨321,735099⟩,
    ⟨456,805588⟩,
    ⟨645,924264⟩,
    ⟨888,1095071⟩,
    ⟨1185,1321634⟩,
    ⟨1536,1605819⟩,
    ⟨1941,1958060⟩,
    ⟨2400,2382436⟩,
    ⟨2913,2856827⟩,
    ⟨3481,3382133⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_10blk0 : Coverage 10 8 7000 2611 31500 77 42150043497912540 1310710 2925575 :=
  agree (xs:=[
    ⟨6099,95,1745470,51992878967581⟩,
    ⟨6168,92,1935688,54063949111732⟩,
    ⟨6228,91,2073611,55591907891716⟩,
    ⟨6264,89,2192116,56879238984771⟩,
    ⟨6291,87,2297759,58027705904702⟩,
    ⟨6325,86,2394446,59089502150719⟩,
    ⟨6354,85,2483007,60062759456644⟩,
    ⟨6380,84,2567355,60985769195824⟩,
    ⟨6402,83,2645215,61843085327494⟩,
    ⟨6422,82,2720651,62666238833035⟩,
    ⟨6456,82,2793743,63473027191395⟩,
    ⟨6487,82,2860386,64215185610941⟩,
    ⟨6484,80,2925574,64920539579089⟩]) sail8_10 (by decide +kernel)
theorem sail8_10blk13 : Coverage 10 8 7000 2611 31500 77 42150043497912540 2925575 3211759 :=
  agree (xs:=[
    ⟨6513,80,2989456,65626376808745⟩,
    ⟨6523,79,3049721,66286562002288⟩,
    ⟨6550,79,3109941,66949636290237⟩,
    ⟨6576,79,3167931,67590855290615⟩,
    ⟨6560,77,3211758,68087540023879⟩]) sail8_10 (by decide +kernel)
theorem sail8_10Plan : ModePlan .std 10 8 :=
  assemble sail8_10 (Coverage.join sail8_10blk0 sail8_10blk13)
end Aster71.Swell
end
