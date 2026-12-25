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
theorem sail8_3 : Page 3 8 5404 1860 16000 60 9029033601252776 := by
  refine run_page (i:=123) (x:=386333) (xs:=[
    ⟨136,387445⟩,
    ⟨172,397546⟩,
    ⟨232,424524⟩,
    ⟨316,471034⟩,
    ⟨424,538531⟩,
    ⟨556,628536⟩,
    ⟨713,742983⟩,
    ⟨893,880951⟩,
    ⟨1098,1043927⟩,
    ⟨1326,1229963⟩,
    ⟨1579,1441041⟩,
    ⟨1855,1681946⟩,
    ⟨2156,1944686⟩,
    ⟨2480,2227513⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_3blk0 : Coverage 3 8 5404 1860 16000 60 9029033601252776 393213 1962841 :=
  agree (xs:=[
    ⟨4445,78,1032361,13675094302987⟩,
    ⟨4493,72,1238436,14270712887548⟩,
    ⟨4547,71,1390125,14750562288608⟩,
    ⟨4579,69,1512768,15131150433753⟩,
    ⟨4620,69,1617283,15463727442724⟩,
    ⟨4645,68,1706061,15742859358187⟩,
    ⟨4666,67,1786953,15995873872925⟩,
    ⟨4684,66,1862270,16230305927586⟩,
    ⟨4709,66,1928852,16441791128889⟩,
    ⟨4722,66,1962840,16552356315871⟩]) sail8_3 (by decide +kernel)
theorem sailPlan8_3 : Plan 3 8 :=
  assemble sail8_3 sail8_3blk0
end Aster71.Swell
end
