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
theorem sail7_21 : Page .std 21 7 7000 3206 31500 77 85420995188266856 := by
  refine run_page (i:=270) (x:=887211) (xs:=[
    ⟨298,889646⟩,
    ⟨384,915890⟩,
    ⟨528,986649⟩,
    ⟨728,1106992⟩,
    ⟨986,1281758⟩,
    ⟨1302,1514942⟩,
    ⟨1675,1808480⟩,
    ⟨2105,2203459⟩,
    ⟨2592,2653506⟩,
    ⟨3137,3157339⟩,
    ⟨3740,3714908⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_21blk0 : Coverage 21 7 7000 3206 31500 77 85420995188266856 2752491 4996069 :=
  agree (xs:=[
    ⟨7009,100,3278637,100700794284146⟩,
    ⟨7091,95,3604276,106766728373332⟩,
    ⟨7120,89,3905213,112289182151518⟩,
    ⟨7219,87,4195779,117829512609342⟩,
    ⟨7260,83,4484924,123216300976298⟩,
    ⟨7316,80,4776146,128693889114307⟩,
    ⟨7332,77,4996068,132827711909514⟩]) sail7_21 (by decide +kernel)
theorem sail7_21Plan : ModePlan .std 21 7 :=
  assemble sail7_21 sail7_21blk0
end Aster71.Swell
end
