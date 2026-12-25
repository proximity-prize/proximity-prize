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
theorem sail10_7 : Page .std 7 10 7000 2582 31500 62 62633531866370570 := by
  refine run_page (i:=308) (x:=1006536) (xs:=[
    ⟨341,1009478⟩,
    ⟨440,1040001⟩,
    ⟨605,1121405⟩,
    ⟨836,1260881⟩,
    ⟨1133,1462819⟩,
    ⟨1496,1794071⟩,
    ⟨1925,2189126⟩,
    ⟨2421,2646822⟩,
    ⟨2982,3165023⟩,
    ⟨3609,3744501⟩,
    ⟨4303,4386096⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail10_7blk0 : Coverage 7 10 7000 2582 31500 62 62633531866370570 917497 3033328 :=
  agree (xs:=[
    ⟨5921,81,1659442,58005109037461⟩,
    ⟨6007,77,1943702,60976456744736⟩,
    ⟨6078,75,2162790,63302006712467⟩,
    ⟨6128,73,2343086,65213675907762⟩,
    ⟨6180,72,2502933,66918799592132⟩,
    ⟨6224,71,2647395,68461504621645⟩,
    ⟨6261,70,2778335,69859178135219⟩,
    ⟨6293,69,2900270,71158044812160⟩,
    ⟨6321,68,3015396,72382660491118⟩,
    ⟨6225,62,3033327,72549668466768⟩]) sail10_7 (by decide +kernel)
theorem sail10_7Plan : ModePlan .std 7 10 :=
  assemble sail10_7 sail10_7blk0
end Aster71.Swell
end
