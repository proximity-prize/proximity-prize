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
theorem sail9_9 : Page .std 9 9 7000 2632 31500 62 54725162126975856 := by
  refine run_page (i:=264) (x:=866280) (xs:=[
    ⟨294,869135⟩,
    ⟨385,898347⟩,
    ⟨538,975778⟩,
    ⟨751,1106716⟩,
    ⟨1025,1295852⟩,
    ⟨1360,1562921⟩,
    ⟨1755,1927144⟩,
    ⟨2212,2349156⟩,
    ⟨2730,2827842⟩,
    ⟨3308,3362176⟩,
    ⟨3948,3953952⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_9blk0 : Coverage 9 9 7000 2632 31500 62 54725162126975856 1179639 3211759 :=
  agree (xs:=[
    ⟨6044,88,1774740,57244202492959⟩,
    ⟨6116,84,2011628,59854811088956⟩,
    ⟨6177,82,2192378,61879514447030⟩,
    ⟨6221,80,2344606,63579838989123⟩,
    ⟨6270,79,2483794,65141593687301⟩,
    ⟨6312,78,2610696,66569775418725⟩,
    ⟨6348,77,2727127,67878583477022⟩,
    ⟨6380,76,2837312,69110920647284⟩,
    ⟨6408,75,2941006,70275180242090⟩,
    ⟨6432,74,3037949,71363608632636⟩,
    ⟨6454,73,3132689,72423238799893⟩,
    ⟨6341,65,3211758,73269814641688⟩]) sail9_9 (by decide +kernel)
theorem sail9_9Plan : ModePlan .std 9 9 :=
  assemble sail9_9 sail9_9blk0
end Aster71.Swell
end
