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
theorem sail8_8 : Page .std 8 8 7000 2562 31500 77 38158639567481656 := by
  refine run_page (i:=208) (x:=690827) (xs:=[
    ⟨234,693425⟩,
    ⟨314,720513⟩,
    ⟨446,789459⟩,
    ⟨632,906260⟩,
    ⟨870,1073542⟩,
    ⟨1162,1296266⟩,
    ⟨1507,1575588⟩,
    ⟨1904,1917849⟩,
    ⟨2355,2334842⟩,
    ⟨2859,2800920⟩,
    ⟨3416,3316059⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_8blk0 : Coverage 8 8 7000 2562 31500 77 38158639567481656 1048568 2657300 :=
  agree (xs:=[
    ⟨6023,99,1535528,48068942064924⟩,
    ⟨6078,94,1722140,49928441905984⟩,
    ⟨6131,92,1861880,51377903819513⟩,
    ⟨6170,90,1980312,52600967867524⟩,
    ⟨6199,88,2084018,53672162514048⟩,
    ⟨6244,88,2174236,54627840915180⟩,
    ⟨6261,86,2260173,55511180382217⟩,
    ⟨6298,86,2336058,56313284084049⟩,
    ⟨6306,84,2408931,57063256510703⟩,
    ⟨6338,84,2476105,57769646331711⟩,
    ⟨6354,83,2540134,58435533577330⟩,
    ⟨6367,82,2599255,59052789792548⟩,
    ⟨6394,82,2657299,59661637283048⟩]) sail8_8 (by decide +kernel)
theorem sail8_8blk13 : Coverage 8 8 7000 2562 31500 77 38158639567481656 2657300 2854897 :=
  agree (xs:=[
    ⟨6405,81,2714219,60250612657628⟩,
    ⟨6431,81,2770794,60842190791533⟩,
    ⟨6455,81,2823018,61393638094118⟩,
    ⟨6405,77,2854896,61716580702253⟩]) sail8_8 (by decide +kernel)
theorem sail8_8Plan : ModePlan .std 8 8 :=
  assemble sail8_8 (Coverage.join sail8_8blk0 sail8_8blk13)
end Aster71.Swell
end
