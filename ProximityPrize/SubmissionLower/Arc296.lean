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
theorem sail10_6 : Page .std 6 10 7000 2568 31500 62 60332097691850814 := by
  refine run_page (i:=303) (x:=993661) (xs:=[
    ⟨335,996419⟩,
    ⟨434,1026901⟩,
    ⟨598,1108000⟩,
    ⟨828,1247112⟩,
    ⟨1124,1448670⟩,
    ⟨1486,1775229⟩,
    ⟨1913,2168536⟩,
    ⟨2406,2623526⟩,
    ⟨2965,3139924⟩,
    ⟨3589,3716661⟩,
    ⟨4280,4355506⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail10_6blk0 : Coverage 6 10 7000 2568 31500 62 60332097691850814 786426 2854897 :=
  agree (xs:=[
    ⟨5885,82,1559907,56428386653962⟩,
    ⟨5976,78,1846822,59373633646156⟩,
    ⟨6049,76,2065184,61655001340093⟩,
    ⟨6101,74,2245230,63534289968570⟩,
    ⟨6154,73,2404007,65205983601937⟩,
    ⟨6184,71,2546446,66686221354600⟩,
    ⟨6221,70,2675964,68046772260313⟩,
    ⟨6253,69,2796437,69310195860104⟩,
    ⟨6163,62,2854896,69905053070150⟩]) sail10_6 (by decide +kernel)
theorem sail10_6Plan : ModePlan .std 6 10 :=
  assemble sail10_6 sail10_6blk0
end Aster71.Swell
end
