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
theorem sail6_13_M2 : Page .u6Mult2 13 6 10000 4094 60000 110 103873147009392745 := by
  refine run_page (i:=266) (x:=883787) (xs:=[
    ⟨280,884488⟩,
    ⟨324,893234⟩,
    ⟨398,920700⟩,
    ⟨501,971733⟩,
    ⟨633,1048003⟩,
    ⟨795,1151380⟩,
    ⟨987,1283425⟩,
    ⟨1208,1444901⟩,
    ⟨1458,1636850⟩,
    ⟨1737,1859838⟩,
    ⟨2047,2115654⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 6≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_13_M2blk0 : Coverage 13 6 10000 4094 60000 110 103873147009392745 1703923 3082801 :=
  agree (xs:=[
    ⟨9259,177,1880358,228312355120285⟩,
    ⟨9327,172,2006207,235585016405802⟩,
    ⟨9377,167,2120430,242174112898297⟩,
    ⟨9411,162,2224145,248175080453471⟩,
    ⟨9502,162,2323760,254091358497366⟩,
    ⟨9521,157,2420252,259662454434542⟩,
    ⟨9620,158,2515831,265354581131012⟩,
    ⟨9631,153,2611797,270873758842333⟩,
    ⟨9712,153,2705647,276453445072038⟩,
    ⟨9731,149,2801662,281991329791345⟩,
    ⟨9809,149,2894446,287512958160701⟩,
    ⟨9821,145,2989709,293003591089995⟩,
    ⟨9827,141,3082800,298419710058371⟩]) sail6_13_M2 (by decide +kernel)
theorem sail6_13_M2blk13 : Coverage 13 6 10000 4094 60000 110 103873147009392745 3082801 3390190 :=
  agree (xs:=[
    ⟨9922,142,3179448,304122026090073⟩,
    ⟨9925,138,3276157,309729390086194⟩,
    ⟨10000,138,3372433,315428566577761⟩,
    ⟨9475,110,3390189,315962445131240⟩]) sail6_13_M2 (by decide +kernel)
theorem sail6_13_M2Plan : ModePlan .u6Mult2 13 6 :=
  assemble sail6_13_M2 (Coverage.join sail6_13_M2blk0 sail6_13_M2blk13)
end Aster71.Swell
end
