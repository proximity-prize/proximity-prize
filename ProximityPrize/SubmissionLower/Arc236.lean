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
theorem sail6_19 : Page .std 19 6 7000 3294 31500 77 67196121522004531 := by
  refine run_page (i:=205) (x:=683287) (xs:=[
    ⟨230,685725⟩,
    ⟨307,711457⟩,
    ⟨434,777263⟩,
    ⟨613,888948⟩,
    ⟨843,1049652⟩,
    ⟨1124,1262830⟩,
    ⟨1455,1529550⟩,
    ⟨1838,1853954⟩,
    ⟨2272,2255231⟩,
    ⟨2757,2703741⟩,
    ⟨3294,3200386⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_19blk0 : Coverage 19 6 7000 3294 31500 77 67196121522004531 2490349 4460776 :=
  agree (xs:=[
    ⟨7094,117,2925777,94092336255318⟩,
    ⟨7121,108,3215464,99705007399061⟩,
    ⟨7229,105,3489606,105304893600717⟩,
    ⟨7264,99,3764274,110744650788187⟩,
    ⟨7352,96,4044036,116418647537802⟩,
    ⟨7406,92,4323615,122048820692951⟩,
    ⟨7099,77,4460775,124634846847375⟩]) sail6_19 (by decide +kernel)
theorem sail6_19Plan : ModePlan .std 19 6 :=
  assemble sail6_19 sail6_19blk0
end Aster71.Swell
end
