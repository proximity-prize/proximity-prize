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
theorem sail8_5 : Page .std 5 8 7000 2571 31500 77 35572113620147048 := by
  refine run_page (i:=200) (x:=664910) (xs:=[
    ⟨226,667754⟩,
    ⟨306,695690⟩,
    ⟨440,766855⟩,
    ⟨626,884979⟩,
    ⟨866,1055238⟩,
    ⟨1160,1281331⟩,
    ⟨1507,1564180⟩,
    ⟨1907,1909756⟩,
    ⟨2360,2328636⟩,
    ⟨2867,2797514⟩,
    ⟨3428,3316373⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_5blk0 : Coverage 5 8 7000 2571 31500 77 35572113620147048 655355 2319604 :=
  agree (xs:=[
    ⟨5871,103,1210083,44964280022929⟩,
    ⟨5936,97,1405416,46939252521317⟩,
    ⟨6001,95,1556495,48530864303494⟩,
    ⟨6057,94,1678558,49828064553504⟩,
    ⟨6095,92,1788582,50977870999805⟩,
    ⟨6124,90,1885795,51995236441904⟩,
    ⟨6170,90,1975991,52954814276679⟩,
    ⟨6189,88,2059552,53826840556986⟩,
    ⟨6228,88,2137740,54657724464252⟩,
    ⟨6253,87,2213262,55451474422398⟩,
    ⟨6275,86,2284366,56200453373642⟩,
    ⟨6173,77,2319603,56527655159361⟩]) sail8_5 (by decide +kernel)
theorem sail8_5Plan : ModePlan .std 5 8 :=
  assemble sail8_5 sail8_5blk0
end Aster71.Swell
end
