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
theorem sail9_15 : Page .std 15 9 7000 2640 31500 62 65015975692527625 := by
  refine run_page (i:=305) (x:=987771) (xs:=[
    ⟨335,990248⟩,
    ⟨425,1016564⟩,
    ⟨576,1088795⟩,
    ⟨788,1214309⟩,
    ⟨1060,1396411⟩,
    ⟨1392,1679846⟩,
    ⟨1785,2041364⟩,
    ⟨2238,2459118⟩,
    ⟨2751,2932797⟩,
    ⟨3325,3463158⟩,
    ⟨3960,4050109⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_15blk0 : Coverage 15 9 7000 2640 31500 62 65015975692527625 1966065 3889131 :=
  agree (xs:=[
    ⟨6323,82,2515719,65921069187600⟩,
    ⟨6335,77,2707470,67964937419287⟩,
    ⟨6390,76,2870698,69813658022316⟩,
    ⟨6433,75,3010048,71392987743167⟩,
    ⟨6449,73,3131260,72749733729366⟩,
    ⟨6496,73,3244588,74044462325396⟩,
    ⟨6522,72,3353234,75266018763653⟩,
    ⟨6543,71,3452507,76390737432788⟩,
    ⟨6561,70,3547037,77459436395743⟩,
    ⟨6576,69,3636621,78470980682944⟩,
    ⟨6610,69,3723287,79456072903346⟩,
    ⟨6621,68,3806380,80391399040565⟩,
    ⟨6653,68,3889130,81334048573221⟩]) sail9_15 (by decide +kernel)
theorem sail9_15blk13 : Coverage 15 9 7000 2640 31500 62 65015975692527625 3889131 4282345 :=
  agree (xs:=[
    ⟨6661,67,3968012,82222057587096⟩,
    ⟨6690,67,4044107,83087608411676⟩,
    ⟨6718,67,4117579,83929197597295⟩,
    ⟨6722,66,4190395,84744089075306⟩,
    ⟨6748,66,4259637,85534652949344⟩,
    ⟨6660,62,4282344,85779269193914⟩]) sail9_15 (by decide +kernel)
theorem sail9_15Plan : ModePlan .std 15 9 :=
  assemble sail9_15 (Coverage.join sail9_15blk0 sail9_15blk13)
end Aster71.Swell
end
