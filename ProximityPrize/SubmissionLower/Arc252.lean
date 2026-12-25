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
theorem sail7_17 : Page .std 17 7 7000 2864 31500 77 53688457994990885 := by
  refine run_page (i:=231) (x:=762190) (xs:=[
    ⟨256,764420⟩,
    ⟨333,788494⟩,
    ⟨462,852859⟩,
    ⟨642,962356⟩,
    ⟨873,1120294⟩,
    ⟨1156,1330859⟩,
    ⟨1490,1595586⟩,
    ⟨1875,1924119⟩,
    ⟨2312,2328057⟩,
    ⟨2801,2780188⟩,
    ⟨3341,3279551⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_17blk0 : Coverage 17 7 7000 2864 31500 77 53688457994990885 2228207 4095126 :=
  agree (xs:=[
    ⟨6624,102,2542013,68623182454305⟩,
    ⟨6644,97,2710539,70902511168183⟩,
    ⟨6695,95,2862787,73035035411298⟩,
    ⟨6715,92,2995034,74878197738561⟩,
    ⟨6782,92,3123582,76709081787611⟩,
    ⟨6811,90,3250135,78475116454276⟩,
    ⟨6836,88,3374357,80209802567841⟩,
    ⟨6896,88,3494648,81926951564406⟩,
    ⟨6915,86,3615041,83602556584936⟩,
    ⟨6931,84,3734802,85274430987299⟩,
    ⟨6967,83,3856298,86977426527336⟩,
    ⟨7023,83,3975252,88676546700363⟩,
    ⟨7033,81,4095125,90344118806363⟩]) sail7_17 (by decide +kernel)
theorem sail7_17blk13 : Coverage 17 7 7000 2864 31500 77 53688457994990885 4095126 4282345 :=
  agree (xs:=[
    ⟨7039,79,4212069,91980022121530⟩,
    ⟨7022,77,4282344,92960030200350⟩]) sail7_17 (by decide +kernel)
theorem sail7_17Plan : ModePlan .std 17 7 :=
  assemble sail7_17 (Coverage.join sail7_17blk0 sail7_17blk13)
end Aster71.Swell
end
