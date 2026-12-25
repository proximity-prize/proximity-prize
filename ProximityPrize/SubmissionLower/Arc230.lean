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
theorem sail6_14_M2 : Page .u6Mult2 14 6 10000 4178 60000 110 114933151709433452 := by
  refine run_page (i:=278) (x:=924692) (xs:=[
    ⟨292,925312⟩,
    ⟨337,933932⟩,
    ⟨412,961242⟩,
    ⟨517,1012653⟩,
    ⟨652,1090033⟩,
    ⟨816,1193985⟩,
    ⟨1011,1327242⟩,
    ⟨1235,1489922⟩,
    ⟨1490,1684627⟩,
    ⟨1774,1910507⟩,
    ⟨2089,2169350⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 6≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_14_M2blk0 : Coverage 14 6 10000 4178 60000 110 114933151709433452 1834994 3541834 :=
  agree (xs:=[
    ⟨9427,174,2085447,250610540059593⟩,
    ⟨9500,169,2224797,259124052800141⟩,
    ⟨9557,164,2355291,267080443810798⟩,
    ⟨9601,159,2479442,274660476078462⟩,
    ⟨9692,158,2597455,282048251600255⟩,
    ⟨9751,155,2715800,289325478409047⟩,
    ⟨9773,150,2833292,296487595597626⟩,
    ⟨9803,146,2948092,303538113360313⟩,
    ⟨9918,147,3066498,310961419592159⟩,
    ⟨9944,143,3185210,318213704462201⟩,
    ⟨9963,139,3301785,325370015041350⟩,
    ⟨10076,140,3421030,332855494741830⟩,
    ⟨10091,136,3541833,340235062627194⟩]) sail6_14_M2 (by decide +kernel)
theorem sail6_14_M2blk13 : Coverage 14 6 10000 4178 60000 110 114933151709433452 3541834 3568621 :=
  agree (xs:=[
    ⟨9585,110,3568620,341378053946678⟩]) sail6_14_M2 (by decide +kernel)
theorem sail6_14_M2Plan : ModePlan .u6Mult2 14 6 :=
  assemble sail6_14_M2 (Coverage.join sail6_14_M2blk0 sail6_14_M2blk13)
end Aster71.Swell
end
