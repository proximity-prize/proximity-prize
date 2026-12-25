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
theorem sail9_18 : Page 18 9 4822 1853 13258 27 15302531200593786 := by
  refine run_page (i:=187) (x:=564021) (xs:=[
    ⟨201,564844⟩,
    ⟨240,573473⟩,
    ⟨307,599615⟩,
    ⟨399,649252⟩,
    ⟨518,746898⟩,
    ⟨664,870463⟩,
    ⟨835,1017268⟩,
    ⟨1034,1189327⟩,
    ⟨1259,1384601⟩,
    ⟨1510,1602900⟩,
    ⟨1788,1844986⟩,
    ⟨2092,2109917⟩,
    ⟨2422,2397651⟩,
    ⟨2779,2709031⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_18blk0 : Coverage 18 9 4822 1853 13258 27 15302531200593786 2359278 4458412 :=
  agree (xs:=[
    ⟨4448,55,2882691,16365468375850⟩,
    ⟨4467,52,3112513,16952875097919⟩,
    ⟨4502,51,3293384,17438162742702⟩,
    ⟨4528,50,3449858,17856509812174⟩,
    ⟨4548,49,3591179,18233797187382⟩,
    ⟨4563,48,3720059,18578115796556⟩,
    ⟨4596,48,3840233,18905005014524⟩,
    ⟨4605,47,3954682,19209429685774⟩,
    ⟨4634,47,4062490,19502573232240⟩,
    ⟨4639,46,4168917,19784970105578⟩,
    ⟨4665,46,4267628,20052717295142⟩,
    ⟨4666,45,4365311,20311696763552⟩,
    ⟨4690,45,4458411,20564322011272⟩]) sail9_18 (by decide +kernel)
theorem sail9_18blk13 : Coverage 18 9 4822 1853 13258 27 15302531200593786 4458412 4817881 :=
  agree (xs:=[
    ⟨4713,45,4547631,20808127286880⟩,
    ⟨4710,44,4637846,21046494868953⟩,
    ⟨4731,44,4721118,21272686548828⟩,
    ⟨4725,43,4805160,21496087034858⟩,
    ⟨4701,42,4817880,21528840965338⟩]) sail9_18 (by decide +kernel)
theorem sailPlan9_18 : Plan 18 9 :=
  assemble sail9_18 (Coverage.join sail9_18blk0 sail9_18blk13)
end Aster71.Swell
end
