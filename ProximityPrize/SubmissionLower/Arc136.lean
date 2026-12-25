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
theorem sail8_8 : Page 8 8 5404 1960 16000 60 11800886566575058 := by
  refine run_page (i:=132) (x:=414374) (xs:=[
    ⟨145,415367⟩,
    ⟨183,425672⟩,
    ⟨246,453630⟩,
    ⟨335,502576⟩,
    ⟨449,573502⟩,
    ⟨588,667925⟩,
    ⟨753,787804⟩,
    ⟨943,933032⟩,
    ⟨1158,1103572⟩,
    ⟨1398,1299042⟩,
    ⟨1664,1524439⟩,
    ⟨1955,1778428⟩,
    ⟨2272,2055129⟩,
    ⟨2613,2352791⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_8blk0 : Coverage 8 8 5404 1960 16000 60 11800886566575058 1048568 2724675 :=
  agree (xs:=[
    ⟨4666,75,1602490,17024932383792⟩,
    ⟨4704,71,1788325,17664367892567⟩,
    ⟨4740,69,1932543,18179929731726⟩,
    ⟨4774,68,2049164,18604249919812⟩,
    ⟨4801,67,2150847,18971786487195⟩,
    ⟨4824,66,2244911,19309987677377⟩,
    ⟨4856,66,2330136,19623050736038⟩,
    ⟨4871,65,2406714,19899164152435⟩,
    ⟨4883,64,2477412,20154260047853⟩,
    ⟨4893,63,2544743,20396701925339⟩,
    ⟨4916,63,2608869,20630135033082⟩,
    ⟨4922,62,2668026,20844334233693⟩,
    ⟨4942,62,2724674,21049269539683⟩]) sail8_8 (by decide +kernel)
theorem sail8_8blk13 : Coverage 8 8 5404 1960 16000 60 11800886566575058 2724675 2855041 :=
  agree (xs:=[
    ⟨4962,62,2781322,21255257668086⟩,
    ⟨4980,62,2832304,21442439198109⟩,
    ⟨4972,61,2855040,21525867357865⟩]) sail8_8 (by decide +kernel)
theorem sailPlan8_8 : Plan 8 8 :=
  assemble sail8_8 (Coverage.join sail8_8blk0 sail8_8blk13)
end Aster71.Swell
end
