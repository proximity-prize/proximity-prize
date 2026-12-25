import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 46000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical

theorem sail8_19 : Page 19 8 5404 2310 16000 60 29325885570466277 := by
  refine run_page (i:=238) (x:=756023) (xs:=[
    ⟨243,756116⟩,
    ⟨257,757325⟩,
    ⟨279,761463⟩,
    ⟨311,770938⟩,
    ⟨352,787037⟩,
    ⟨402,810552⟩,
    ⟨461,841906⟩,
    ⟨530,881982⟩,
    ⟨607,929868⟩,
    ⟨693,986388⟩,
    ⟨789,1052519⟩,
    ⟨893,1127141⟩,
    ⟨1007,1211905⟩,
    ⟨1130,1306278⟩,
    ⟨1262,1410371⟩,
    ⟨1403,1539857⟩,
    ⟨1553,1679496⟩,
    ⟨1712,1827616⟩,
    ⟨1880,1984202⟩,
    ⟨2057,2149242⟩,
    ⟨2244,2323661⟩,
    ⟨2439,2505585⟩,
    ⟨2644,2696875⟩,
    ⟨2858,2896594⟩,
    ⟨3080,3103805⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail8_19blk0 : Coverage 19 8 5404 2310 16000 60 29325885570466277 2490349 4759359 :=
  agree (xs:=[
    ⟨5157,71,2929693,30586052093765⟩,
    ⟨5197,68,3162562,31863007855524⟩,
    ⟨5220,65,3370644,33006438197448⟩,
    ⟨5273,64,3568710,34125544665859⟩,
    ⟨5301,62,3762804,35202294074526⟩,
    ⟨5346,61,3953757,36278300679771⟩,
    ⟨5388,60,4142196,37341395388553⟩,
    ⟨5447,60,4314768,38337896508980⟩,
    ⟨5498,60,4463939,39211185326531⟩,
    ⟨5540,60,4586786,39935790453455⟩,
    ⟨5573,60,4683309,40508480364539⟩,
    ⟨5599,60,4759358,40961729794432⟩]) sail8_19 (by decide +kernel)

theorem sail8_19blk12 : Coverage 19 8 5404 2310 16000 60 29325885570466277 4759359 4817368 :=
  agree (xs:=[
    ⟨5618,60,4814931,41296045810616⟩,
    ⟨5619,60,4817367,41313720005582⟩]) sail8_19 (by decide +kernel)

theorem sailPlan8_19 : Plan 19 8 :=
  assemble sail8_19 (Coverage.join sail8_19blk0 sail8_19blk12)

end Aster71.Swell
end
