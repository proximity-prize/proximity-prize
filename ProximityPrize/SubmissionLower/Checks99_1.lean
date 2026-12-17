import ProximityPrize.SubmissionLower.Numbers99

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 52000
noncomputable section
namespace Koala6980.Height2415
open Koala6971.HeightFactors

theorem stop99_1 (b:ℕ) (lo:1≤b) (hi:b≤17):
    fast99 (b-1) 2 (maxU99 1 b+1) ≤ req99 1 := by
  interval_cases b <;> decide +kernel

theorem ticket99_1_1:Ticket99 1 1:= by
  refine ⟨1,18,1097,42944261489245750,902389468,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_2:Ticket99 1 2:= by
  refine ⟨1,19,1039,42114832198847350,902337194,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_3:Ticket99 1 3:= by
  refine ⟨1,20,987,41285402908448950,902284920,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_4:Ticket99 1 4:= by
  refine ⟨1,21,940,40455973618050550,902232646,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_5:Ticket99 1 5:= by
  refine ⟨1,22,897,39626544327652150,902180372,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_6:Ticket99 1 6:= by
  refine ⟨1,23,858,38797115037253750,902128098,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_1:Ticket99 2 1:= by
  refine ⟨1,21,940,40787599127007670,902253546,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_2:Ticket99 2 2:= by
  refine ⟨1,22,897,40025507084633590,902205516,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_3:Ticket99 2 3:= by
  refine ⟨1,23,858,39263415042259510,902157486,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_4:Ticket99 2 4:= by
  refine ⟨1,24,823,38501322999885430,902109456,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_1:Ticket99 3 1:= by
  refine ⟨1,23,858,38630936764769590,902117625,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

end Koala6980.Height2415
end
