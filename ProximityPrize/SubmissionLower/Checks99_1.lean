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
  refine ⟨1,18,1119,42944261489245750,902430717,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_2:Ticket99 1 2:= by
  refine ⟨1,19,1060,42114832198847350,902378138,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_3:Ticket99 1 3:= by
  refine ⟨1,20,1007,41285402908448950,902325559,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_4:Ticket99 1 4:= by
  refine ⟨1,22,916,40455973618050550,902272980,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_5:Ticket99 1 5:= by
  refine ⟨1,23,876,39626544327652150,902220401,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_6:Ticket99 1 6:= by
  refine ⟨1,24,840,38797115037253750,902167822,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_1:Ticket99 2 1:= by
  refine ⟨1,21,959,40787599127007670,902294002,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_2:Ticket99 2 2:= by
  refine ⟨1,22,916,40025507084633590,902245692,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_3:Ticket99 2 3:= by
  refine ⟨1,23,876,39263415042259510,902197381,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_4:Ticket99 2 4:= by
  refine ⟨1,24,840,38501322999885430,902149071,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_1:Ticket99 3 1:= by
  refine ⟨1,24,840,38630936764769590,902157287,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

end Koala6980.Height2415
end
