import ProximityPrize.SubmissionLower.Numbers99

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 52000
noncomputable section
namespace Koala6980.Height2415
open Koala6971.HeightFactors

theorem stop99_2 (b:ℕ) (lo:1≤b) (hi:b≤17):
    fast99 (b-1) 2 (maxU99 2 b+1) ≤ req99 2 := by
  interval_cases b <;> decide +kernel

theorem ticket99_1_7:Ticket99 1 7:= by
  refine ⟨2,24,852,37967685746855350,902075824,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_8:Ticket99 1 8:= by
  refine ⟨2,25,818,37138256456456950,902023550,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_9:Ticket99 1 9:= by
  refine ⟨2,26,787,36308827166058550,901971276,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_5:Ticket99 2 5:= by
  refine ⟨2,25,818,37739230957511350,902061426,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_6:Ticket99 2 6:= by
  refine ⟨2,26,787,36977138915137270,902013395,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_7:Ticket99 2 7:= by
  refine ⟨2,27,757,36215046872763190,901965365,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_2:Ticket99 3 2:= by
  refine ⟨2,24,852,37936181970419830,902073838,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_3:Ticket99 3 3:= by
  refine ⟨2,25,818,37241427176070070,902030052,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_4:Ticket99 3 4:= by
  refine ⟨2,26,787,36546672381720310,901986266,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_5:Ticket99 3 5:= by
  refine ⟨2,27,757,35851917587370550,901942479,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_4_1:Ticket99 4 1:= by
  refine ⟨2,26,787,36474274402531510,901981703,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_4_2:Ticket99 4 2:= by
  refine ⟨2,27,757,35846856856206070,901942160,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

end Koala6980.Height2415
end
