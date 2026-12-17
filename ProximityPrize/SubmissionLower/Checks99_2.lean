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
  refine ⟨2,25,835,37967685746855350,902115243,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_8:Ticket99 1 8:= by
  refine ⟨2,26,802,37138256456456950,902062664,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_9:Ticket99 1 9:= by
  refine ⟨2,27,773,36308827166058550,902010085,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_5:Ticket99 2 5:= by
  refine ⟨2,25,835,37739230957511350,902100761,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_6:Ticket99 2 6:= by
  refine ⟨2,26,802,36977138915137270,902052450,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_7:Ticket99 2 7:= by
  refine ⟨2,27,773,36215046872763190,902004140,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_2:Ticket99 3 2:= by
  refine ⟨2,25,835,37936181970419830,902113246,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_3:Ticket99 3 3:= by
  refine ⟨2,26,802,37241427176070070,902069204,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_4:Ticket99 3 4:= by
  refine ⟨2,27,773,36546672381720310,902025162,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_5:Ticket99 3 5:= by
  refine ⟨2,28,745,35851917587370550,901981120,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_4_1:Ticket99 4 1:= by
  refine ⟨2,27,773,36474274402531510,902020573,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_4_2:Ticket99 4 2:= by
  refine ⟨2,28,745,35846856856206070,901980800,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

end Koala6980.Height2415
end
