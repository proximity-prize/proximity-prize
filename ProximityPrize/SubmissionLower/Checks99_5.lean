import ProximityPrize.SubmissionLower.Numbers99

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 52000
noncomputable section
namespace Koala6980.Height2415
open Koala6971.HeightFactors

theorem stop99_5 (b:ℕ) (lo:1≤b) (hi:b≤17):
    fast99 (b-1) 2 (maxU99 5 b+1) ≤ req99 5 := by
  interval_cases b <;> decide +kernel

theorem ticket99_1_13:Ticket99 1 13:= by
  refine ⟨5,31,682,32991110004464950,901762179,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_11:Ticket99 2 11:= by
  refine ⟨5,31,682,33166678703266870,901773244,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_9:Ticket99 3 9:= by
  refine ⟨5,31,682,33072898409971510,901767334,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_4_6:Ticket99 4 6:= by
  refine ⟨5,30,705,33337186670904310,901783990,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_4_7:Ticket99 4 7:= by
  refine ⟨5,31,682,32709769124578870,901744448,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_5_3:Ticket99 5 3:= by
  refine ⟨5,31,682,33197452206316438,901775184,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_5_4:Ticket99 5 4:= by
  refine ⟨5,31,682,32637371834382374,901739885,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

end Koala6980.Height2415
end
