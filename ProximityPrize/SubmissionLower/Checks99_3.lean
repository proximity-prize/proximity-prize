import ProximityPrize.SubmissionLower.Numbers99

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 52000
noncomputable section
namespace Koala6980.Height2415
open Koala6971.HeightFactors

theorem stop99_3 (b:ℕ) (lo:1≤b) (hi:b≤17):
    fast99 (b-1) 2 (maxU99 3 b+1) ≤ req99 3 := by
  interval_cases b <;> decide +kernel

theorem ticket99_1_10:Ticket99 1 10:= by
  refine ⟨3,28,743,35479397875660150,901919001,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_1_11:Ticket99 1 11:= by
  refine ⟨3,29,717,34649968585261750,901866727,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_8:Ticket99 2 8:= by
  refine ⟨3,28,743,35452954830389110,901917335,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_9:Ticket99 2 9:= by
  refine ⟨3,29,717,34690862788015030,901869305,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_6:Ticket99 3 6:= by
  refine ⟨3,28,743,35157162793020790,901898693,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_4_3:Ticket99 4 3:= by
  refine ⟨3,28,743,35219439309880630,901902618,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_4_4:Ticket99 4 4:= by
  refine ⟨3,29,717,34592021763555190,901863075,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_5_1:Ticket99 5 1:= by
  refine ⟨3,29,717,34317612950184566,901845781,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

end Koala6980.Height2415
end
