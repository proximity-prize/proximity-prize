import ProximityPrize.SubmissionLower.Numbers99

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 52000
noncomputable section
namespace Koala6980.Height2415
open Koala6971.HeightFactors

theorem stop99_4 (b:ℕ) (lo:1≤b) (hi:b≤17):
    fast99 (b-1) 2 (maxU99 4 b+1) ≤ req99 4 := by
  interval_cases b <;> decide +kernel

theorem ticket99_1_12:Ticket99 1 12:= by
  refine ⟨4,30,714,33820539294863350,901852348,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_2_10:Ticket99 2 10:= by
  refine ⟨4,30,714,33928770745640950,901859209,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_7:Ticket99 3 7:= by
  refine ⟨4,29,739,34462407998671030,901893037,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_3_8:Ticket99 3 8:= by
  refine ⟨4,30,714,33767653204321270,901848995,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_4_5:Ticket99 4 5:= by
  refine ⟨4,30,714,33964604217229750,901861480,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

theorem ticket99_5_2:Ticket99 5 2:= by
  refine ⟨4,30,714,33757532578250502,901848354,by decide +kernel,?_⟩
  intro B lo hi
  interval_cases B <;> decide +kernel

end Koala6980.Height2415
end
