import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescuePlans10
import ProximityPrize.SubmissionLower.CP_EarlyJoinCases7
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescuePlans7
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMainPlans8_1f4c98421aa2a161
import ProximityPrize.SubmissionLower.CP_EarlyJoinMainPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinNormalCatalogue
set_option Elab.async false

-- merge9 module CP_EarlyJoinCases6
section Merged_CP_EarlyJoinCases6

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases11
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4548,65,1065,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases11.plan Lower6960.EarlyJoinRescueData.HigherHelperCases11.plan Lower6960.EarlyJoinRescueData.HigherHelperCases11.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 5 16 25 643299 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases11.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases11.price, Lower6960.EarlyJoinMainCases.HigherHelperCases11.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases11.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases11.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases11.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases11.price, Lower6960.EarlyJoinRescueData.HigherHelperCases11.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases11.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 213186646343059635 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases11

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases12
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4801,96,764,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases12.plan Lower6960.EarlyJoinRescueData.HigherHelperCases12.plan Lower6960.EarlyJoinRescueData.HigherHelperCases12.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 6 1 1 771959 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases12.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases12.price, Lower6960.EarlyJoinMainCases.HigherHelperCases12.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases12.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases12.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases12.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases12.price, Lower6960.EarlyJoinRescueData.HigherHelperCases12.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases12.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 185842301116208453 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases12

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases13
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4861,68,784,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases13.plan Lower6960.EarlyJoinRescueData.HigherHelperCases13.plan Lower6960.EarlyJoinRescueData.HigherHelperCases13.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 6 2 3 771959 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases13.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases13.price, Lower6960.EarlyJoinMainCases.HigherHelperCases13.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases13.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases13.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases13.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases13.price, Lower6960.EarlyJoinRescueData.HigherHelperCases13.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases13.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 187069054640877120 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases13

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases14
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4816,64,800,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases14.plan Lower6960.EarlyJoinRescueData.HigherHelperCases14.plan Lower6960.EarlyJoinRescueData.HigherHelperCases14.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 6 4 8 771959 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases14.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases14.price, Lower6960.EarlyJoinMainCases.HigherHelperCases14.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases14.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases14.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases14.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases14.price, Lower6960.EarlyJoinRescueData.HigherHelperCases14.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases14.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 193364664767197250 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases14

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases15
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4572,57,811,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases15.plan Lower6960.EarlyJoinRescueData.HigherHelperCases15.plan Lower6960.EarlyJoinRescueData.HigherHelperCases15.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 6 9 15 771959 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases15.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases15.price, Lower6960.EarlyJoinMainCases.HigherHelperCases15.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases15.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases15.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases15.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases15.price, Lower6960.EarlyJoinRescueData.HigherHelperCases15.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases15.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 195371565966363491 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases15

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases16
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4429,57,795,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases16.plan Lower6960.EarlyJoinRescueData.HigherHelperCases16.plan Lower6960.EarlyJoinRescueData.HigherHelperCases16.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 6 16 25 771959 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases16.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases16.price, Lower6960.EarlyJoinMainCases.HigherHelperCases16.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases16.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases16.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases16.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases16.price, Lower6960.EarlyJoinRescueData.HigherHelperCases16.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases16.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 208413997907864361 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases16

namespace Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases17
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4590,93,540,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.HigherHelperCases17.plan Lower6960.EarlyJoinRescueData.HigherHelperCases17.plan Lower6960.EarlyJoinRescueData.HigherHelperCases17.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 7 1 1 900619 :=
  ⟨Lower6960.EarlyJoinMainCases.HigherHelperCases17.plan, Lower6960.EarlyJoinMainCases.HigherHelperCases17.price, Lower6960.EarlyJoinMainCases.HigherHelperCases17.valid, Lower6960.EarlyJoinMainCases.HigherHelperCases17.priced, Lower6960.EarlyJoinMainCases.HigherHelperCases17.sources,
   Lower6960.EarlyJoinRescueData.HigherHelperCases17.plan, Lower6960.EarlyJoinRescueData.HigherHelperCases17.price, Lower6960.EarlyJoinRescueData.HigherHelperCases17.sources, Lower6960.EarlyJoinRescueData.HigherHelperCases17.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 176163860510718338 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedHigherHelperCases17

end Merged_CP_EarlyJoinCases6

-- merge9 module CP_EarlyJoinChoose5
section Merged_CP_EarlyJoinChoose5

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix
theorem choose5 (j : Fin 56)
    (allowed : UniformAllowed 5 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
      w≤(if 3=0 then threshold j else 5*128660-1) ∧
      ∃ c : NearCase 5 l u w, c.uniform := by
  fin_cases j
  · exact ⟨1,1,643299,by decide,by decide,by decide,NearSavedHigherHelperCases7.data,NearSavedHigherHelperCases7.uniform_checked⟩
  · exact ⟨2,3,643299,by decide,by decide,by decide,NearSavedHigherHelperCases8.data,NearSavedHigherHelperCases8.uniform_checked⟩
  · exact ⟨2,3,643299,by decide,by decide,by decide,NearSavedHigherHelperCases8.data,NearSavedHigherHelperCases8.uniform_checked⟩
  · exact ⟨4,8,643299,by decide,by decide,by decide,NearSavedHigherHelperCases9.data,NearSavedHigherHelperCases9.uniform_checked⟩
  · exact ⟨4,8,643299,by decide,by decide,by decide,NearSavedHigherHelperCases9.data,NearSavedHigherHelperCases9.uniform_checked⟩
  · exact ⟨4,8,643299,by decide,by decide,by decide,NearSavedHigherHelperCases9.data,NearSavedHigherHelperCases9.uniform_checked⟩
  · exact ⟨4,8,643299,by decide,by decide,by decide,NearSavedHigherHelperCases9.data,NearSavedHigherHelperCases9.uniform_checked⟩
  · exact ⟨4,8,643299,by decide,by decide,by decide,NearSavedHigherHelperCases9.data,NearSavedHigherHelperCases9.uniform_checked⟩
  · exact ⟨9,15,643299,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨9,15,643299,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨9,15,643299,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨9,15,643299,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨9,15,643299,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨9,15,643299,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨9,15,643299,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨16,25,643299,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643299,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643299,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643299,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643299,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643299,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643299,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643299,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643299,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643299,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact False.elim ((by decide : ¬ UniformAllowed 5 26) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 27) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 28) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 29) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 30) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 31) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 32) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 33) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 34) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 35) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 36) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 37) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 38) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 39) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 5 40) allowed)
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643299,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
end Lower6960.EarlyJoinPrefix
end Merged_CP_EarlyJoinChoose5

-- merge9 module CP_EarlyJoinChoose6
section Merged_CP_EarlyJoinChoose6

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix
theorem choose6 (j : Fin 56)
    (allowed : UniformAllowed 6 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
      w≤(if 4=0 then threshold j else 6*128660-1) ∧
      ∃ c : NearCase 6 l u w, c.uniform := by
  fin_cases j
  · exact ⟨1,1,771959,by decide,by decide,by decide,NearSavedHigherHelperCases12.data,NearSavedHigherHelperCases12.uniform_checked⟩
  · exact ⟨2,3,771959,by decide,by decide,by decide,NearSavedHigherHelperCases13.data,NearSavedHigherHelperCases13.uniform_checked⟩
  · exact ⟨2,3,771959,by decide,by decide,by decide,NearSavedHigherHelperCases13.data,NearSavedHigherHelperCases13.uniform_checked⟩
  · exact ⟨4,8,771959,by decide,by decide,by decide,NearSavedHigherHelperCases14.data,NearSavedHigherHelperCases14.uniform_checked⟩
  · exact ⟨4,8,771959,by decide,by decide,by decide,NearSavedHigherHelperCases14.data,NearSavedHigherHelperCases14.uniform_checked⟩
  · exact ⟨4,8,771959,by decide,by decide,by decide,NearSavedHigherHelperCases14.data,NearSavedHigherHelperCases14.uniform_checked⟩
  · exact ⟨4,8,771959,by decide,by decide,by decide,NearSavedHigherHelperCases14.data,NearSavedHigherHelperCases14.uniform_checked⟩
  · exact ⟨4,8,771959,by decide,by decide,by decide,NearSavedHigherHelperCases14.data,NearSavedHigherHelperCases14.uniform_checked⟩
  · exact ⟨9,15,771959,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨9,15,771959,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨9,15,771959,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨9,15,771959,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨9,15,771959,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨9,15,771959,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨9,15,771959,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨16,25,771959,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771959,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771959,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771959,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771959,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771959,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771959,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771959,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771959,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771959,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771959,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
end Lower6960.EarlyJoinPrefix
end Merged_CP_EarlyJoinChoose6

-- merge9 module CP_EarlyJoinChoose7
section Merged_CP_EarlyJoinChoose7

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix
theorem choose7 (j : Fin 56)
    (allowed : UniformAllowed 7 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
      w≤(if 5=0 then threshold j else 7*128660-1) ∧
      ∃ c : NearCase 7 l u w, c.uniform := by
  fin_cases j
  · exact ⟨1,1,900619,by decide,by decide,by decide,NearSavedHigherHelperCases17.data,NearSavedHigherHelperCases17.uniform_checked⟩
  · exact ⟨2,3,900619,by decide,by decide,by decide,NearSavedHigherHelperCases18.data,NearSavedHigherHelperCases18.uniform_checked⟩
  · exact ⟨2,3,900619,by decide,by decide,by decide,NearSavedHigherHelperCases18.data,NearSavedHigherHelperCases18.uniform_checked⟩
  · exact ⟨4,8,900619,by decide,by decide,by decide,NearSavedHigherHelperCases19.data,NearSavedHigherHelperCases19.uniform_checked⟩
  · exact ⟨4,8,900619,by decide,by decide,by decide,NearSavedHigherHelperCases19.data,NearSavedHigherHelperCases19.uniform_checked⟩
  · exact ⟨4,8,900619,by decide,by decide,by decide,NearSavedHigherHelperCases19.data,NearSavedHigherHelperCases19.uniform_checked⟩
  · exact ⟨4,8,900619,by decide,by decide,by decide,NearSavedHigherHelperCases19.data,NearSavedHigherHelperCases19.uniform_checked⟩
  · exact ⟨4,8,900619,by decide,by decide,by decide,NearSavedHigherHelperCases19.data,NearSavedHigherHelperCases19.uniform_checked⟩
  · exact ⟨9,15,900619,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨9,15,900619,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨9,15,900619,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨9,15,900619,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨9,15,900619,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨9,15,900619,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨9,15,900619,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨16,25,900619,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900619,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900619,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900619,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900619,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900619,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900619,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900619,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900619,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900619,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900619,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900619,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
end Lower6960.EarlyJoinPrefix
end Merged_CP_EarlyJoinChoose7

-- merge9 module CP_EarlyJoinRouter
section Merged_CP_EarlyJoinRouter

set_option Elab.async false

section Z6969Source0830
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

namespace Lower6960.EarlyJoinPrefix
noncomputable section

open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family)
open EarlyJoinRescue (graphShape)
open Research6969 Research6966
open Research6969.EarlyJoinNormalPacket (Pair)
open Research6969.EarlyJoinNormalPacket.NormalCatalogue (mainBook rescueBook savedMainGrade savedRescueGrade)

abbrev NormalSeed := Research6969.EarlyJoinNormalPacket.NormalCatalogue.seed
abbrev NormalFloor := Research6969.EarlyJoinNormalPacket.NormalCatalogue.floor

inductive Outcome {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) : Type where
  | ordinary : Packet F Crt nearFee nearOrd nearSeed nearGrade nearWidth → Outcome F Crt
  | quadratic19 : Packet F Crt 232201558310417675 124136401111740 1817642895608 336 4851 → Outcome F Crt
  | cubicWide : Packet F Crt 231602982207139770 120708380414700 1818807159480 336 4150 → Outcome F Crt
  | quinticMid : Packet F Crt 230402722902653278 121629787325460 1818493958952 336 4321 → Outcome F Crt
  | normal (i : Fin 18) (G : Jet) (prime : Prime G) (slope : G.natDegree=1)
      (degree : 2≤jetDegree G) (caps : RowCaps G (graphShape 2 (NormalSeed i)))
      (seedExact : seedDegree G=NormalSeed i)
      (packet : Pair F Crt G (mainBook i) (rescueBook i))
      (mainGrade : packet.mainGrade=savedMainGrade i) (rescueGrade : packet.rescueGrade=savedRescueGrade i) : Outcome F Crt

private def into56 (i : Fin 18) : Fin 56 := ⟨i.val,i.isLt.trans (by decide)⟩
private theorem floor_dom (i : Fin 18) : NormalFloor i≤threshold (into56 i) := by
  fin_cases i <;> decide +kernel

/-- The outer helper's actual degree, seed interval, and physical weight
choose between the native light/ordinary, early, and normal packets. -/
theorem route_using
    (choose : ∀ (a : Fin 6) (j : Fin 56), UniformAllowed (a.val+2) (seed j) →
      ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
        w≤(if a.val=0 then threshold j else (a.val+2)*128660-1) ∧
        ∃ c : NearCase (a.val+2) l u w, c.uniform)
    {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    Nonempty (Outcome F Crt) := by
  obtain ⟨R, unit | ⟨phys, common, slope, jd, jmax, sd, smax, jbound, floor⟩⟩ :=
    EarlyJoinOuter.split F Crt lo hi noPole residues
  · obtain ⟨P⟩:=EarlyJoinOuter.ordinary R hi noPole residues (Or.inl unit)
    exact ⟨.ordinary P⟩
  let G := R.out.exception
  have prime : Prime G := Stock6971Transfer.prime_of_irred common.1
  by_cases affine : jetDegree G=1
  · obtain ⟨P⟩:=EarlyJoinOuter.ordinary R hi noPole residues (Or.inr ⟨prime,slope,affine,smax⟩)
    exact ⟨.ordinary P⟩
  change 1≤jetDegree G at jd
  change jetDegree G≤7 at jmax
  change 1≤seedDegree G at sd
  have nonlin : 2≤jetDegree G := by omega
  have sm : seedDegree G≤56 := jbound nonlin
  let a : Fin 6 := ⟨jetDegree G-2,by omega⟩
  let j : Fin 56 := ⟨seedDegree G-1,by omega⟩
  have ae : a.val+2=jetDegree G := by dsimp [a]; omega
  have se : seed j=seedDegree G := by dsimp [seed,j]; omega
  let W := RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw
  have high : jetDegree G=2 → threshold j≤W → Nonempty (Outcome F Crt) := by
    intro quad enough
    by_cases sm18 : seedDegree G≤18
    · let i : Fin 18 := ⟨seedDegree G-1,by omega⟩
      have ise : NormalSeed i=seedDegree G := by dsimp [NormalSeed,i]; omega
      have ie : into56 i=j := Fin.ext rfl
      have physical := (floor_dom i).trans (ie.symm ▸ enough)
      have shape : RowCaps G (graphShape 2 (NormalSeed i)) := by
        intro s k hn
        have h : G.coeff s≠0 := fun eq=>hn (by simp [eq])
        exact ⟨(K1_14_2_2_2_1.jetDegree_le G 2).mp quad.le s k hn,
          (le_natDegree_of_ne_zero h).trans slope.le,
          (K1_14_2_2_2_1.seedDegree_le G _).mp ise.ge s k⟩
      obtain ⟨P,mr,rr⟩ := EarlyJoinNormalPacket.NormalCatalogue.packet_with_grades
        F Crt i lo hi noPole residues phys prime slope common.2.2.1 shape common
        quad.ge ise.le physical
      exact ⟨.normal i G prime slope quad.ge shape ise.symm P mr rr⟩
    by_cases seed19 : seedDegree G=19
    · have j19 : j=(18:Fin 56) := by apply Fin.ext; dsimp [j]; omega
      have physical : 307353≤W := by rw [j19] at enough; exact enough
      obtain ⟨P⟩ := NearSavedQuadraticSingletons0.data.run F Crt lo hi noPole residues
        phys common slope quad (by decide) seed19.ge seed19.le physical
      rw [NearSavedQuadraticSingletons0.fee_exact] at P
      exact ⟨.quadratic19 P⟩
    have allowed : UniformAllowed (a.val+2) (seed j) := by
      rw [ae,se,quad]
      unfold UniformAllowed
      omega
    obtain ⟨l,h,w,lower,upper,physfit,c,pay⟩ := choose a j allowed
    have first : a.val=0 := by omega
    have physical : w≤W := (by simpa only [if_pos first] using physfit : w≤threshold j).trans enough
    obtain ⟨P⟩ := c.run F Crt lo hi noPole residues phys common slope ae.symm
      (by omega) (se ▸ lower) (se ▸ upper) physical
    obtain ⟨Q⟩ := P.reprice pay.1 pay.2.1 pay.2.2
    exact ⟨.ordinary Q⟩
  by_cases quad : jetDegree G=2
  · by_cases low : W<threshold j
    · obtain ⟨P⟩ := light_packet F Crt lo hi noPole residues phys common slope quad j sd se.ge low
      exact ⟨.ordinary P⟩
    · exact high quad (Nat.le_of_not_gt low)
  by_cases cubic : jetDegree G=3 ∧ 41≤seedDegree G
  · have fw : 385979≤W := by have t:=floor; change jetDegree G*128660-1≤W at t; rwa [cubic.1] at t
    obtain ⟨P⟩ := NearSavedRepricedHelperCases0.data.run F Crt lo hi noPole residues phys common slope
      cubic.1 (by decide) cubic.2 sm fw
    rw [NearSavedRepricedHelperCases0.fee_exact] at P
    exact ⟨.cubicWide P⟩
  by_cases quintic : jetDegree G=5 ∧ 26≤seedDegree G ∧ seedDegree G≤40
  · have fw : 643299≤W := by have t:=floor; change jetDegree G*128660-1≤W at t; rwa [quintic.1] at t
    obtain ⟨P⟩ := NearSavedRepricedHelperCases1.data.run F Crt lo hi noPole residues phys common slope
      quintic.1 (by decide) quintic.2.1 quintic.2.2 fw
    rw [NearSavedRepricedHelperCases1.fee_exact] at P
    exact ⟨.quinticMid P⟩
  have allowed : UniformAllowed (a.val+2) (seed j) := by
    rw [ae,se]
    unfold UniformAllowed
    omega
  obtain ⟨l,h,w,lower,upper,physfit,c,pay⟩ := choose a j allowed
  have nz : a.val≠0 := by omega
  have physical : w≤W := by
    simp only [if_neg nz,ae] at physfit
    exact physfit.trans floor
  obtain ⟨P⟩ := c.run F Crt lo hi noPole residues phys common slope ae.symm
    (by omega) (se ▸ lower) (se ▸ upper) physical
  obtain ⟨Q⟩ := P.reprice pay.1 pay.2.1 pay.2.2
  exact ⟨.ordinary Q⟩

theorem route
    {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    Nonempty (Outcome F Crt) := by
  refine route_using ?_ F Crt lo hi noPole residues
  intro a j allowed
  fin_cases a
  · exact choose2 j allowed
  · exact choose3 j allowed
  · exact choose4 j allowed
  · exact choose5 j allowed
  · exact choose6 j allowed
  · exact choose7 j allowed

end
end Lower6960.EarlyJoinPrefix
end Z6969Source0830

end Merged_CP_EarlyJoinRouter

-- merge9 module CP_EarlyJoinNormalReduce
section Merged_CP_EarlyJoinNormalReduce

set_option Elab.async false

section Z6969Source0829
set_option autoImplicit true
namespace Research6969.EarlyJoinNormalPacket.NormalCatalogue
noncomputable section

open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14 (Equation)
open K1_14_3 (ProjectedProduct SeedField)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960 Research6966
open Mid6971RescueGeometry (Model Family word)
open scoped Classical
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem small_bill (i : Fin 18) :
    ∀ j k : Fin 22, j.val+k.val ≤21 →
      JointLedger.Pass (mainBook i) (rescueBook i)
        (Checkpoint.MidJoinStockWords.Rates.seedWeight 133482 (seed i)) (Checkpoint.MidJoinStockWords.Rates.ordWeight 133482 1) 274779277239088019 j.val k.val := by
  fin_cases i
  · intro j k sum
    have jfit : j.val < 22 := j.isLt.trans_le (by decide)
    have kfit : k.val < 22 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill1 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 23 := j.isLt.trans_le (by decide)
    have kfit : k.val < 23 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill2 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 24 := j.isLt.trans_le (by decide)
    have kfit : k.val < 24 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill3 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 24 := j.isLt.trans_le (by decide)
    have kfit : k.val < 24 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill4 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 25 := j.isLt.trans_le (by decide)
    have kfit : k.val < 25 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill5 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 26 := j.isLt.trans_le (by decide)
    have kfit : k.val < 26 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill6 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 26 := j.isLt.trans_le (by decide)
    have kfit : k.val < 26 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill7 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 27 := j.isLt.trans_le (by decide)
    have kfit : k.val < 27 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill8 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 28 := j.isLt.trans_le (by decide)
    have kfit : k.val < 28 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill9 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 28 := j.isLt.trans_le (by decide)
    have kfit : k.val < 28 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill10 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 29 := j.isLt.trans_le (by decide)
    have kfit : k.val < 29 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill11 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 29 := j.isLt.trans_le (by decide)
    have kfit : k.val < 29 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill12 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 30 := j.isLt.trans_le (by decide)
    have kfit : k.val < 30 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill13 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 31 := j.isLt.trans_le (by decide)
    have kfit : k.val < 31 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill14 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 31 := j.isLt.trans_le (by decide)
    have kfit : k.val < 31 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill15 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 32 := j.isLt.trans_le (by decide)
    have kfit : k.val < 32 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill16 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 32 := j.isLt.trans_le (by decide)
    have kfit : k.val < 32 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill17 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 33 := j.isLt.trans_le (by decide)
    have kfit : k.val < 33 := k.isLt.trans_le (by decide)
    exact EarlyJoinExtendedBills.bill18 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))

theorem reduce {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet}
    (i : Fin 18) (P : Pair F Crt G (mainBook i) (rescueBook i))
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (prime : Prime G) (slope : G.natDegree = 1) (degree : 2 ≤ jetDegree G)
    (caps : RowCaps G (EarlyJoinRescue.graphShape 2 (seed i))) :
    Γ.card≤274779277239088019 ∨ ∃ (f : Equation) (H : Pade.Row SeedField),
      ProjectedProduct (P.main∪P.rescue) f ∧ 22≤f.natDegree ∧ H.primitive ∧
      H.graphDegree≤Checkpoint.EarlyJoinSpread.maxGraph (Checkpoint.EarlyJoinSpread.band f.natDegree) ∧
      Pade.Controls (H.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets (P.main∪P.rescue))
        (Checkpoint.EarlyJoinSpread.content (Checkpoint.EarlyJoinSpread.band f.natDegree)) := by
  have equal : jetDegree G = 2 := Nat.le_antisymm
    ((K1_14_2_2_2_1.jetDegree_le G 2).mpr fun j k hn => (caps j k hn).1) degree
  have width (j k : ℕ) : ((G.coeff j).coeff k).totalDegree ≤ seed i := by
    by_cases zero : (G.coeff j).coeff k = 0
    · simp [zero]
    · exact (caps j k zero).2.2
  have phys : 131071+M.overhead ≤ (133482 : ℤ) := by omega
  have msmall : 41*(mainBook i).seedMass < K1.p := by fin_cases i <;> decide +kernel
  have rsmall : 41*(rescueBook i).seedMass < K1.p := by fin_cases i <;> decide +kernel
  have table : ∀ j k : Fin 22, j.val+k.val ≤ 21 →
      JointLedger.Pass (mainBook i) (rescueBook i) (Checkpoint.MidJoinStockWords.Rates.seedWeight 133482 (seed i))
      (Checkpoint.MidJoinStockWords.Rates.ordWeight 133482 (jetDegree G-1)) 274779277239088019 j.val k.val := by
    simpa only [equal, show 2-1=1 by decide] using small_bill i
  exact P.reduce lo (hi.trans (by decide)) prime slope degree (Nat.succ_pos i.val) width
    (by decide : 0<133482) phys (by decide) (by decide) msmall rsmall table



end
end Research6969.EarlyJoinNormalPacket.NormalCatalogue
end Z6969Source0829

end Merged_CP_EarlyJoinNormalReduce
