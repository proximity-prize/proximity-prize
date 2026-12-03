import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases5
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases6
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases8
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases13

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix
theorem choose5 (j : Fin 56)
    (allowed : UniformAllowed 5 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
      w≤(if 3=0 then threshold j else 5*128639-1) ∧
      ∃ c : NearCase 5 l u w, c.uniform := by
  fin_cases j
  · exact ⟨1,1,643194,by decide,by decide,by decide,NearSavedHigherHelperCases7.data,NearSavedHigherHelperCases7.uniform_checked⟩
  · exact ⟨2,3,643194,by decide,by decide,by decide,NearSavedHigherHelperCases8.data,NearSavedHigherHelperCases8.uniform_checked⟩
  · exact ⟨2,3,643194,by decide,by decide,by decide,NearSavedHigherHelperCases8.data,NearSavedHigherHelperCases8.uniform_checked⟩
  · exact ⟨4,8,643194,by decide,by decide,by decide,NearSavedHigherHelperCases9.data,NearSavedHigherHelperCases9.uniform_checked⟩
  · exact ⟨4,8,643194,by decide,by decide,by decide,NearSavedHigherHelperCases9.data,NearSavedHigherHelperCases9.uniform_checked⟩
  · exact ⟨4,8,643194,by decide,by decide,by decide,NearSavedHigherHelperCases9.data,NearSavedHigherHelperCases9.uniform_checked⟩
  · exact ⟨4,8,643194,by decide,by decide,by decide,NearSavedHigherHelperCases9.data,NearSavedHigherHelperCases9.uniform_checked⟩
  · exact ⟨4,8,643194,by decide,by decide,by decide,NearSavedHigherHelperCases9.data,NearSavedHigherHelperCases9.uniform_checked⟩
  · exact ⟨9,15,643194,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨9,15,643194,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨9,15,643194,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨9,15,643194,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨9,15,643194,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨9,15,643194,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨9,15,643194,by decide,by decide,by decide,NearSavedHigherHelperCases10.data,NearSavedHigherHelperCases10.uniform_checked⟩
  · exact ⟨16,25,643194,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643194,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643194,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643194,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643194,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643194,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643194,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643194,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643194,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
  · exact ⟨16,25,643194,by decide,by decide,by decide,NearSavedHigherHelperCases11.data,NearSavedHigherHelperCases11.uniform_checked⟩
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
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
  · exact ⟨41,56,643194,by decide,by decide,by decide,NearSavedRepricedHelperCases2.data,NearSavedRepricedHelperCases2.uniform_checked⟩
end Lower6960.EarlyJoinBridgePrefix