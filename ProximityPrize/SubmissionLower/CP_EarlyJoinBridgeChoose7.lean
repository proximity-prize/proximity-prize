import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases6
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases7
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases9

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix
theorem choose7 (j : Fin 56)
    (allowed : UniformAllowed 7 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
      w≤(if 5=0 then threshold j else 7*128639-1) ∧
      ∃ c : NearCase 7 l u w, c.uniform := by
  fin_cases j
  · exact ⟨1,1,900472,by decide,by decide,by decide,NearSavedHigherHelperCases17.data,NearSavedHigherHelperCases17.uniform_checked⟩
  · exact ⟨2,3,900472,by decide,by decide,by decide,NearSavedHigherHelperCases18.data,NearSavedHigherHelperCases18.uniform_checked⟩
  · exact ⟨2,3,900472,by decide,by decide,by decide,NearSavedHigherHelperCases18.data,NearSavedHigherHelperCases18.uniform_checked⟩
  · exact ⟨4,8,900472,by decide,by decide,by decide,NearSavedHigherHelperCases19.data,NearSavedHigherHelperCases19.uniform_checked⟩
  · exact ⟨4,8,900472,by decide,by decide,by decide,NearSavedHigherHelperCases19.data,NearSavedHigherHelperCases19.uniform_checked⟩
  · exact ⟨4,8,900472,by decide,by decide,by decide,NearSavedHigherHelperCases19.data,NearSavedHigherHelperCases19.uniform_checked⟩
  · exact ⟨4,8,900472,by decide,by decide,by decide,NearSavedHigherHelperCases19.data,NearSavedHigherHelperCases19.uniform_checked⟩
  · exact ⟨4,8,900472,by decide,by decide,by decide,NearSavedHigherHelperCases19.data,NearSavedHigherHelperCases19.uniform_checked⟩
  · exact ⟨9,15,900472,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨9,15,900472,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨9,15,900472,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨9,15,900472,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨9,15,900472,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨9,15,900472,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨9,15,900472,by decide,by decide,by decide,NearSavedHigherHelperCases20.data,NearSavedHigherHelperCases20.uniform_checked⟩
  · exact ⟨16,25,900472,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900472,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900472,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900472,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900472,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900472,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900472,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900472,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900472,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨16,25,900472,by decide,by decide,by decide,NearSavedHigherHelperCases21.data,NearSavedHigherHelperCases21.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨26,40,900472,by decide,by decide,by decide,NearSavedHigherHelperCases22.data,NearSavedHigherHelperCases22.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
  · exact ⟨41,56,900472,by decide,by decide,by decide,NearSavedMarkedExitCandidates2.data,NearSavedMarkedExitCandidates2.uniform_checked⟩
end Lower6960.EarlyJoinBridgePrefix