import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases6
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases8
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases9

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix
theorem choose6 (j : Fin 56)
    (allowed : UniformAllowed 6 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
      w≤(if 4=0 then threshold j else 6*128639-1) ∧
      ∃ c : NearCase 6 l u w, c.uniform := by
  fin_cases j
  · exact ⟨1,1,771833,by decide,by decide,by decide,NearSavedHigherHelperCases12.data,NearSavedHigherHelperCases12.uniform_checked⟩
  · exact ⟨2,3,771833,by decide,by decide,by decide,NearSavedHigherHelperCases13.data,NearSavedHigherHelperCases13.uniform_checked⟩
  · exact ⟨2,3,771833,by decide,by decide,by decide,NearSavedHigherHelperCases13.data,NearSavedHigherHelperCases13.uniform_checked⟩
  · exact ⟨4,8,771833,by decide,by decide,by decide,NearSavedHigherHelperCases14.data,NearSavedHigherHelperCases14.uniform_checked⟩
  · exact ⟨4,8,771833,by decide,by decide,by decide,NearSavedHigherHelperCases14.data,NearSavedHigherHelperCases14.uniform_checked⟩
  · exact ⟨4,8,771833,by decide,by decide,by decide,NearSavedHigherHelperCases14.data,NearSavedHigherHelperCases14.uniform_checked⟩
  · exact ⟨4,8,771833,by decide,by decide,by decide,NearSavedHigherHelperCases14.data,NearSavedHigherHelperCases14.uniform_checked⟩
  · exact ⟨4,8,771833,by decide,by decide,by decide,NearSavedHigherHelperCases14.data,NearSavedHigherHelperCases14.uniform_checked⟩
  · exact ⟨9,15,771833,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨9,15,771833,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨9,15,771833,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨9,15,771833,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨9,15,771833,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨9,15,771833,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨9,15,771833,by decide,by decide,by decide,NearSavedHigherHelperCases15.data,NearSavedHigherHelperCases15.uniform_checked⟩
  · exact ⟨16,25,771833,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771833,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771833,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771833,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771833,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771833,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771833,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771833,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771833,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨16,25,771833,by decide,by decide,by decide,NearSavedHigherHelperCases16.data,NearSavedHigherHelperCases16.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨26,40,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates0.data,NearSavedMarkedExitCandidates0.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
  · exact ⟨41,56,771833,by decide,by decide,by decide,NearSavedMarkedExitCandidates1.data,NearSavedMarkedExitCandidates1.uniform_checked⟩
end Lower6960.EarlyJoinBridgePrefix