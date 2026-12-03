import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases7
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases8
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases12
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases13

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix
theorem choose4 (j : Fin 56)
    (allowed : UniformAllowed 4 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
      w≤(if 2=0 then threshold j else 4*128639-1) ∧
      ∃ c : NearCase 4 l u w, c.uniform := by
  fin_cases j
  · exact ⟨1,1,514555,by decide,by decide,by decide,NearSavedHigherHelperCases2.data,NearSavedHigherHelperCases2.uniform_checked⟩
  · exact ⟨2,3,514555,by decide,by decide,by decide,NearSavedHigherHelperCases3.data,NearSavedHigherHelperCases3.uniform_checked⟩
  · exact ⟨2,3,514555,by decide,by decide,by decide,NearSavedHigherHelperCases3.data,NearSavedHigherHelperCases3.uniform_checked⟩
  · exact ⟨4,8,514555,by decide,by decide,by decide,NearSavedHigherHelperCases4.data,NearSavedHigherHelperCases4.uniform_checked⟩
  · exact ⟨4,8,514555,by decide,by decide,by decide,NearSavedHigherHelperCases4.data,NearSavedHigherHelperCases4.uniform_checked⟩
  · exact ⟨4,8,514555,by decide,by decide,by decide,NearSavedHigherHelperCases4.data,NearSavedHigherHelperCases4.uniform_checked⟩
  · exact ⟨4,8,514555,by decide,by decide,by decide,NearSavedHigherHelperCases4.data,NearSavedHigherHelperCases4.uniform_checked⟩
  · exact ⟨4,8,514555,by decide,by decide,by decide,NearSavedHigherHelperCases4.data,NearSavedHigherHelperCases4.uniform_checked⟩
  · exact ⟨9,15,514555,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨9,15,514555,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨9,15,514555,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨9,15,514555,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨9,15,514555,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨9,15,514555,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨9,15,514555,by decide,by decide,by decide,NearSavedHigherHelperCases5.data,NearSavedHigherHelperCases5.uniform_checked⟩
  · exact ⟨16,25,514555,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514555,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514555,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514555,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514555,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514555,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514555,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514555,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514555,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨16,25,514555,by decide,by decide,by decide,NearSavedHigherHelperCases6.data,NearSavedHigherHelperCases6.uniform_checked⟩
  · exact ⟨26,29,514555,by decide,by decide,by decide,NearSavedQuarticIntervals0.data,NearSavedQuarticIntervals0.uniform_checked⟩
  · exact ⟨26,29,514555,by decide,by decide,by decide,NearSavedQuarticIntervals0.data,NearSavedQuarticIntervals0.uniform_checked⟩
  · exact ⟨26,29,514555,by decide,by decide,by decide,NearSavedQuarticIntervals0.data,NearSavedQuarticIntervals0.uniform_checked⟩
  · exact ⟨26,29,514555,by decide,by decide,by decide,NearSavedQuarticIntervals0.data,NearSavedQuarticIntervals0.uniform_checked⟩
  · exact ⟨30,33,514555,by decide,by decide,by decide,NearSavedQuarticIntervals1.data,NearSavedQuarticIntervals1.uniform_checked⟩
  · exact ⟨30,33,514555,by decide,by decide,by decide,NearSavedQuarticIntervals1.data,NearSavedQuarticIntervals1.uniform_checked⟩
  · exact ⟨30,33,514555,by decide,by decide,by decide,NearSavedQuarticIntervals1.data,NearSavedQuarticIntervals1.uniform_checked⟩
  · exact ⟨30,33,514555,by decide,by decide,by decide,NearSavedQuarticIntervals1.data,NearSavedQuarticIntervals1.uniform_checked⟩
  · exact ⟨34,37,514555,by decide,by decide,by decide,NearSavedQuarticIntervals2.data,NearSavedQuarticIntervals2.uniform_checked⟩
  · exact ⟨34,37,514555,by decide,by decide,by decide,NearSavedQuarticIntervals2.data,NearSavedQuarticIntervals2.uniform_checked⟩
  · exact ⟨34,37,514555,by decide,by decide,by decide,NearSavedQuarticIntervals2.data,NearSavedQuarticIntervals2.uniform_checked⟩
  · exact ⟨34,37,514555,by decide,by decide,by decide,NearSavedQuarticIntervals2.data,NearSavedQuarticIntervals2.uniform_checked⟩
  · exact ⟨38,40,514555,by decide,by decide,by decide,NearSavedQuarticIntervals3.data,NearSavedQuarticIntervals3.uniform_checked⟩
  · exact ⟨38,40,514555,by decide,by decide,by decide,NearSavedQuarticIntervals3.data,NearSavedQuarticIntervals3.uniform_checked⟩
  · exact ⟨38,40,514555,by decide,by decide,by decide,NearSavedQuarticIntervals3.data,NearSavedQuarticIntervals3.uniform_checked⟩
  · exact ⟨41,44,514555,by decide,by decide,by decide,NearSavedQuarticIntervals4.data,NearSavedQuarticIntervals4.uniform_checked⟩
  · exact ⟨41,44,514555,by decide,by decide,by decide,NearSavedQuarticIntervals4.data,NearSavedQuarticIntervals4.uniform_checked⟩
  · exact ⟨41,44,514555,by decide,by decide,by decide,NearSavedQuarticIntervals4.data,NearSavedQuarticIntervals4.uniform_checked⟩
  · exact ⟨41,44,514555,by decide,by decide,by decide,NearSavedQuarticIntervals4.data,NearSavedQuarticIntervals4.uniform_checked⟩
  · exact ⟨45,48,514555,by decide,by decide,by decide,NearSavedQuarticIntervals5.data,NearSavedQuarticIntervals5.uniform_checked⟩
  · exact ⟨45,48,514555,by decide,by decide,by decide,NearSavedQuarticIntervals5.data,NearSavedQuarticIntervals5.uniform_checked⟩
  · exact ⟨45,48,514555,by decide,by decide,by decide,NearSavedQuarticIntervals5.data,NearSavedQuarticIntervals5.uniform_checked⟩
  · exact ⟨45,48,514555,by decide,by decide,by decide,NearSavedQuarticIntervals5.data,NearSavedQuarticIntervals5.uniform_checked⟩
  · exact ⟨49,52,514555,by decide,by decide,by decide,NearSavedQuarticIntervals6.data,NearSavedQuarticIntervals6.uniform_checked⟩
  · exact ⟨49,52,514555,by decide,by decide,by decide,NearSavedQuarticIntervals6.data,NearSavedQuarticIntervals6.uniform_checked⟩
  · exact ⟨49,52,514555,by decide,by decide,by decide,NearSavedQuarticIntervals6.data,NearSavedQuarticIntervals6.uniform_checked⟩
  · exact ⟨49,52,514555,by decide,by decide,by decide,NearSavedQuarticIntervals6.data,NearSavedQuarticIntervals6.uniform_checked⟩
  · exact ⟨53,56,514555,by decide,by decide,by decide,NearSavedQuarticIntervals7.data,NearSavedQuarticIntervals7.uniform_checked⟩
  · exact ⟨53,56,514555,by decide,by decide,by decide,NearSavedQuarticIntervals7.data,NearSavedQuarticIntervals7.uniform_checked⟩
  · exact ⟨53,56,514555,by decide,by decide,by decide,NearSavedQuarticIntervals7.data,NearSavedQuarticIntervals7.uniform_checked⟩
  · exact ⟨53,56,514555,by decide,by decide,by decide,NearSavedQuarticIntervals7.data,NearSavedQuarticIntervals7.uniform_checked⟩
end Lower6960.EarlyJoinBridgePrefix