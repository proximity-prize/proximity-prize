import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical20_d8b136623f84d282
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases2
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases3
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases4
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases5

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix
theorem choose3 (j : Fin 56)
    (allowed : UniformAllowed 3 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
      w≤(if 1=0 then threshold j else 3*128639-1) ∧
      ∃ c : NearCase 3 l u w, c.uniform := by
  fin_cases j
  · exact ⟨1,1,385916,by decide,by decide,by decide,NearSavedHigherHelperCases0.data,NearSavedHigherHelperCases0.uniform_checked⟩
  · exact ⟨2,3,385916,by decide,by decide,by decide,NearSavedHigherHelperCases1.data,NearSavedHigherHelperCases1.uniform_checked⟩
  · exact ⟨2,3,385916,by decide,by decide,by decide,NearSavedHigherHelperCases1.data,NearSavedHigherHelperCases1.uniform_checked⟩
  · exact ⟨4,4,385916,by decide,by decide,by decide,NearSavedCubicSingletons0.data,NearSavedCubicSingletons0.uniform_checked⟩
  · exact ⟨5,5,385916,by decide,by decide,by decide,NearSavedCubicSingletons1.data,NearSavedCubicSingletons1.uniform_checked⟩
  · exact ⟨6,6,385916,by decide,by decide,by decide,NearSavedCubicSingletons2.data,NearSavedCubicSingletons2.uniform_checked⟩
  · exact ⟨7,7,385916,by decide,by decide,by decide,NearSavedCubicSingletons3.data,NearSavedCubicSingletons3.uniform_checked⟩
  · exact ⟨8,8,385916,by decide,by decide,by decide,NearSavedCubicSingletons4.data,NearSavedCubicSingletons4.uniform_checked⟩
  · exact ⟨9,9,385916,by decide,by decide,by decide,NearSavedCubicSingletons5.data,NearSavedCubicSingletons5.uniform_checked⟩
  · exact ⟨10,10,385916,by decide,by decide,by decide,NearSavedCubicSingletons6.data,NearSavedCubicSingletons6.uniform_checked⟩
  · exact ⟨11,11,385916,by decide,by decide,by decide,NearSavedCubicSingletons7.data,NearSavedCubicSingletons7.uniform_checked⟩
  · exact ⟨12,12,385916,by decide,by decide,by decide,NearSavedCubicSingletons8.data,NearSavedCubicSingletons8.uniform_checked⟩
  · exact ⟨13,13,385916,by decide,by decide,by decide,NearSavedCubicSingletons9.data,NearSavedCubicSingletons9.uniform_checked⟩
  · exact ⟨14,14,385916,by decide,by decide,by decide,NearSavedCubicSingletons10.data,NearSavedCubicSingletons10.uniform_checked⟩
  · exact ⟨15,15,385916,by decide,by decide,by decide,NearSavedCubicSingletons11.data,NearSavedCubicSingletons11.uniform_checked⟩
  · exact ⟨16,16,385916,by decide,by decide,by decide,NearSavedCubicSingletons12.data,NearSavedCubicSingletons12.uniform_checked⟩
  · exact ⟨17,17,385916,by decide,by decide,by decide,NearSavedCubicSingletons13.data,NearSavedCubicSingletons13.uniform_checked⟩
  · exact ⟨18,18,385916,by decide,by decide,by decide,NearSavedCubicSingletons14.data,NearSavedCubicSingletons14.uniform_checked⟩
  · exact ⟨19,19,385916,by decide,by decide,by decide,NearSavedCubicSingletons15.data,NearSavedCubicSingletons15.uniform_checked⟩
  · exact ⟨20,20,385916,by decide,by decide,by decide,NearSavedCubicSingletons16.data,NearSavedCubicSingletons16.uniform_checked⟩
  · exact ⟨21,21,385916,by decide,by decide,by decide,NearSavedCubicSingletons17.data,NearSavedCubicSingletons17.uniform_checked⟩
  · exact ⟨22,22,385916,by decide,by decide,by decide,NearSavedCubicSingletons18.data,NearSavedCubicSingletons18.uniform_checked⟩
  · exact ⟨23,23,385916,by decide,by decide,by decide,NearSavedCubicSingletons19.data,NearSavedCubicSingletons19.uniform_checked⟩
  · exact ⟨24,24,385916,by decide,by decide,by decide,NearSavedCubicSingletons20.data,NearSavedCubicSingletons20.uniform_checked⟩
  · exact ⟨25,25,385916,by decide,by decide,by decide,NearSavedCubicSingletons21.data,NearSavedCubicSingletons21.uniform_checked⟩
  · exact ⟨26,26,385916,by decide,by decide,by decide,NearSavedCubicSingletons22.data,NearSavedCubicSingletons22.uniform_checked⟩
  · exact ⟨27,27,385916,by decide,by decide,by decide,NearSavedCubicSingletons23.data,NearSavedCubicSingletons23.uniform_checked⟩
  · exact ⟨28,28,385916,by decide,by decide,by decide,NearSavedCubicSingletons24.data,NearSavedCubicSingletons24.uniform_checked⟩
  · exact ⟨29,29,385916,by decide,by decide,by decide,NearSavedCubicSingletons25.data,NearSavedCubicSingletons25.uniform_checked⟩
  · exact ⟨30,30,385916,by decide,by decide,by decide,NearSavedCubicSingletons26.data,NearSavedCubicSingletons26.uniform_checked⟩
  · exact ⟨31,31,385916,by decide,by decide,by decide,NearSavedCubicSingletons27.data,NearSavedCubicSingletons27.uniform_checked⟩
  · exact ⟨32,32,385916,by decide,by decide,by decide,NearSavedCubicSingletons28.data,NearSavedCubicSingletons28.uniform_checked⟩
  · exact ⟨33,33,385916,by decide,by decide,by decide,NearSavedCubicSingletons29.data,NearSavedCubicSingletons29.uniform_checked⟩
  · exact ⟨34,34,385916,by decide,by decide,by decide,NearSavedCubicSingletons30.data,NearSavedCubicSingletons30.uniform_checked⟩
  · exact ⟨35,35,385916,by decide,by decide,by decide,NearSavedCubicSingletons31.data,NearSavedCubicSingletons31.uniform_checked⟩
  · exact ⟨36,36,385916,by decide,by decide,by decide,NearSavedCubicSingletons32.data,NearSavedCubicSingletons32.uniform_checked⟩
  · exact ⟨37,37,385916,by decide,by decide,by decide,NearSavedCubicSingletons33.data,NearSavedCubicSingletons33.uniform_checked⟩
  · exact ⟨38,38,385916,by decide,by decide,by decide,NearSavedCubicSingletons34.data,NearSavedCubicSingletons34.uniform_checked⟩
  · exact ⟨39,39,385916,by decide,by decide,by decide,NearSavedCubicSingletons35.data,NearSavedCubicSingletons35.uniform_checked⟩
  · exact ⟨40,40,385916,by decide,by decide,by decide,NearSavedCubicSingletons36.data,NearSavedCubicSingletons36.uniform_checked⟩
  · exact False.elim ((by decide : ¬ UniformAllowed 3 41) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 42) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 43) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 44) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 45) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 46) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 47) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 48) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 49) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 50) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 51) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 52) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 53) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 54) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 55) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 3 56) allowed)
end Lower6960.EarlyJoinBridgePrefix