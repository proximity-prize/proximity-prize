import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases5
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases9
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases10
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases11
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases12

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix
theorem choose2 (j : Fin 56)
    (allowed : UniformAllowed 2 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
      w≤(if 0=0 then threshold j else 2*128639-1) ∧
      ∃ c : NearCase 2 l u w, c.uniform := by
  fin_cases j
  · exact False.elim ((by decide : ¬ UniformAllowed 2 1) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 2) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 3) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 4) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 5) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 6) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 7) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 8) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 9) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 10) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 11) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 12) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 13) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 14) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 15) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 16) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 17) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 18) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 19) allowed)
  · exact ⟨20,20,307195,by decide,by decide,by decide,NearSavedQuadraticSingletons1.data,NearSavedQuadraticSingletons1.uniform_checked⟩
  · exact ⟨21,21,307074,by decide,by decide,by decide,NearSavedQuadraticSingletons2.data,NearSavedQuadraticSingletons2.uniform_checked⟩
  · exact ⟨22,22,306947,by decide,by decide,by decide,NearSavedQuadraticSingletons3.data,NearSavedQuadraticSingletons3.uniform_checked⟩
  · exact ⟨23,23,306813,by decide,by decide,by decide,NearSavedQuadraticSingletons4.data,NearSavedQuadraticSingletons4.uniform_checked⟩
  · exact ⟨24,24,306674,by decide,by decide,by decide,NearSavedQuadraticSingletons5.data,NearSavedQuadraticSingletons5.uniform_checked⟩
  · exact ⟨25,25,306529,by decide,by decide,by decide,NearSavedQuadraticSingletons6.data,NearSavedQuadraticSingletons6.uniform_checked⟩
  · exact ⟨26,26,306378,by decide,by decide,by decide,NearSavedQuadraticSingletons7.data,NearSavedQuadraticSingletons7.uniform_checked⟩
  · exact ⟨27,27,306221,by decide,by decide,by decide,NearSavedQuadraticSingletons8.data,NearSavedQuadraticSingletons8.uniform_checked⟩
  · exact ⟨28,28,306058,by decide,by decide,by decide,NearSavedQuadraticSingletons9.data,NearSavedQuadraticSingletons9.uniform_checked⟩
  · exact ⟨29,29,305890,by decide,by decide,by decide,NearSavedQuadraticSingletons10.data,NearSavedQuadraticSingletons10.uniform_checked⟩
  · exact ⟨30,30,305715,by decide,by decide,by decide,NearSavedQuadraticSingletons11.data,NearSavedQuadraticSingletons11.uniform_checked⟩
  · exact ⟨31,31,305534,by decide,by decide,by decide,NearSavedQuadraticSingletons12.data,NearSavedQuadraticSingletons12.uniform_checked⟩
  · exact ⟨32,32,305348,by decide,by decide,by decide,NearSavedQuadraticSingletons13.data,NearSavedQuadraticSingletons13.uniform_checked⟩
  · exact ⟨33,33,305155,by decide,by decide,by decide,NearSavedQuadraticSingletons14.data,NearSavedQuadraticSingletons14.uniform_checked⟩
  · exact ⟨34,34,304957,by decide,by decide,by decide,NearSavedQuadraticSingletons15.data,NearSavedQuadraticSingletons15.uniform_checked⟩
  · exact ⟨35,35,304753,by decide,by decide,by decide,NearSavedQuadraticSingletons16.data,NearSavedQuadraticSingletons16.uniform_checked⟩
  · exact ⟨36,36,304543,by decide,by decide,by decide,NearSavedQuadraticSingletons17.data,NearSavedQuadraticSingletons17.uniform_checked⟩
  · exact ⟨37,37,304326,by decide,by decide,by decide,NearSavedQuadraticSingletons18.data,NearSavedQuadraticSingletons18.uniform_checked⟩
  · exact ⟨38,38,304104,by decide,by decide,by decide,NearSavedQuadraticSingletons19.data,NearSavedQuadraticSingletons19.uniform_checked⟩
  · exact ⟨39,39,303876,by decide,by decide,by decide,NearSavedQuadraticSingletons20.data,NearSavedQuadraticSingletons20.uniform_checked⟩
  · exact ⟨40,40,303642,by decide,by decide,by decide,NearSavedQuadraticSingletons21.data,NearSavedQuadraticSingletons21.uniform_checked⟩
  · exact ⟨41,50,296043,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296043,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296043,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296043,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296043,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296043,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296043,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296043,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296043,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296043,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨51,56,292905,by decide,by decide,by decide,NearSavedHighQuadraticUpper1.data,NearSavedHighQuadraticUpper1.uniform_checked⟩
  · exact ⟨51,56,292905,by decide,by decide,by decide,NearSavedHighQuadraticUpper1.data,NearSavedHighQuadraticUpper1.uniform_checked⟩
  · exact ⟨51,56,292905,by decide,by decide,by decide,NearSavedHighQuadraticUpper1.data,NearSavedHighQuadraticUpper1.uniform_checked⟩
  · exact ⟨51,56,292905,by decide,by decide,by decide,NearSavedHighQuadraticUpper1.data,NearSavedHighQuadraticUpper1.uniform_checked⟩
  · exact ⟨51,56,292905,by decide,by decide,by decide,NearSavedHighQuadraticUpper1.data,NearSavedHighQuadraticUpper1.uniform_checked⟩
  · exact ⟨51,56,292905,by decide,by decide,by decide,NearSavedHighQuadraticUpper1.data,NearSavedHighQuadraticUpper1.uniform_checked⟩
end Lower6960.EarlyJoinBridgePrefix