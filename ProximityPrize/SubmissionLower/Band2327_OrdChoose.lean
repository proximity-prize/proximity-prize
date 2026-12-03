import ProximityPrize.SubmissionLower.Band2327_OrdPackets

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000


section Pack_Z6970H2313OrdinaryChoose2

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Koala6971.Band2327.Early
open _root_.Lower6960.Prefix6969Early (seed threshold)
open Research6970.Height2313.Lower6960.Prefix6969Early (UniformAllowed)

theorem nearChoose2 (j : Fin 56) (ok : UniformAllowed 2 (seed j)) (ne20 : seed j ≠ 20) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧ w≤threshold j ∧ ∃ c : NearCase 2 l u w, c.uniform := by
  fin_cases j
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; exact ne20 (by decide)
  · refine ⟨21, 21, 307072, by decide, by decide, by decide, NearSavedQuadraticSingletons2.data, ?_⟩
    exact NearSavedQuadraticSingletons2.uniform_checked
  · refine ⟨22, 22, 306945, by decide, by decide, by decide, NearSavedQuadraticSingletons3.data, ?_⟩
    exact NearSavedQuadraticSingletons3.uniform_checked
  · refine ⟨23, 23, 306811, by decide, by decide, by decide, NearSavedQuadraticSingletons4.data, ?_⟩
    exact NearSavedQuadraticSingletons4.uniform_checked
  · refine ⟨24, 24, 306672, by decide, by decide, by decide, NearSavedQuadraticSingletons5.data, ?_⟩
    exact NearSavedQuadraticSingletons5.uniform_checked
  · refine ⟨25, 25, 306527, by decide, by decide, by decide, NearSavedQuadraticSingletons6.data, ?_⟩
    exact NearSavedQuadraticSingletons6.uniform_checked
  · refine ⟨26, 26, 306376, by decide, by decide, by decide, NearSavedQuadraticSingletons7.data, ?_⟩
    exact NearSavedQuadraticSingletons7.uniform_checked
  · refine ⟨27, 27, 306219, by decide, by decide, by decide, NearSavedQuadraticSingletons8.data, ?_⟩
    exact NearSavedQuadraticSingletons8.uniform_checked
  · refine ⟨28, 28, 306056, by decide, by decide, by decide, NearSavedQuadraticSingletons9.data, ?_⟩
    exact NearSavedQuadraticSingletons9.uniform_checked
  · refine ⟨29, 29, 305888, by decide, by decide, by decide, NearSavedQuadraticSingletons10.data, ?_⟩
    exact NearSavedQuadraticSingletons10.uniform_checked
  · refine ⟨30, 30, 305713, by decide, by decide, by decide, NearSavedQuadraticSingletons11.data, ?_⟩
    exact NearSavedQuadraticSingletons11.uniform_checked
  · refine ⟨31, 31, 305532, by decide, by decide, by decide, NearSavedQuadraticSingletons12.data, ?_⟩
    exact NearSavedQuadraticSingletons12.uniform_checked
  · refine ⟨32, 32, 305346, by decide, by decide, by decide, NearSavedQuadraticSingletons13.data, ?_⟩
    exact NearSavedQuadraticSingletons13.uniform_checked
  · refine ⟨33, 33, 305153, by decide, by decide, by decide, NearSavedQuadraticSingletons14.data, ?_⟩
    exact NearSavedQuadraticSingletons14.uniform_checked
  · refine ⟨34, 34, 304955, by decide, by decide, by decide, NearSavedQuadraticSingletons15.data, ?_⟩
    exact NearSavedQuadraticSingletons15.uniform_checked
  · refine ⟨35, 35, 304751, by decide, by decide, by decide, NearSavedQuadraticSingletons16.data, ?_⟩
    exact NearSavedQuadraticSingletons16.uniform_checked
  · refine ⟨36, 36, 304541, by decide, by decide, by decide, NearSavedQuadraticSingletons17.data, ?_⟩
    exact NearSavedQuadraticSingletons17.uniform_checked
  · refine ⟨37, 37, 304324, by decide, by decide, by decide, NearSavedQuadraticSingletons18.data, ?_⟩
    exact NearSavedQuadraticSingletons18.uniform_checked
  · refine ⟨38, 38, 304102, by decide, by decide, by decide, NearSavedQuadraticSingletons19.data, ?_⟩
    exact NearSavedQuadraticSingletons19.uniform_checked
  · refine ⟨39, 39, 303874, by decide, by decide, by decide, NearSavedQuadraticSingletons20.data, ?_⟩
    exact NearSavedQuadraticSingletons20.uniform_checked
  · refine ⟨40, 40, 303640, by decide, by decide, by decide, NearSavedQuadraticSingletons21.data, ?_⟩
    exact NearSavedQuadraticSingletons21.uniform_checked
  · refine ⟨41, 50, 296041, by decide, by decide, by decide, NearSavedHighQuadraticUpper0.data, ?_⟩
    exact NearSavedHighQuadraticUpper0.uniform_checked
  · refine ⟨41, 50, 296041, by decide, by decide, by decide, NearSavedHighQuadraticUpper0.data, ?_⟩
    exact NearSavedHighQuadraticUpper0.uniform_checked
  · refine ⟨41, 50, 296041, by decide, by decide, by decide, NearSavedHighQuadraticUpper0.data, ?_⟩
    exact NearSavedHighQuadraticUpper0.uniform_checked
  · refine ⟨41, 50, 296041, by decide, by decide, by decide, NearSavedHighQuadraticUpper0.data, ?_⟩
    exact NearSavedHighQuadraticUpper0.uniform_checked
  · refine ⟨41, 50, 296041, by decide, by decide, by decide, NearSavedHighQuadraticUpper0.data, ?_⟩
    exact NearSavedHighQuadraticUpper0.uniform_checked
  · refine ⟨41, 50, 296041, by decide, by decide, by decide, NearSavedHighQuadraticUpper0.data, ?_⟩
    exact NearSavedHighQuadraticUpper0.uniform_checked
  · refine ⟨41, 50, 296041, by decide, by decide, by decide, NearSavedHighQuadraticUpper0.data, ?_⟩
    exact NearSavedHighQuadraticUpper0.uniform_checked
  · refine ⟨41, 50, 296041, by decide, by decide, by decide, NearSavedHighQuadraticUpper0.data, ?_⟩
    exact NearSavedHighQuadraticUpper0.uniform_checked
  · refine ⟨41, 50, 296041, by decide, by decide, by decide, NearSavedHighQuadraticUpper0.data, ?_⟩
    exact NearSavedHighQuadraticUpper0.uniform_checked
  · refine ⟨41, 50, 296041, by decide, by decide, by decide, NearSavedHighQuadraticUpper0.data, ?_⟩
    exact NearSavedHighQuadraticUpper0.uniform_checked
  · refine ⟨51, 56, 292903, by decide, by decide, by decide, NearSavedHighQuadraticUpper1.data, ?_⟩
    exact NearSavedHighQuadraticUpper1.uniform_checked
  · refine ⟨51, 56, 292903, by decide, by decide, by decide, NearSavedHighQuadraticUpper1.data, ?_⟩
    exact NearSavedHighQuadraticUpper1.uniform_checked
  · refine ⟨51, 56, 292903, by decide, by decide, by decide, NearSavedHighQuadraticUpper1.data, ?_⟩
    exact NearSavedHighQuadraticUpper1.uniform_checked
  · refine ⟨51, 56, 292903, by decide, by decide, by decide, NearSavedHighQuadraticUpper1.data, ?_⟩
    exact NearSavedHighQuadraticUpper1.uniform_checked
  · refine ⟨51, 56, 292903, by decide, by decide, by decide, NearSavedHighQuadraticUpper1.data, ?_⟩
    exact NearSavedHighQuadraticUpper1.uniform_checked
  · refine ⟨51, 56, 292903, by decide, by decide, by decide, NearSavedHighQuadraticUpper1.data, ?_⟩
    exact NearSavedHighQuadraticUpper1.uniform_checked


end Koala6971.Band2327.Early
end Pack_Z6970H2313OrdinaryChoose2

section Pack_Z6970H2313OrdinaryChoose3

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Koala6971.Band2327.Early
open _root_.Lower6960.Prefix6969Early (seed threshold)
open Research6970.Height2313.Lower6960.Prefix6969Early (UniformAllowed)

theorem nearChoose3 (j : Fin 56) (ok : UniformAllowed 3 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧ w≤385913 ∧ ∃ c : NearCase 3 l u w, c.uniform := by
  fin_cases j
  · refine ⟨1, 1, 385913, by decide, by decide, by decide, NearSavedHigherHelperCases0.data, ?_⟩
    exact NearSavedHigherHelperCases0.uniform_checked
  · refine ⟨2, 3, 385913, by decide, by decide, by decide, NearSavedHigherHelperCases1.data, ?_⟩
    exact NearSavedHigherHelperCases1.uniform_checked
  · refine ⟨2, 3, 385913, by decide, by decide, by decide, NearSavedHigherHelperCases1.data, ?_⟩
    exact NearSavedHigherHelperCases1.uniform_checked
  · refine ⟨4, 4, 385913, by decide, by decide, by decide, NearSavedCubicSingletons0.data, ?_⟩
    exact NearSavedCubicSingletons0.uniform_checked
  · refine ⟨5, 5, 385913, by decide, by decide, by decide, NearSavedCubicSingletons1.data, ?_⟩
    exact NearSavedCubicSingletons1.uniform_checked
  · refine ⟨6, 6, 385913, by decide, by decide, by decide, NearSavedCubicSingletons2.data, ?_⟩
    exact NearSavedCubicSingletons2.uniform_checked
  · refine ⟨7, 7, 385913, by decide, by decide, by decide, NearSavedCubicSingletons3.data, ?_⟩
    exact NearSavedCubicSingletons3.uniform_checked
  · refine ⟨8, 8, 385913, by decide, by decide, by decide, NearSavedCubicSingletons4.data, ?_⟩
    exact NearSavedCubicSingletons4.uniform_checked
  · refine ⟨9, 9, 385913, by decide, by decide, by decide, NearSavedCubicSingletons5.data, ?_⟩
    exact NearSavedCubicSingletons5.uniform_checked
  · refine ⟨10, 10, 385913, by decide, by decide, by decide, NearSavedCubicSingletons6.data, ?_⟩
    exact NearSavedCubicSingletons6.uniform_checked
  · refine ⟨11, 11, 385913, by decide, by decide, by decide, NearSavedCubicSingletons7.data, ?_⟩
    exact NearSavedCubicSingletons7.uniform_checked
  · refine ⟨12, 12, 385913, by decide, by decide, by decide, NearSavedCubicSingletons8.data, ?_⟩
    exact NearSavedCubicSingletons8.uniform_checked
  · refine ⟨13, 13, 385913, by decide, by decide, by decide, NearSavedCubicSingletons9.data, ?_⟩
    exact NearSavedCubicSingletons9.uniform_checked
  · refine ⟨14, 14, 385913, by decide, by decide, by decide, NearSavedCubicSingletons10.data, ?_⟩
    exact NearSavedCubicSingletons10.uniform_checked
  · refine ⟨15, 15, 385913, by decide, by decide, by decide, NearSavedCubicSingletons11.data, ?_⟩
    exact NearSavedCubicSingletons11.uniform_checked
  · refine ⟨16, 16, 385913, by decide, by decide, by decide, NearSavedCubicSingletons12.data, ?_⟩
    exact NearSavedCubicSingletons12.uniform_checked
  · refine ⟨17, 17, 385913, by decide, by decide, by decide, NearSavedCubicSingletons13.data, ?_⟩
    exact NearSavedCubicSingletons13.uniform_checked
  · refine ⟨18, 18, 385913, by decide, by decide, by decide, NearSavedCubicSingletons14.data, ?_⟩
    exact NearSavedCubicSingletons14.uniform_checked
  · refine ⟨19, 19, 385913, by decide, by decide, by decide, NearSavedCubicSingletons15.data, ?_⟩
    exact NearSavedCubicSingletons15.uniform_checked
  · refine ⟨20, 20, 385913, by decide, by decide, by decide, NearSavedCubicSingletons16.data, ?_⟩
    exact NearSavedCubicSingletons16.uniform_checked
  · refine ⟨21, 21, 385913, by decide, by decide, by decide, NearSavedCubicSingletons17.data, ?_⟩
    exact NearSavedCubicSingletons17.uniform_checked
  · refine ⟨22, 22, 385913, by decide, by decide, by decide, NearSavedCubicSingletons18.data, ?_⟩
    exact NearSavedCubicSingletons18.uniform_checked
  · refine ⟨23, 23, 385913, by decide, by decide, by decide, NearSavedCubicSingletons19.data, ?_⟩
    exact NearSavedCubicSingletons19.uniform_checked
  · refine ⟨24, 24, 385913, by decide, by decide, by decide, NearSavedCubicSingletons20.data, ?_⟩
    exact NearSavedCubicSingletons20.uniform_checked
  · refine ⟨25, 25, 385913, by decide, by decide, by decide, NearSavedCubicSingletons21.data, ?_⟩
    exact NearSavedCubicSingletons21.uniform_checked
  · refine ⟨26, 26, 385913, by decide, by decide, by decide, NearSavedCubicSingletons22.data, ?_⟩
    exact NearSavedCubicSingletons22.uniform_checked
  · refine ⟨27, 27, 385913, by decide, by decide, by decide, NearSavedCubicSingletons23.data, ?_⟩
    exact NearSavedCubicSingletons23.uniform_checked
  · refine ⟨28, 28, 385913, by decide, by decide, by decide, NearSavedCubicSingletons24.data, ?_⟩
    exact NearSavedCubicSingletons24.uniform_checked
  · refine ⟨29, 29, 385913, by decide, by decide, by decide, NearSavedCubicSingletons25.data, ?_⟩
    exact NearSavedCubicSingletons25.uniform_checked
  · refine ⟨30, 30, 385913, by decide, by decide, by decide, NearSavedCubicSingletons26.data, ?_⟩
    exact NearSavedCubicSingletons26.uniform_checked
  · refine ⟨31, 31, 385913, by decide, by decide, by decide, NearSavedCubicSingletons27.data, ?_⟩
    exact NearSavedCubicSingletons27.uniform_checked
  · refine ⟨32, 32, 385913, by decide, by decide, by decide, NearSavedCubicSingletons28.data, ?_⟩
    exact NearSavedCubicSingletons28.uniform_checked
  · refine ⟨33, 33, 385913, by decide, by decide, by decide, NearSavedCubicSingletons29.data, ?_⟩
    exact NearSavedCubicSingletons29.uniform_checked
  · refine ⟨34, 34, 385913, by decide, by decide, by decide, NearSavedCubicSingletons30.data, ?_⟩
    exact NearSavedCubicSingletons30.uniform_checked
  · refine ⟨35, 35, 385913, by decide, by decide, by decide, NearSavedCubicSingletons31.data, ?_⟩
    exact NearSavedCubicSingletons31.uniform_checked
  · refine ⟨36, 36, 385913, by decide, by decide, by decide, NearSavedCubicSingletons32.data, ?_⟩
    exact NearSavedCubicSingletons32.uniform_checked
  · refine ⟨37, 37, 385913, by decide, by decide, by decide, NearSavedCubicSingletons33.data, ?_⟩
    exact NearSavedCubicSingletons33.uniform_checked
  · refine ⟨38, 38, 385913, by decide, by decide, by decide, NearSavedCubicSingletons34.data, ?_⟩
    exact NearSavedCubicSingletons34.uniform_checked
  · refine ⟨39, 39, 385913, by decide, by decide, by decide, NearSavedCubicSingletons35.data, ?_⟩
    exact NearSavedCubicSingletons35.uniform_checked
  · refine ⟨40, 40, 385913, by decide, by decide, by decide, NearSavedCubicSingletons36.data, ?_⟩
    exact NearSavedCubicSingletons36.uniform_checked
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide


end Koala6971.Band2327.Early
end Pack_Z6970H2313OrdinaryChoose3

section Pack_Z6970H2313OrdinaryChoose6

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Koala6971.Band2327.Early
open _root_.Lower6960.Prefix6969Early (seed threshold)
open Research6970.Height2313.Lower6960.Prefix6969Early (UniformAllowed)

theorem nearChoose6 (j : Fin 56) (ok : UniformAllowed 6 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧ w≤771827 ∧ ∃ c : NearCase 6 l u w, c.uniform := by
  fin_cases j
  · refine ⟨1, 1, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases12.data, ?_⟩
    exact NearSavedHigherHelperCases12.uniform_checked
  · refine ⟨2, 3, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases13.data, ?_⟩
    exact NearSavedHigherHelperCases13.uniform_checked
  · refine ⟨2, 3, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases13.data, ?_⟩
    exact NearSavedHigherHelperCases13.uniform_checked
  · refine ⟨4, 8, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases14.data, ?_⟩
    exact NearSavedHigherHelperCases14.uniform_checked
  · refine ⟨4, 8, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases14.data, ?_⟩
    exact NearSavedHigherHelperCases14.uniform_checked
  · refine ⟨4, 8, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases14.data, ?_⟩
    exact NearSavedHigherHelperCases14.uniform_checked
  · refine ⟨4, 8, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases14.data, ?_⟩
    exact NearSavedHigherHelperCases14.uniform_checked
  · refine ⟨4, 8, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases14.data, ?_⟩
    exact NearSavedHigherHelperCases14.uniform_checked
  · refine ⟨9, 15, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases15.data, ?_⟩
    exact NearSavedHigherHelperCases15.uniform_checked
  · refine ⟨9, 15, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases15.data, ?_⟩
    exact NearSavedHigherHelperCases15.uniform_checked
  · refine ⟨9, 15, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases15.data, ?_⟩
    exact NearSavedHigherHelperCases15.uniform_checked
  · refine ⟨9, 15, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases15.data, ?_⟩
    exact NearSavedHigherHelperCases15.uniform_checked
  · refine ⟨9, 15, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases15.data, ?_⟩
    exact NearSavedHigherHelperCases15.uniform_checked
  · refine ⟨9, 15, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases15.data, ?_⟩
    exact NearSavedHigherHelperCases15.uniform_checked
  · refine ⟨9, 15, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases15.data, ?_⟩
    exact NearSavedHigherHelperCases15.uniform_checked
  · refine ⟨16, 25, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases16.data, ?_⟩
    exact NearSavedHigherHelperCases16.uniform_checked
  · refine ⟨16, 25, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases16.data, ?_⟩
    exact NearSavedHigherHelperCases16.uniform_checked
  · refine ⟨16, 25, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases16.data, ?_⟩
    exact NearSavedHigherHelperCases16.uniform_checked
  · refine ⟨16, 25, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases16.data, ?_⟩
    exact NearSavedHigherHelperCases16.uniform_checked
  · refine ⟨16, 25, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases16.data, ?_⟩
    exact NearSavedHigherHelperCases16.uniform_checked
  · refine ⟨16, 25, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases16.data, ?_⟩
    exact NearSavedHigherHelperCases16.uniform_checked
  · refine ⟨16, 25, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases16.data, ?_⟩
    exact NearSavedHigherHelperCases16.uniform_checked
  · refine ⟨16, 25, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases16.data, ?_⟩
    exact NearSavedHigherHelperCases16.uniform_checked
  · refine ⟨16, 25, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases16.data, ?_⟩
    exact NearSavedHigherHelperCases16.uniform_checked
  · refine ⟨16, 25, 771827, by decide, by decide, by decide, NearSavedHigherHelperCases16.data, ?_⟩
    exact NearSavedHigherHelperCases16.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨26, 40, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates0.data, ?_⟩
    exact NearSavedMarkedExitCandidates0.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked
  · refine ⟨41, 56, 771827, by decide, by decide, by decide, NearSavedMarkedExitCandidates1.data, ?_⟩
    exact NearSavedMarkedExitCandidates1.uniform_checked


end Koala6971.Band2327.Early
end Pack_Z6970H2313OrdinaryChoose6

section Pack_Z6970H2313OrdinaryChoose7

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Koala6971.Band2327.Early
open _root_.Lower6960.Prefix6969Early (seed threshold)
open Research6970.Height2313.Lower6960.Prefix6969Early (UniformAllowed)

theorem nearChoose7 (j : Fin 56) (ok : UniformAllowed 7 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧ w≤900465 ∧ ∃ c : NearCase 7 l u w, c.uniform := by
  fin_cases j
  · refine ⟨1, 1, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases17.data, ?_⟩
    exact NearSavedHigherHelperCases17.uniform_checked
  · refine ⟨2, 3, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases18.data, ?_⟩
    exact NearSavedHigherHelperCases18.uniform_checked
  · refine ⟨2, 3, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases18.data, ?_⟩
    exact NearSavedHigherHelperCases18.uniform_checked
  · refine ⟨4, 8, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases19.data, ?_⟩
    exact NearSavedHigherHelperCases19.uniform_checked
  · refine ⟨4, 8, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases19.data, ?_⟩
    exact NearSavedHigherHelperCases19.uniform_checked
  · refine ⟨4, 8, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases19.data, ?_⟩
    exact NearSavedHigherHelperCases19.uniform_checked
  · refine ⟨4, 8, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases19.data, ?_⟩
    exact NearSavedHigherHelperCases19.uniform_checked
  · refine ⟨4, 8, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases19.data, ?_⟩
    exact NearSavedHigherHelperCases19.uniform_checked
  · refine ⟨9, 15, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases20.data, ?_⟩
    exact NearSavedHigherHelperCases20.uniform_checked
  · refine ⟨9, 15, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases20.data, ?_⟩
    exact NearSavedHigherHelperCases20.uniform_checked
  · refine ⟨9, 15, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases20.data, ?_⟩
    exact NearSavedHigherHelperCases20.uniform_checked
  · refine ⟨9, 15, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases20.data, ?_⟩
    exact NearSavedHigherHelperCases20.uniform_checked
  · refine ⟨9, 15, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases20.data, ?_⟩
    exact NearSavedHigherHelperCases20.uniform_checked
  · refine ⟨9, 15, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases20.data, ?_⟩
    exact NearSavedHigherHelperCases20.uniform_checked
  · refine ⟨9, 15, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases20.data, ?_⟩
    exact NearSavedHigherHelperCases20.uniform_checked
  · refine ⟨16, 25, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases21.data, ?_⟩
    exact NearSavedHigherHelperCases21.uniform_checked
  · refine ⟨16, 25, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases21.data, ?_⟩
    exact NearSavedHigherHelperCases21.uniform_checked
  · refine ⟨16, 25, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases21.data, ?_⟩
    exact NearSavedHigherHelperCases21.uniform_checked
  · refine ⟨16, 25, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases21.data, ?_⟩
    exact NearSavedHigherHelperCases21.uniform_checked
  · refine ⟨16, 25, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases21.data, ?_⟩
    exact NearSavedHigherHelperCases21.uniform_checked
  · refine ⟨16, 25, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases21.data, ?_⟩
    exact NearSavedHigherHelperCases21.uniform_checked
  · refine ⟨16, 25, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases21.data, ?_⟩
    exact NearSavedHigherHelperCases21.uniform_checked
  · refine ⟨16, 25, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases21.data, ?_⟩
    exact NearSavedHigherHelperCases21.uniform_checked
  · refine ⟨16, 25, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases21.data, ?_⟩
    exact NearSavedHigherHelperCases21.uniform_checked
  · refine ⟨16, 25, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases21.data, ?_⟩
    exact NearSavedHigherHelperCases21.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨26, 40, 900465, by decide, by decide, by decide, NearSavedHigherHelperCases22.data, ?_⟩
    exact NearSavedHigherHelperCases22.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked
  · refine ⟨41, 56, 900465, by decide, by decide, by decide, NearSavedMarkedExitCandidates2.data, ?_⟩
    exact NearSavedMarkedExitCandidates2.uniform_checked


end Koala6971.Band2327.Early
end Pack_Z6970H2313OrdinaryChoose7


section Pack_Z6970H2313OrdinaryChoose4

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Koala6971.Band2327.Early
open _root_.Lower6960.Prefix6969Early (seed threshold)
open Research6970.Height2313.Lower6960.Prefix6969Early (UniformAllowed)

theorem nearChoose4 (j : Fin 56) (ok : UniformAllowed 4 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧ w≤514551 ∧ ∃ c : NearCase 4 l u w, c.uniform := by
  fin_cases j
  · refine ⟨1, 1, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases2.data, ?_⟩
    exact NearSavedHigherHelperCases2.uniform_checked
  · refine ⟨2, 3, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases3.data, ?_⟩
    exact NearSavedHigherHelperCases3.uniform_checked
  · refine ⟨2, 3, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases3.data, ?_⟩
    exact NearSavedHigherHelperCases3.uniform_checked
  · refine ⟨4, 8, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases4.data, ?_⟩
    exact NearSavedHigherHelperCases4.uniform_checked
  · refine ⟨4, 8, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases4.data, ?_⟩
    exact NearSavedHigherHelperCases4.uniform_checked
  · refine ⟨4, 8, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases4.data, ?_⟩
    exact NearSavedHigherHelperCases4.uniform_checked
  · refine ⟨4, 8, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases4.data, ?_⟩
    exact NearSavedHigherHelperCases4.uniform_checked
  · refine ⟨4, 8, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases4.data, ?_⟩
    exact NearSavedHigherHelperCases4.uniform_checked
  · refine ⟨9, 15, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases5.data, ?_⟩
    exact NearSavedHigherHelperCases5.uniform_checked
  · refine ⟨9, 15, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases5.data, ?_⟩
    exact NearSavedHigherHelperCases5.uniform_checked
  · refine ⟨9, 15, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases5.data, ?_⟩
    exact NearSavedHigherHelperCases5.uniform_checked
  · refine ⟨9, 15, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases5.data, ?_⟩
    exact NearSavedHigherHelperCases5.uniform_checked
  · refine ⟨9, 15, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases5.data, ?_⟩
    exact NearSavedHigherHelperCases5.uniform_checked
  · refine ⟨9, 15, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases5.data, ?_⟩
    exact NearSavedHigherHelperCases5.uniform_checked
  · refine ⟨9, 15, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases5.data, ?_⟩
    exact NearSavedHigherHelperCases5.uniform_checked
  · refine ⟨16, 25, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases6.data, ?_⟩
    exact NearSavedHigherHelperCases6.uniform_checked
  · refine ⟨16, 25, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases6.data, ?_⟩
    exact NearSavedHigherHelperCases6.uniform_checked
  · refine ⟨16, 25, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases6.data, ?_⟩
    exact NearSavedHigherHelperCases6.uniform_checked
  · refine ⟨16, 25, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases6.data, ?_⟩
    exact NearSavedHigherHelperCases6.uniform_checked
  · refine ⟨16, 25, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases6.data, ?_⟩
    exact NearSavedHigherHelperCases6.uniform_checked
  · refine ⟨16, 25, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases6.data, ?_⟩
    exact NearSavedHigherHelperCases6.uniform_checked
  · refine ⟨16, 25, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases6.data, ?_⟩
    exact NearSavedHigherHelperCases6.uniform_checked
  · refine ⟨16, 25, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases6.data, ?_⟩
    exact NearSavedHigherHelperCases6.uniform_checked
  · refine ⟨16, 25, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases6.data, ?_⟩
    exact NearSavedHigherHelperCases6.uniform_checked
  · refine ⟨16, 25, 514551, by decide, by decide, by decide, NearSavedHigherHelperCases6.data, ?_⟩
    exact NearSavedHigherHelperCases6.uniform_checked
  · refine ⟨26, 29, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals0.data, ?_⟩
    exact NearSavedQuarticIntervals0.uniform_checked
  · refine ⟨26, 29, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals0.data, ?_⟩
    exact NearSavedQuarticIntervals0.uniform_checked
  · refine ⟨26, 29, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals0.data, ?_⟩
    exact NearSavedQuarticIntervals0.uniform_checked
  · refine ⟨26, 29, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals0.data, ?_⟩
    exact NearSavedQuarticIntervals0.uniform_checked
  · refine ⟨30, 33, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals1.data, ?_⟩
    exact NearSavedQuarticIntervals1.uniform_checked
  · refine ⟨30, 33, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals1.data, ?_⟩
    exact NearSavedQuarticIntervals1.uniform_checked
  · refine ⟨30, 33, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals1.data, ?_⟩
    exact NearSavedQuarticIntervals1.uniform_checked
  · refine ⟨30, 33, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals1.data, ?_⟩
    exact NearSavedQuarticIntervals1.uniform_checked
  · refine ⟨34, 37, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals2.data, ?_⟩
    exact NearSavedQuarticIntervals2.uniform_checked
  · refine ⟨34, 37, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals2.data, ?_⟩
    exact NearSavedQuarticIntervals2.uniform_checked
  · refine ⟨34, 37, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals2.data, ?_⟩
    exact NearSavedQuarticIntervals2.uniform_checked
  · refine ⟨34, 37, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals2.data, ?_⟩
    exact NearSavedQuarticIntervals2.uniform_checked
  · refine ⟨38, 40, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals3.data, ?_⟩
    exact NearSavedQuarticIntervals3.uniform_checked
  · refine ⟨38, 40, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals3.data, ?_⟩
    exact NearSavedQuarticIntervals3.uniform_checked
  · refine ⟨38, 40, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals3.data, ?_⟩
    exact NearSavedQuarticIntervals3.uniform_checked
  · refine ⟨41, 44, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals4.data, ?_⟩
    exact NearSavedQuarticIntervals4.uniform_checked
  · refine ⟨41, 44, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals4.data, ?_⟩
    exact NearSavedQuarticIntervals4.uniform_checked
  · refine ⟨41, 44, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals4.data, ?_⟩
    exact NearSavedQuarticIntervals4.uniform_checked
  · refine ⟨41, 44, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals4.data, ?_⟩
    exact NearSavedQuarticIntervals4.uniform_checked
  · refine ⟨45, 48, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals5.data, ?_⟩
    exact NearSavedQuarticIntervals5.uniform_checked
  · refine ⟨45, 48, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals5.data, ?_⟩
    exact NearSavedQuarticIntervals5.uniform_checked
  · refine ⟨45, 48, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals5.data, ?_⟩
    exact NearSavedQuarticIntervals5.uniform_checked
  · refine ⟨45, 48, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals5.data, ?_⟩
    exact NearSavedQuarticIntervals5.uniform_checked
  · refine ⟨49, 52, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals6.data, ?_⟩
    exact NearSavedQuarticIntervals6.uniform_checked
  · refine ⟨49, 52, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals6.data, ?_⟩
    exact NearSavedQuarticIntervals6.uniform_checked
  · refine ⟨49, 52, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals6.data, ?_⟩
    exact NearSavedQuarticIntervals6.uniform_checked
  · refine ⟨49, 52, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals6.data, ?_⟩
    exact NearSavedQuarticIntervals6.uniform_checked
  · refine ⟨53, 56, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals7.data, ?_⟩
    exact NearSavedQuarticIntervals7.uniform_checked
  · refine ⟨53, 56, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals7.data, ?_⟩
    exact NearSavedQuarticIntervals7.uniform_checked
  · refine ⟨53, 56, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals7.data, ?_⟩
    exact NearSavedQuarticIntervals7.uniform_checked
  · refine ⟨53, 56, 514551, by decide, by decide, by decide, NearSavedQuarticIntervals7.data, ?_⟩
    exact NearSavedQuarticIntervals7.uniform_checked


end Koala6971.Band2327.Early
end Pack_Z6970H2313OrdinaryChoose4

section Pack_Z6970H2313OrdinaryChoose5

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Koala6971.Band2327.Early
open _root_.Lower6960.Prefix6969Early (seed threshold)
open Research6970.Height2313.Lower6960.Prefix6969Early (UniformAllowed)

theorem nearChoose5 (j : Fin 56) (ok : UniformAllowed 5 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧ w≤643189 ∧ ∃ c : NearCase 5 l u w, c.uniform := by
  fin_cases j
  · refine ⟨1, 1, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases7.data, ?_⟩
    exact NearSavedHigherHelperCases7.uniform_checked
  · refine ⟨2, 3, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases8.data, ?_⟩
    exact NearSavedHigherHelperCases8.uniform_checked
  · refine ⟨2, 3, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases8.data, ?_⟩
    exact NearSavedHigherHelperCases8.uniform_checked
  · refine ⟨4, 8, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases9.data, ?_⟩
    exact NearSavedHigherHelperCases9.uniform_checked
  · refine ⟨4, 8, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases9.data, ?_⟩
    exact NearSavedHigherHelperCases9.uniform_checked
  · refine ⟨4, 8, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases9.data, ?_⟩
    exact NearSavedHigherHelperCases9.uniform_checked
  · refine ⟨4, 8, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases9.data, ?_⟩
    exact NearSavedHigherHelperCases9.uniform_checked
  · refine ⟨4, 8, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases9.data, ?_⟩
    exact NearSavedHigherHelperCases9.uniform_checked
  · refine ⟨9, 15, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases10.data, ?_⟩
    exact NearSavedHigherHelperCases10.uniform_checked
  · refine ⟨9, 15, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases10.data, ?_⟩
    exact NearSavedHigherHelperCases10.uniform_checked
  · refine ⟨9, 15, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases10.data, ?_⟩
    exact NearSavedHigherHelperCases10.uniform_checked
  · refine ⟨9, 15, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases10.data, ?_⟩
    exact NearSavedHigherHelperCases10.uniform_checked
  · refine ⟨9, 15, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases10.data, ?_⟩
    exact NearSavedHigherHelperCases10.uniform_checked
  · refine ⟨9, 15, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases10.data, ?_⟩
    exact NearSavedHigherHelperCases10.uniform_checked
  · refine ⟨9, 15, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases10.data, ?_⟩
    exact NearSavedHigherHelperCases10.uniform_checked
  · refine ⟨16, 25, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases11.data, ?_⟩
    exact NearSavedHigherHelperCases11.uniform_checked
  · refine ⟨16, 25, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases11.data, ?_⟩
    exact NearSavedHigherHelperCases11.uniform_checked
  · refine ⟨16, 25, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases11.data, ?_⟩
    exact NearSavedHigherHelperCases11.uniform_checked
  · refine ⟨16, 25, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases11.data, ?_⟩
    exact NearSavedHigherHelperCases11.uniform_checked
  · refine ⟨16, 25, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases11.data, ?_⟩
    exact NearSavedHigherHelperCases11.uniform_checked
  · refine ⟨16, 25, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases11.data, ?_⟩
    exact NearSavedHigherHelperCases11.uniform_checked
  · refine ⟨16, 25, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases11.data, ?_⟩
    exact NearSavedHigherHelperCases11.uniform_checked
  · refine ⟨16, 25, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases11.data, ?_⟩
    exact NearSavedHigherHelperCases11.uniform_checked
  · refine ⟨16, 25, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases11.data, ?_⟩
    exact NearSavedHigherHelperCases11.uniform_checked
  · refine ⟨16, 25, 643189, by decide, by decide, by decide, NearSavedHigherHelperCases11.data, ?_⟩
    exact NearSavedHigherHelperCases11.uniform_checked
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · exfalso; revert ok; decide
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked
  · refine ⟨41, 56, 643189, by decide, by decide, by decide, NearSavedRepricedHelperCases2.data, ?_⟩
    exact NearSavedRepricedHelperCases2.uniform_checked


end Koala6971.Band2327.Early
end Pack_Z6970H2313OrdinaryChoose5


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Koala6971.Band2327.Early
open _root_.Lower6960.Prefix6969Early (seed threshold)
open Research6970.Height2313.Lower6960.Prefix6969Early (UniformAllowed)

theorem choose (a : Fin 6) (j : Fin 56) (ok : UniformAllowed (a.val+2) (seed j)) (ne20 : a.val = 0 → seed j ≠ 20) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
        w≤(if a.val=0 then threshold j else (a.val+2)*128736-1) ∧
        ∃ c : NearCase (a.val+2) l u w, c.uniform := by
  fin_cases a
  · exact nearChoose2 j ok (ne20 rfl)
  · obtain ⟨l,u,w,lo,hi,hw,data⟩ := nearChoose3 j ok
    exact ⟨l,u,w,lo,hi,hw.trans (show 385913 ≤ 386207 by decide),data⟩
  · obtain ⟨l,u,w,lo,hi,hw,data⟩ := nearChoose4 j ok
    exact ⟨l,u,w,lo,hi,hw.trans (show 514551 ≤ 514943 by decide),data⟩
  · obtain ⟨l,u,w,lo,hi,hw,data⟩ := nearChoose5 j ok
    exact ⟨l,u,w,lo,hi,hw.trans (show 643189 ≤ 643679 by decide),data⟩
  · obtain ⟨l,u,w,lo,hi,hw,data⟩ := nearChoose6 j ok
    exact ⟨l,u,w,lo,hi,hw.trans (show 771827 ≤ 772415 by decide),data⟩
  · obtain ⟨l,u,w,lo,hi,hw,data⟩ := nearChoose7 j ok
    exact ⟨l,u,w,lo,hi,hw.trans (show 900465 ≤ 901151 by decide),data⟩

end Koala6971.Band2327.Early
