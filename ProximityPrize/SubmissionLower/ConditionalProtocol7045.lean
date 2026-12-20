import ProximityPrize.SubmissionLower.MasterBridge7000

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

open Koala7000.Closing (WindowBound windowBudget protocol_of_positive_cover)

/-- Compose the positive overhead ranges using budget at each range's first height. -/
theorem protocol_7045_of_bands {lowEnd planarStart : ℕ}
    (low : WindowBound 1 (lowEnd : ℤ) (windowBudget 1))
    (middle : WindowBound ((lowEnd : ℤ) + 1) ((planarStart : ℤ) - 1) (windowBudget (lowEnd + 1)))
    (planar : WindowBound (planarStart : ℤ) 4059 (windowBudget planarStart))
    (far : WindowBound 4060 35211 (windowBudget 4060)) :
    ProtocolClaim 7045 1007 3175 := by
  apply protocol_of_positive_cover
  intro u D M Γ hFam hlo hhi
  by_cases hLow : M.overhead ≤ (lowEnd : ℤ)
  · exact ⟨1, hlo, low u D M Γ hFam hlo hLow⟩
  by_cases hMid : M.overhead < (planarStart : ℤ)
  · exact ⟨lowEnd+1, by omega, middle u D M Γ hFam (by omega) (by omega)⟩
  by_cases hPlanar : M.overhead ≤ 4059
  · exact ⟨planarStart, by omega, planar u D M Γ hFam (by omega) hPlanar⟩
  exact ⟨4060, by omega, far u D M Γ hFam (by omega) hhi⟩

#print axioms protocol_7045_of_bands

end ProximityPrize.Benchmark
