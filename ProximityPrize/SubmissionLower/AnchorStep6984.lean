import ProximityPrize.SubmissionLower.Bridge6984
import ProximityPrize.SubmissionLower.RefinedThin6978
import ProximityPrize.SubmissionLower.RankStep6978

set_option autoImplicit false
set_option Elab.async false

namespace Koala6984.Closing

/-- Keep the actual amplitude until the far-denominator case has been removed. -/
theorem anchor_step : AnchorStep := by
  intro u Γ bad
  rcases Koala6978.RankStep.rank_direction_step u Γ bad with
    small | ⟨D, direction, N, _, hcard, havoid⟩
  · exact Or.inl small
  refine Or.inr ⟨N, hcard, ?_⟩
  rcases Koala6978Normalize.from_direction direction N havoid with
    cheap | ⟨book, hsub, _, M, family, charge⟩
  · exact Or.inl cheap
  refine Or.inr ⟨D, book, M, P0.amplitudeDegree M.A₀ M.A₁, hsub, family,
    ?_, M.height_bound, charge⟩
  change (M.E.natDegree : ℤ) - M.factor.natDegree - P0.amplitudeDegree M.A₀ M.A₁ ≤
    (M.E.natDegree : ℤ) - P0.amplitudeDegree M.A₀ M.A₁
  omega

#print axioms anchor_step
end Koala6984.Closing
