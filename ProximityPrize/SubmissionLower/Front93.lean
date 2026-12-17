import ProximityPrize.SubmissionLower.Closing93
import ProximityPrize.SubmissionLower.RankStep6978
import ProximityPrize.SubmissionLower.RefinedThin6978

set_option autoImplicit false
set_option Elab.async false

namespace Koala6993.Closing

abbrev scalarListCap : ℕ := 133338308613388
abbrev markCap : ℕ := 274847389802781699

theorem front : Front markCap := by
  intro u Γ marked
  rcases Koala6978.RankStep.rank_direction_step u Γ marked with paid | direction
  · exact Or.inl paid
  obtain ⟨D, F, N, _, hNcard, hNavoid⟩ := direction
  rcases Koala6978Normalize.from_direction F N hNavoid with small | normalized
  · exact Or.inl ((hNcard.trans (Nat.add_le_add_right small rankFee)).trans (by decide))
  obtain ⟨book, sub, full, M, family, positive⟩ := normalized
  obtain ⟨F⟩ := family
  have split := Finset.card_sdiff_add_card_eq_card sub
  have height : M.overhead ≤ 34221 := by
    have h := M.height_bound
    change M.E.natDegree + P0.amplitudeDegree M.A₀ M.A₁ ≤ 34221 at h
    change (M.E.natDegree : ℤ) - M.factor.natDegree - P0.amplitudeDegree M.A₀ M.A₁ ≤ 34221
    omega
  refine Or.inr ⟨⟨D, M, N \ book, F, book.card, ?_, full, positive, height⟩⟩
  have ledger : Γ.card ≤ N.card + rankFee := hNcard
  omega

#print axioms front
end Koala6993.Closing
