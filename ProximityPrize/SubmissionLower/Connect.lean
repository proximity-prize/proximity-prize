import ProximityPrize.SubmissionLower.Quotient
namespace Gap82.Quotient
noncomputable section
open scoped BigOperators
variable {K : Type*} [Field K]
local notation "Row" => SeedRow K

theorem exclude_moving_top {W e : ℕ} (he : 0 < e)
    (A : Finset Row) (hn : (∏ f ∈ A, f) ≠ 0)
    (hs : ∀ f ∈ A, 0 < seedDegree f)
    (r : ℕ → ℕ) (V : ℕ → Submodule K Row)
    (hr : e * 82080347649265625 < ∑ t ∈ Finset.range (W+1), r t)
    (hc : ∀ t ≤ W, ∀ F ∈ V t, Caps27 secondBox F)
    (hb : ∀ t ≤ W, ∃ u : Fin (r t) → Row, LinearIndependent K u ∧ ∀ i, u i ∈ V t)
    (hd : ∀ t ≤ W, V t ≤ multiples ((∏ f ∈ A, f) ^ (1+(W-t)/e))) :
    ∀ f ∈ A, f.degreeOf (some 2) = 0 := by
  intro f hf
  by_contra hpos
  have hfd : f ∣ ∏ g ∈ A, g := Finset.dvd_prod_of_mem id hf
  have hz : f.degreeOf (some 2) ≤ (∏ g ∈ A, g).degreeOf (some 2) := by
    simpa only [MvPolynomial.weightedTotalDegree_piSingle] using
      MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (some 2 : SeedVar) 1) hfd hn
  have hu : seedDegree f ≤ seedDegree (∏ g ∈ A, g) := by
    simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
      MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (none : SeedVar) 1) hfd hn
  apply top_exclusion he r hr
  intro t ht
  exact quotient_rank hn ((Nat.pos_of_ne_zero hpos).trans_le hz)
    ((hs f hf).trans_le hu) (hc t ht) (hb t ht) (hd t ht)
end
end Gap82.Quotient
