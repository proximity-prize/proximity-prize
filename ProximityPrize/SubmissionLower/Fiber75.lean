import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
namespace Finset
theorem exists_le_card_fiber_of_mul_le_card_of_maps_to {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → β} {n : ℕ}
    (hf : ∀ a ∈ s, f a ∈ t) (ht : t.Nonempty)
    (hn : t.card * n ≤ s.card) : ∃ y ∈ t, n ≤ (s.filter fun x => f x = y).card := by
  by_contra! h
  have hlt : (∑ y ∈ t, (s.filter fun x => f x = y).card) < ∑ _y ∈ t, n :=
    Finset.sum_lt_sum_of_nonempty ht h
  rw [← card_eq_sum_card_fiberwise (f := f) hf, sum_const, smul_eq_mul] at hlt
  exact hn.not_gt hlt
end Finset
