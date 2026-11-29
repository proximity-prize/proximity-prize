import ProximityPrize.SubmissionBinaryLower.QuotientDimension
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
set_option autoImplicit false

/-- Dimension bound for a bad source submodule when its cofactors can be
injected into the cleared, capped cofactor space. -/
theorem exists_outside_bad {K U E Z C : Type*} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (rows : U →ₗ[K] E) (source : U →ₗ[K] Z) (bad : Submodule K Z)
    (cofactors : bad →ₗ[K] C) (hinj : Function.Injective cofactors)
    (unique : ∀ u, rows u=0 → source u=0 → u=0)
    (surplus : Module.finrank K E + Module.finrank K C < Module.finrank K U) :
    ∃ u : U, rows u=0 ∧ source u∉bad := by
  have dim := LinearMap.finrank_le_finrank_of_injective hinj
  obtain ⟨u,rowsZero,notRange⟩ := B6402QuotientDimension.exists_outside_multiples rows source
    bad.subtype unique ((Nat.add_le_add_left dim _).trans_lt surplus)
  refine ⟨u,rowsZero,?_⟩
  intro hu
  exact notRange ⟨⟨source u,hu⟩,rfl⟩

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
