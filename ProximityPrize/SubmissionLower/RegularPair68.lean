import ProximityPrize.SubmissionLower.RegularSequence68

set_option autoImplicit false
open scoped Pointwise
namespace K1_13_7_5_3_3_1

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A regular pair cannot annihilate a nonzero class modulo any regular element. -/
theorem regular_pair_quotient {a b x : R} (ha : IsSMulRegular M a)
    (hb : IsSMulRegular (QuotSMulTop a M) b) (hx : IsSMulRegular M x)
    (q : QuotSMulTop x M) (aq : a • q = 0) (bq : b • q = 0) : q = 0 := by
  let T := x • (⊤ : Submodule R M)
  obtain ⟨z, rfl⟩ := T.mkQ_surjective q
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at aq bq
  obtain ⟨u, _, hu⟩ := (Submodule.mem_smul_pointwise_iff_exists _ x _).mp aq
  obtain ⟨v, _, hv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ x _).mp bq
  have eq : b • u = a • v := by
    apply hx
    change x • b • u = x • a • v
    rw [smul_comm x b, smul_comm x a, hu, hv, smul_comm b a]
  have hu' : u ∈ a • (⊤ : Submodule R M) :=
    (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hb u
      ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨v, trivial, eq.symm⟩)
  obtain ⟨w, _, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu'
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine (Submodule.mem_smul_pointwise_iff_exists _ x _).mpr ⟨w, trivial, ?_⟩
  apply ha
  change a • x • w = a • z
  rw [smul_comm a x, hw, hu]

theorem pair_not_associated [IsNoetherianRing R] {a b x : R} (ha : IsSMulRegular M a)
    (hb : IsSMulRegular (QuotSMulTop a M) b) (hx : IsSMulRegular M x)
    {P : Ideal R} (hp : IsAssociatedPrime P (QuotSMulTop x M)) (ap : a ∈ P) (bp : b ∈ P) :
    False := by
  obtain ⟨prime, q, eq⟩ := isAssociatedPrime_iff.mp hp
  have kill (r : R) : r ∈ P ↔ r • q = 0 := by
    rw [eq, Submodule.mem_colon_singleton, Submodule.mem_bot]
  have hq := regular_pair_quotient ha hb hx q ((kill a).mp ap) ((kill b).mp bp)
  exact prime.ne_top (P.eq_top_iff_one.mpr ((kill 1).mpr (by rw [hq,smul_zero])))

end K1_13_7_5_3_3_1
