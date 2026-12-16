import ProximityPrize.SubmissionLower.ThinHull
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2

noncomputable section

open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock otherBlock
  seedWeight)
open K1_14_1_7 (Seed SeedFrac Exponent residue SimplePoles Parameter GenericField
  specialPoint genericPoint liftAt RegularDeformation SeedWindow seedWindow_read
  specialization_rank_le)
open P0_10_1_1 (regular_deformation)
open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (canonical_C canonical_X canonical_support probe grade_probe_iff)
open scoped Polynomial BigOperators
open Oct86
namespace Thin
theorem combine {F ι R : Type} [Field F] [Fintype ι] [CommRing R] [Algebra F R]
    {n N C : ℕ} (M : Matrix (Fin n) ι F) (L : Fin N → ((ι → F) →ₗ[F] R))
    (hL : ∀ k, Priced (L k).range C)
    (hker : ∀ v, (∀ k, L k v = 0) → M.mulVec v = 0) : M.rank ≤ N * C := by
  classical
  let f : (ι → F) →ₗ[F] ((k : Fin N) → (L k).range) :=
    LinearMap.pi (fun k => (L k).rangeRestrict)
  have hk : LinearMap.ker f ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    refine hker v (fun k => ?_)
    exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hv) k)
  have hn := Submodule.finrank_mono hk
  have : ∀ k, Module.Finite F (L k).range := fun k => (hL k).1
  have hr : Module.finrank F (LinearMap.range f) ≤ N * C := by
    refine (LinearMap.range f).finrank_le.trans ?_
    rw [Module.finrank_pi_fintype]
    calc
      _ ≤ ∑ _ : Fin N, C := Finset.sum_le_sum (fun k _ => (hL k).2)
      _ = _ := by simp
  have hf := f.finrank_range_add_finrank_ker
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

end Thin
end
end Koala6971.Order2
