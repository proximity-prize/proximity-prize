import ProximityPrize.SubmissionLower.ThinHull
import ProximityPrize.SubmissionLower.ThinSource
import ProximityPrize.SubmissionLower.ThinPhysical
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
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]

private theorem denom_ne (side : Fin 2) (b c : F) (hb : b ≠ 0) :
    algebraMap F (SeedFrac F) b + algebraMap F (SeedFrac F) c * coord0 F side ≠ 0 := by
  have hn : resDen side b c ≠ 0 := by
    intro h
    have h' := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : F))) h
    simp [resDen] at h'
    exact hb h'
  have hm := (map_ne_zero_iff (algebraMap (Seed F) (SeedFrac F))
     (IsFractionRing.injective (Seed F) (SeedFrac F))).mpr hn
  simpa only [coord0, resDen, map_add, map_mul,
    IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq] using hm

theorem mobius (φ : JetPolys2 (SeedFrac F) →ₐ[F] R) (side : Fin 2) (a b c : F) (hb : b ≠ 0) :
    ∃ seed den d : R,
      (∃ i j : F, d = algebraMap F R i * seed + algebraMap F R j) ∧
      d * coord φ side = seed ∧ den * d = 1 ∧
      lift φ (residue side a b c) = algebraMap F R a * seed := by
  let u := coord0 F side
  let E := algebraMap F (SeedFrac F) b + algebraMap F (SeedFrac F) c * u
  have he : E ≠ 0 := denom_ne side b c hb
  have hb' : algebraMap F (SeedFrac F) b ≠ 0 := by
    exact (map_ne_zero_iff _ (algebraMap F (SeedFrac F)).injective).mpr hb
  have ha : E⁻¹ = algebraMap F (SeedFrac F) (-c/b) * (u/E) + algebraMap F (SeedFrac F) b⁻¹ := by
    rw [map_div₀, map_neg, map_inv₀]
    field_simp
    unfold E
    ring
  refine ⟨lift φ (u/E), lift φ E, lift φ E⁻¹, ⟨-c/b,b⁻¹,?_⟩, ?_, ?_, ?_⟩
  · rw [ha, map_add, map_mul, lift_alg, lift_alg]
  · change lift φ E⁻¹ * lift φ u = _
    rw [← map_mul, div_eq_mul_inv, mul_comm]
  · rw [← map_mul, mul_inv_cancel₀ he, map_one]
  · change lift φ (algebraMap F (SeedFrac F) a * u / E) = _
    rw [mul_div_assoc, map_mul, lift_alg]

theorem norm_price (φ : JetPolys2 (SeedFrac F) →ₐ[F] R) (α : F) (side : Fin 2)
    (a b c : F) (hb : b ≠ 0) {B J U x : ℕ} (hx : x ≤ U) (ht : tau φ ^ (B+J) = 0) :
    ∃ V : Submodule F R, Priced V (poleRows2 B J * area3 U x x + (x+1)*momentN B J) ∧
      ∀ P, Shaped2 B J U P → Clipped2 x P → norm φ α (residue side a b c) P ∈ V := by
  obtain ⟨seed, den, d, hd, hdu, hinv, hg⟩ := mobius φ side a b c hb
  let z := residue side a b c
  let t := tau φ
  let valY := lift φ z + t * φ (MvPolynomial.X 0)
  let valP := φ (MvPolynomial.X 0) + t * φ (MvPolynomial.X 1)
  let valQ := φ (MvPolynomial.X 1) + t * φ (MvPolynomial.X 2)
  let opp := coord φ (otherBlock side)
  have hy : ∃ r, valY - algebraMap F R a * seed = t*r := by
    refine ⟨φ (MvPolynomial.X 0), ?_⟩
    unfold valY z; rw [hg]; ring
  have hp : ∃ r, t*valP - valY + algebraMap F R a * seed = t^2*r := by
    refine ⟨φ (MvPolynomial.X 1), ?_⟩
    unfold valP valY z; rw [hg]; ring
  have hq : ∃ r, t^2*valQ - t*valP + valY - algebraMap F R a * seed = t^3*r := by
    refine ⟨φ (MvPolynomial.X 2), ?_⟩
    unfold valQ valP valY z; rw [hg]; ring
  refine ⟨_, hull_price F t seed valY valP valQ den opp B J U x a hx, ?_⟩
  intro P hP hc
  refine source_mem (norm φ α z) side (norm_time _ _ _) (norm_seed _ _ _)
    (norm_zero _ _ _) (norm_one _ _ _) (norm_two _ _ _) ?_ hP hc
  intro v
  exact hull_mem F t seed valY valP valQ den opp B J U x a (coord φ side) d
    hd hdu hinv ht hy hp hq v α

end Thin
end
end Koala6971.Order2
