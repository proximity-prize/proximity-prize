import ProximityPrize.SubmissionLower.ThinDef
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

private theorem sideWeight (u : Exponent) (s : Fin 2) :
    u s + u (otherBlock s) = seedWeight u := by
  unfold seedWeight
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  fin_cases s <;> simp [otherBlock, add_comm]

private theorem monomial_pair (u : Exponent) (s : Fin 2) (v : F) :
    MvPolynomial.monomial u v = MvPolynomial.C v *
      (MvPolynomial.X s ^ u s * MvPolynomial.X (otherBlock s) ^ u (otherBlock s)) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  fin_cases s <;> simp [otherBlock, mul_comm]

theorem source_mem {B J U x : ℕ} {V : Submodule F R}
    (ψ : TrueSource2 F →ₐ[F] R) (side : Fin 2)
    {t valY valP valQ : R} {coord : Fin 2 → R}
    (ht : ψ (MvPolynomial.C Polynomial.X) = t)
    (hs : ∀ j, ψ (MvPolynomial.C (Polynomial.C (MvPolynomial.X j))) = coord j)
    (hy : ψ (MvPolynomial.X 0) = valY) (hp : ψ (MvPolynomial.X 1) = valP)
    (hq : ψ (MvPolynomial.X 2) = valQ)
    (piece : ∀ (v : F) (i l o a b c : ℕ),
       o ≤ x → l ≤ x → l+o ≤ U → a+b+c ≤ B → b+2*c ≤ J →
       (algebraMap F R v * (coord side^l*coord (otherBlock side)^o) * t^i) *
          (valY^a*valP^b*valQ^c) ∈ V)
    {P : TrueSource2 F} (hP : Shaped2 B J U P) (hc : Clipped2 x P) : ψ P ∈ V := by
  classical
  have hconst (a : F) :
      ψ (MvPolynomial.C (Polynomial.C (MvPolynomial.C a))) = algebraMap F R a := ψ.commutes a
  rw [MvPolynomial.as_sum P, map_sum]
  refine V.sum_mem (fun e _ => ?_)
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, Polynomial.as_sum_support_C_mul_X_pow (P.coeff e),
    map_mul, map_sum, map_sum, Finset.sum_mul]
  refine V.sum_mem (fun i _ => ?_)
  rw [MvPolynomial.as_sum ((P.coeff e).coeff i), map_sum, Finset.sum_mul,
    map_sum, map_sum, Finset.sum_mul]
  refine V.sum_mem (fun u hu => ?_)
  have hn : sourceCoeff2 P e i u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
  obtain ⟨hb,hj,hu'⟩ := hP e i u hn
  rw [monomial_pair u side]
  simp only [map_mul, map_pow, ht, hs, hy, hp, hq, hconst]
  exact piece _ _ _ _ _ _ _ (hc e i u hn _) (hc e i u hn _)
    ((sideWeight u side).trans_le hu') hb hj

end Thin
end
end Koala6971.Order2
