import ProximityPrize.SubmissionLower.GraphFlow7044
import ProximityPrize.SubmissionLower.GraphJet7044

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Graph

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (OfDim sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal positiveDiagonal_apply)
open Low48BentCycle (diagonalExponents mixedDegree)
open Koala6971.Order2 (Source2 hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Bezout3Cap (toGeo5 ext5 ext5_colon ext5_sup_span LengthAt4 DimLE4 OfDim4
  dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff
open Koala7000.StaticSurface
open scoped Polynomial BigOperators Pointwise

noncomputable section


abbrev oldLocus (R : Poly4) (j : ℕ) :=
  staticSurfaceIdeal R ⊔ Ideal.span ({numH 2 R (j+1)} : Set Poly4)

lemma lift_iff {R : Poly4} (hR : IsZFree R) {C : Ideal Poly4} (hp : C.IsPrime)
    (he : rel R ∈ C) (hs : S R ∉ C) (j : ℕ) :
    numH 2 R (j+1) ∈ C ↔ raised R j ∈ C := by
  have hm := lift_mod hR he j
  constructor
  · intro h
    have e := Ideal.sub_mem C h hm
    rw [sub_sub_cancel] at e
    exact (hp.mem_or_mem e).resolve_left (fun h' => hs (hp.mem_of_pow_mem _ h'))
  · intro h
    have e := Ideal.add_mem C hm (Ideal.mul_mem_left C (S R ^ (j+1)) h)
    rwa [sub_add_cancel] at e

lemma project_min {R : Poly4} (hR : IsZFree R) {C : Ideal Poly4} {j : ℕ}
    (hC : (locus R j).IsMinimalPrime C) (hs : S R ∉ C) :
    (oldLocus R j).IsMinimalPrime (project C) := by
  have he : entry R ≤ C := (inside R).trans (le_sup_left.trans hC.1.2)
  have hq : raised R j ∈ C := hC.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hnum := isZFree_numH 2 hR (j+1)
  have hp : (project C).IsPrime := hC.isPrime.comap _
  refine ⟨⟨hp, sup_le ?_ ?_⟩,?_⟩
  · rw [staticSurfaceIdeal,Ideal.span_le]
    rintro _ (rfl|rfl)
    · exact (proj_mem hR).mpr (he (contains_R _))
    · change lower G ∈ C
      rw [lower_G]
      exact C.zero_mem
  · exact (Ideal.span_singleton_le_iff_mem _).mpr
      ((proj_mem hnum).mpr ((lift_iff hR hC.isPrime (he (contains_rel R)) hs j).mpr hq))
  · intro T ht hsub
    let : T.IsPrime := ht.1
    have hr : R ∈ T := ht.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _)))
    have hg : G ∈ T := ht.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hsT : S R ∉ T := fun h => hs ((proj_mem (isZFree_sepH 2 hR)).mp (hsub h))
    obtain ⟨U,hU,hu,hsU,hfree⟩ := lift_prime hR T hr hsT
    have huC : U ≤ C := graph_le hR hu he hC.isPrime hs
      (fun f hf hm => (proj_mem hf).mp (hsub ((hfree f hf).mp hm)))
    have hl : locus R j ≤ U := by
      refine sup_le (active_le hU hsU hu) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      apply (lift_iff hR hU (hu (contains_rel R)) hsU j).mp
      exact (hfree _ hnum).mpr (ht.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have hcu := hC.2 ⟨hU,hl⟩ huC
    intro f hf
    obtain ⟨hq',hd⟩ := forget_G f
    have hm := Ideal.add_mem T (Ideal.mem_of_dvd T hd hg) ((hfree _ hq').mp (hcu hf))
    rwa [sub_add_cancel] at hm

lemma project_point {p : Polynomial L} {C : Ideal Poly4} (hC : C ≤ pointKer4 (jump p)) :
    project C ≤ pointKer4 (polyJetPoint p) := by
  intro f hf
  obtain ⟨hq,hd⟩ := forget_G f
  have hl : lower f ∈ pointKer4 (jump p) := hC hf
  have he : MvPolynomial.eval (jump p) (lower f) = 0 := RingHom.mem_ker.mp hl
  rw [old_eval hq] at he
  have hg : G ∈ pointKer4 (polyJetPoint p) := RingHom.mem_ker.mpr (by
    change MvPolynomial.eval (polyJetPoint p) G = 0
    simp [G,polyJetPoint])
  have hm := Ideal.add_mem _ (Ideal.mem_of_dvd _ hd hg) (RingHom.mem_ker.mpr he)
  rwa [sub_add_cancel] at hm


end
end Koala7044.Graph
