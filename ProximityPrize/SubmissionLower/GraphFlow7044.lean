import ProximityPrize.SubmissionLower.GraphPrime7044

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


/-- Polymorphic length-1 local saturation lemma (avoids `OreLocalization` diamonds on `Poly4`). -/
private lemma exists_mul_mem_of_length_eq_one {R : Type*} [CommRing R]
    {J C : Ideal R} [hC : C.IsPrime]
    (hlen : Module.length (Localization.AtPrime C)
      (Localization.AtPrime C ⧸ J.map (algebraMap R (Localization.AtPrime C))) = 1)
    {f : R} (hfC : f ∈ C) :
    ∃ s : R, s ∉ C ∧ s * f ∈ J := by
  let JA : Ideal (Localization.AtPrime C) := J.map (algebraMap R (Localization.AtPrime C))
  have hsimple : IsSimpleModule (Localization.AtPrime C) (Localization.AtPrime C ⧸ JA) :=
    Module.length_eq_one_iff.mp hlen
  have hJA_max : JA.IsMaximal := by
    rw [Ideal.isMaximal_def]
    exact isSimpleModule_iff_isCoatom.mp hsimple
  have hJA_eq : JA = IsLocalRing.maximalIdeal (Localization.AtPrime C) := IsLocalRing.eq_maximalIdeal hJA_max
  have hC_map : C.map (algebraMap R (Localization.AtPrime C)) = JA :=
    (Localization.AtPrime.map_eq_maximalIdeal (I := C)).trans hJA_eq.symm
  have hf_JA : algebraMap R (Localization.AtPrime C) f ∈ JA := hC_map ▸ Ideal.mem_map_of_mem _ hfC
  obtain ⟨⟨⟨j, hxJ⟩, s⟩, heq⟩ := (IsLocalization.mem_map_algebraMap_iff C.primeCompl (Localization.AtPrime C)).mp hf_JA
  have hEq : algebraMap R (Localization.AtPrime C) (f * s.1) = algebraMap R (Localization.AtPrime C) j := by
    rw [map_mul]; exact heq
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists C.primeCompl (Localization.AtPrime C)).mp hEq
  refine ⟨t.1 * s.1, fun hmem => (hC.mem_or_mem hmem).elim t.2 s.2, ?_⟩
  have : (t.1 * s.1) * f = t.1 * j := by linear_combination ht
  rw [this]; exact Ideal.mul_mem_left J t.1 hxJ


abbrev locus (R : Poly4) (j : ℕ) :=
  active R ⊔ Ideal.span ({raised R j} : Set Poly4)

lemma W_entry {R : Poly4} (hR : IsZFree R) (f : Poly4) (hf : f ∈ entry R) :
    W R f ∈ entry R := by
  rw [entry, Ideal.mem_span_pair] at hf
  obtain ⟨a,b,rfl⟩ := hf
  rw [W_add,W_mul,W_mul,W_base hR,W_rel hR,mul_zero,zero_add]
  exact Ideal.add_mem _
    (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (contains_rel R)))
      (Ideal.mul_mem_right _ _ (contains_R R)))
    (Ideal.mul_mem_right _ _ (contains_rel R))

lemma W_active {R : Poly4} (hR : IsZFree R) {C : Ideal Poly4} (hp : C.IsPrime)
    (hs : S R ∉ C) (hi : active R ≤ C) (f : Poly4) (hf : f ∈ active R) :
    W R f ∈ C := by
  obtain ⟨n,hn⟩ := show f ∈ active R from hf
  have hw := hi (inside R (W_entry hR _ hn))
  rw [W_mul] at hw
  have hw' := Ideal.sub_mem C hw (Ideal.mul_mem_right (W R (S R ^ n)) C (hi hf))
  rw [add_sub_cancel_right] at hw'
  exact (hp.mem_or_mem hw').resolve_left (fun h => hs (hp.mem_of_pow_mem _ h))

lemma W_stable {R : Poly4} (hR : IsZFree R) {C : Ideal Poly4} (hp : C.IsPrime)
    (hs : S R ∉ C) {j : ℕ} (hJ : locus R j ≤ C)
    (hlen : LengthAt4 (locus R j) C hp = 1) (hnext : raised R (j+1) ∈ C) :
    ∀ f ∈ C, W R f ∈ C := by
  have hj : raised R j ∈ C := hJ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hw : W R (raised R j) ∈ C := by
    rw [W_raised]
    exact Ideal.add_mem C hnext (Ideal.mul_mem_left _ _ hj)
  intro f hf
  obtain ⟨s,hns,hm⟩ := @exists_mul_mem_of_length_eq_one Poly4 _ (locus R j) C hp hlen f hf
  have hv : W R (s*f) ∈ C := by
    obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp hm
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hv
    rw [← huv,W_add,W_mul]
    exact Ideal.add_mem C (W_active hR hp hs (le_sup_left.trans hJ) u hu)
      (Ideal.add_mem C (Ideal.mul_mem_right _ C hj) (Ideal.mul_mem_left C _ hw))
  rw [W_mul] at hv
  have he := Ideal.sub_mem C hv (Ideal.mul_mem_right (W R s) C hf)
  rw [add_sub_cancel_right] at he
  exact (hp.mem_or_mem he).resolve_left hns

abbrev project (C : Ideal Poly4) := C.comap lower.toRingHom

lemma proj_mem {C : Ideal Poly4} {f : Poly4} (hf : IsZFree f) :
    f ∈ project C ↔ f ∈ C := by
  change lower f ∈ C ↔ _
  rw [lower_fixed hf]

lemma lower_flow {R : Poly4} (hR : IsZFree R) (f : Poly4) :
    lower (flowH 2 R f) = flowH 2 R (lower f) := by
  obtain ⟨hf,t,ht⟩ := forget_G f
  have e := congrArg (fun u => lower (flowH 2 R u))
    (show f = lower f + G*t by rw [← ht]; ring)
  rw [flowH_add, flowH_mul, show flowH 2 R G = 0 from flowH_X3 R, mul_zero, add_zero,
    map_add, map_mul, lower_G, zero_mul, add_zero, lower_fixed (isZFree_flowH 2 hR hf)] at e
  exact e

lemma project_flow {R : Poly4} (hR : IsZFree R) {C : Ideal Poly4} (he : rel R ∈ C)
    (hw : ∀ f ∈ C, W R f ∈ C) :
    ∀ f ∈ project C, flowH 2 R f ∈ project C := by
  intro f hf
  change lower (flowH 2 R f) ∈ C
  rw [lower_flow hR]
  have hv := hw (lower f) hf
  rw [W_old R (forget_G f).1] at hv
  have hm := Ideal.sub_mem C hv (Ideal.mul_mem_right (sepH 2 (lower f)) C he)
  rwa [add_sub_cancel_right] at hm


end
end Koala7044.Graph
