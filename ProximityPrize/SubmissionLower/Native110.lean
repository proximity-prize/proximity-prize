import ProximityPrize.SubmissionLower.Tri110
import ProximityPrize.SubmissionLower.Oct86Aux
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option maxSynthPendingDepth 24
namespace Research6966.Native110
open Polynomial
open K1 (I)
open K1_14 (L Seeds Jet Shape)
open K1_14_1 (PoleData CRTLift Source centerEval jetConstant)
open K1_14_1_4 (doubleMap centerBase)
open K1_14_2_2_2_1 (jetDegree jetDegree_le)
open KoalaRect (rectComplete)
open scoped Polynomial
noncomputable section

/-- `centerEval` and mapping the innermost coefficient ring by `centerBase`
are the same map on the three-variable source ring. -/
theorem centerEval_apply_eq_doubleMap (P : Source) :
    centerEval P = doubleMap centerBase P := rfl

private theorem assoc_scalar_jet {S : Type*} [CommRing S] [IsDomain S]
    {P Q : Polynomial (Polynomial S)} (eq : Associated P Q) :
    ∃ c : S, IsUnit c ∧ P = jetConstant c * Q := by
  obtain ⟨v, id⟩ := eq.symm
  obtain ⟨c, unit, val⟩ := GlobalPrimitive.unit_constant v.isUnit
  exact ⟨c, unit, id.symm.trans (by rw [val,mul_comm])⟩

/-- For an integral prime representative of a positive-slope native graph `G`
with bounded total jet-degree, every nonzero member of `rectComplete` is
divisible by that representative in `Source`.  The proof also gives the
V-degree and total-jet support bounds for the representative. -/
theorem native_prime_divides_rectComplete
    {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (word : I → L) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ)
    {G : Jet} (primeG : Prime G) {d : ℕ}
    (hdpos : 0 < d)
    (hjet : jetDegree G = d)
    (hV : G.natDegree = d)
    (hGdvd : ∀ R : Source,
      R ∈ rectComplete Crt word s W U → R ≠ 0 → G ∣ centerEval R) :
    ∃ F : Source,
      Prime F ∧ Associated (doubleMap centerBase F) G ∧
      F.natDegree = d ∧
      (∀ j i : ℕ, d < i + j → (F.coeff j).coeff i = 0) ∧
      (∀ R : Source,
        R ∈ rectComplete Crt word s W U → R ≠ 0 → F ∣ R) := by
  classical
  obtain ⟨F, hFprime, hFassoc⟩ :=
    PhysicalPrimitiveCoeffs.global_native primeG

  have hmapdeg (P : Source) :
      (doubleMap centerBase P).natDegree = P.natDegree := by
    change (P.map (mapRingHom centerBase)).natDegree = P.natDegree
    rw [natDegree_map_eq_of_injective (map_injective _ PadeRawField.center_injective)]

  obtain ⟨c, hcunit, hscalar⟩ := assoc_scalar_jet hFassoc
  have hcne : c ≠ 0 := hcunit.ne_zero
  have hjc : (jetConstant c : Jet) ≠ 0 :=
    C_ne_zero.mpr (C_ne_zero.mpr hcne)

  have hφFdeg : (doubleMap centerBase F).natDegree = G.natDegree := by
    rw [hscalar, natDegree_mul hjc primeG.ne_zero]
    simp [jetConstant]

  have hFdeg : F.natDegree = d := by
    rw [← hmapdeg F, hφFdeg, hV]

  have hbound : ∀ j i : ℕ, d < i + j → (F.coeff j).coeff i = 0 := by
    intro j i hij
    have hGzero : (G.coeff j).coeff i = 0 := by
      by_contra hnz
      have hle := ((jetDegree_le G d).mp (le_of_eq hjet)) j i hnz
      omega
    have hφzero : (((doubleMap centerBase F).coeff j).coeff i) = 0 := by
      rw [hscalar]
      simp only [jetConstant, RingHom.comp_apply, coeff_C_mul,
        hGzero, mul_zero]
    have hcoeffmap :
        (((doubleMap centerBase F).coeff j).coeff i) =
          centerBase (((F.coeff j).coeff i)) := by
      simp only [doubleMap, coe_mapRingHom, coeff_map]
    have hmapzero : centerBase (((F.coeff j).coeff i)) = 0 := by
      rw [← hcoeffmap]
      exact hφzero
    apply PadeRawField.center_injective
    simpa using hmapzero

  refine ⟨F,hFprime,hFassoc,hFdeg,hbound,?_⟩
  intro R mem nz
  exact GlobalPrimitive.descend_jet centerBase PadeRawField.center_injective
    PhysicalPrimitiveCoeffs.native_clears hFprime (hFdeg.symm ▸ hdpos)
    (hFassoc.dvd.trans (hGdvd R mem nz))

end
end Research6966.Native110

