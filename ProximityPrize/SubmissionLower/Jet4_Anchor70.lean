import ProximityPrize.SubmissionLower.Rank92
import ProximityPrize.SubmissionLower.Jet4_NodeRank

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Order-4 (`JetVariable 4`) 0-Pivot Anchor for Operation Mog-6978 (`h ≤ 2367`)

Untapered `m_anc = 70` Euler anchor on `Box₅(93, 47, 10)` at `A = 179613`, `D = 133438`:
- `dim(anchorSpace70) ≥ 4,946,253,713,811`
- Per-node rank `≤ 18,840,929`, so `262144 * 18,840,929 = 4,939,036,491,776 < 4,946,253,713,811`
  (slack `= +7,217,222,035`, zero pivots, zero taper).
- Exports the frozen Module Group 1 theorem `Koala6978.Jet4.anchor70_exists`.
-/

namespace Koala6978.Jet4

section Anchor70Data

open NodeRank

/-- Optimal 1-cut split schedule `a_cut(s)` for `m = 70, B = 93, J = 47, T₄ = 10` (`diff = 0`). -/
private def aCut70List : List ℕ :=
  [ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 62, 60, 57, 56, 55,
   54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39,
   38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 25, 24,
   23, 22, 21, 20, 20, 19, 18, 17, 16, 16, 15, 14, 14, 13, 12, 12,
   11, 11, 10,  9,  9,  8,  8,  7,  7,  6,  6,  6,  5,  5,  4,  4,
    4,  3,  3,  3,  2,  2,  2,  2,  1,  1,  1,  1,  1,  1]

private def aCut70 (s : ℕ) : ℕ := aCut70List.getD s 0

private def anchorDimCheck24 : ℤ :=
  fsum (fun s =>
    24 * ((70 * 179613 : ℤ) - 133438 * (s : ℤ)) * flayerCard5 s 47 10 + flayerIdx24 s 47 10) 0 94

private def anchorRankCheck24 : ℤ :=
  fsum (fun s => frowSum24 70 47 10 (min s 47) s (aCut70 s)) 0 94

private theorem anchorDimCheck24_ge : (24 * 4944690945281 : ℤ) ≤ anchorDimCheck24 := by
  decide +kernel

private theorem anchorRankCheck24_le : anchorRankCheck24 ≤ 24 * 18840929 := by
  decide +kernel

private theorem anchorRoom : 262144 * 18840929 < 4944690945281 := by
  decide

end Anchor70Data

noncomputable section

open Polynomial MvPolynomial
open K1 K1_13 PolynomialDifferential ReedSolomon.HiddenDerivative
open NodeRank
open scoped BigOperators

private abbrev anchorSpace70 : Submodule K1_13.Geom SourcePoly5 :=
  eulerSpace5 70 179613 133438 93 47 10

private instance instFiniteAnchorSpace70 : Module.Finite K1_13.Geom anchorSpace70 :=
  eulerSpace5_finite 70 179613 133438 93 47 10 (by decide)

private theorem finrank_anchorSpace70_ge :
    4944690945281 ≤ Module.finrank K1_13.Geom anchorSpace70 := by
  have h1 := finrank_eulerSpace5_ge 70 179613 133438 93 47 10 (by decide)
  have heq : anchorDimCheck24 =
      ∑ s ∈ Finset.range 94,
        (24 * ((70 * 179613 : ℤ) - 133438 * (s : ℤ)) * layerCard5 s 47 10 + layerIdx24 s 47 10) := by
    unfold anchorDimCheck24
    rw [fsum_zero_eq_sum_range]
    simp only [flayerCard5_eq, flayerIdx24_eq]
  have h2 : (24 * 4944690945281 : ℤ) ≤
      ∑ s ∈ Finset.range 94,
        (24 * ((70 * 179613 : ℤ) - 133438 * (s : ℤ)) * layerCard5 s 47 10 + layerIdx24 s 47 10) :=
    heq ▸ anchorDimCheck24_ge
  have h3 : (24 * 4944690945281 : ℤ) ≤ 24 * (Module.finrank K1_13.Geom anchorSpace70 : ℤ) :=
    h2.trans h1
  omega

private def anchorRow70 (w : K1.I → K1.K) (i : K1.I) :
    anchorSpace70 →ₗ[K1_13.Geom] Local5 :=
  (localConstraintAt 70 (K1_13.embed (K1.node i)) (K1_13.embed (w i))).domRestrict anchorSpace70

private theorem anchorRow70_rank (w : K1.I → K1.K) (i : K1.I) :
    Module.finrank K1_13.Geom (LinearMap.range (anchorRow70 w i)) ≤ 18840929 := by
  have h1 := euler_node_rank_le_5 70 179613 133438 93 47 10 (by decide) aCut70
    (K1_13.embed (K1.node i)) (K1_13.embed (w i))
  have heq : anchorRankCheck24 =
      ∑ s ∈ Finset.range 94, rowSum24 70 47 10 (min s 47) s (aCut70 s) := by
    unfold anchorRankCheck24
    rw [fsum_zero_eq_sum_range]
    simp only [frowSum24_eq]
  have h2 : ∑ s ∈ Finset.range 94, rowSum24 70 47 10 (min s 47) s (aCut70 s) ≤ 24 * 18840929 :=
    heq ▸ anchorRankCheck24_le
  have h3 : 24 * (Module.finrank K1_13.Geom (LinearMap.range (anchorRow70 w i)) : ℤ) ≤ 24 * 18840929 :=
    h1.trans h2
  omega

private theorem exists_local70 (w : K1.I → K1.K) :
    ∃ Q : anchorSpace70, Q ≠ 0 ∧ ∀ i : K1.I, anchorRow70 w i Q = 0 := by
  have hr : (∑ i : K1.I, Module.finrank K1_13.Geom (LinearMap.range (anchorRow70 w i))) ≤
      262144 * 18840929 := calc
    _ ≤ ∑ _ : K1.I, (18840929 : ℕ) := Finset.sum_le_sum fun i _ => anchorRow70_rank w i
    _ = 262144 * 18840929 := by simp
  have hroom : 262144 * 18840929 < Module.finrank K1_13.Geom anchorSpace70 :=
    anchorRoom.trans_le finrank_anchorSpace70_ge
  exact LinearMap.exists_ne_zero_of_sum_finrank_range_lt (anchorRow70 w) (hr.trans_lt hroom)

private theorem coeff_flatten5 (P : Row5) (m : Fin 5 →₀ ℕ) (i : ℕ) :
    ((MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).symm P).coeff (m.optionElim i) =
      (P.coeff m).coeff i := by
  rw [← MvPolynomial.optionEquivRight_coeff_coeff, AlgEquiv.apply_symm_apply]

/-- Exact `m_anc = 70` (`B_f = 93, J_f = 47, T₄ = 10`) anchor existence for `h ≤ 2367`. -/
theorem anchor70_exists {w Γ s} (hm : Messages6978 w Γ s) :
    ∃ P : Row5, P ≠ 0 ∧ P.totalDegree ≤ 93 ∧ K1_13.indexDegree P ≤ 47 ∧
      P.degreeOf 4 ≤ 10 ∧ ∀ γ ∈ Γ, K1_13.atJet P (K1_13.extend (s γ)) = 0 := by
  classical
  obtain ⟨Q, hQ, hloc⟩ := exists_local70 w
  let P : Row5 := MvPolynomial.optionEquivRight K1_13.Geom (Fin 5) Q.val
  have hP : P ≠ 0 := by
    intro h
    exact hQ (Subtype.ext ((MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).injective
      (h.trans (map_zero _).symm)))
  have hmem_box : ∀ m ∈ P.support,
      m.sum (fun _ a => a) ≤ 93 ∧ m.sum (fun i a => i.val * a) ≤ 47 ∧ m 4 ≤ 10 := by
    intro m hm_supp
    have hne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm_supp
    let d := (P.coeff m).natDegree
    have hdc : (P.coeff m).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    let u : SourceExp5 := m.optionElim d
    have hu : u ∈ Q.val.support := by
      rw [MvPolynomial.mem_support_iff]
      have hcf := coeff_flatten5 P m d
      rw [show (MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).symm P = Q.val from
        AlgEquiv.symm_apply_apply _ _] at hcf
      rw [hcf]
      exact hdc
    have helig : BoxEligible5 93 47 10 u := (Q.property hu).1
    have hdeg_eq : m.sum (fun _ a => a) = u.weight (jetDegreeWeight (d := 4)) := by
      rw [source_jetDegree5]
      simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
    have hidx_eq : m.sum (fun i a => i.val * a) = u.weight (jetDerivativeWeight (d := 4)) := by
      rw [source_jetDerivative5]
      simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
    have h4_eq : m 4 = u (some 4) := by simp [u]
    exact ⟨hdeg_eq ▸ helig.1, hidx_eq ▸ helig.2.1, h4_eq ▸ helig.2.2⟩
  have htot : P.totalDegree ≤ 93 := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m hm_supp
    exact (hmem_box m hm_supp).1
  have hidx : K1_13.indexDegree P ≤ 47 := by
    rw [K1_13.indexDegree, Finset.sup_le_iff]
    intro m hm_supp
    exact (hmem_box m hm_supp).2.1
  have hdeg4 : P.degreeOf 4 ≤ 10 := by
    rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
    intro m hm_supp
    exact (hmem_box m hm_supp).2.2
  refine ⟨P, hP, htot, hidx, hdeg4, ?_⟩
  intro γ hγ
  rw [atJet_unflatten5]
  obtain ⟨T, hTcard, hThits⟩ := hm.hits γ hγ
  have hSdeg : (K1_13.extend (s γ)).natDegree ≤ 133438 :=
    Polynomial.natDegree_map_le.trans (hm.degree γ hγ)
  have hspec_deg : (differentialSpecialization Q.val (K1_13.extend (s γ))).natDegree < 70 * 179613 := by
    have h1 := natDegree_differentialSpecialization_le Q.val (K1_13.extend (s γ)) hSdeg
    have h2 : differentialWeightedDegree 133438 Q.val ≤ 70 * 179613 - 1 := by
      rw [differentialWeightedDegree, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
      intro u hu
      have hlt : u.weight (differentialWeight (d := 4) 133438) < 70 * 179613 := (Q.property hu).2
      omega
    exact (h1.trans h2).trans_lt (by decide)
  have heval (i : K1.I) (hi : i ∈ T) :
      (K1_13.extend (s γ)).eval (K1_13.embed (K1.node i)) = K1_13.embed (w i) := by
    rw [K1_13.extend, Polynomial.eval_map, Polynomial.eval₂_hom, hThits i hi]
  exact eq_zero_of_natDegree_lt_mul_of_pow_X_sub_C_dvd_at_injOn
    (fun i => K1_13.embed (K1.node i)) T 70 179613
    ((RingHom.injective K1_13.embed).comp K1.node.injective).injOn hTcard
    (fun i hi => X_sub_C_pow_dvd_differentialSpecialization_of_contact
      Q.val (K1_13.extend (s γ)) (K1_13.embed (K1.node i)) (K1_13.embed (w i))
      (heval i hi) (hloc i))
    hspec_deg

end

end Koala6978.Jet4
