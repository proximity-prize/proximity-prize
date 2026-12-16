import ProximityPrize.SubmissionLower.Double90Debit
import ProximityPrize.SubmissionLower.Port79_21Bank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Koala6979.Part21
noncomputable section

open Polynomial Finset
open K1 (K I node)
open K1_13 (Geom Row embed extend jet atJet shiftJet OrderAt)
open K1_13_2 (SourceExponent Local topWeight toRow)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators
section Source

open PolynomialDifferential ReedSolomon.HiddenDerivative

/-- A translated term of X-degree at least the contact multiplicity contributes zero. -/
private theorem high_x (e : SourceExponent) (c : Geom) (he : 23992 ≤ e none) :
    localConstraintAt 23992 0 0 (MvPolynomial.monomial e c) = 0 := by
  change MvPolynomial.weightedTruncation (localContactWeight 3) 23992
    (MvPolynomial.bind₁ (unscaledLocalImage 3 0 0) (MvPolynomial.monomial e c)) = 0
  apply (MvPolynomial.weightedTruncation_eq_zero_iff _ _ _).mpr
  refine MvPolynomial.bind₁_mem_restrictWeightedOrder
    (w := fun v : JetVariable 3 => v.elim 1 (fun _ => 0)) ?_ ?_
  · intro v
    cases v with
    | none =>
      simpa only [unscaledLocalImage, map_zero, zero_add, Option.elim_none] using
        (MvPolynomial.X_mem_restrictWeightedOrder (R := Geom)
          (localContactWeight 3) (localT 3) (m := 1) (by rfl))
    | some j => simp
  · apply (MvPolynomial.monomial_mem_restrictWeightedOrder _ _ _ _).mpr
    exact Or.inl (by simpa only [Finsupp.weight_elim_one_zero] using he)

private abbrev Source := Source24000 agreement degreeCap
local instance degreeFact : Fact (3 < degreeCap) := ⟨by decide⟩

private def test (x y : Geom) : Source →ₗ[Geom] Local :=
  (localConstraintAt 23992 x y).domRestrict Source

/-- Finiteness is essential for comparing finranks to the unbounded-X test.
Every nontrivial translated column fits even at the new source cutoff. -/
private theorem test_finite (x y : Geom) :
    Module.Finite Geom ((localConstraintAt 23992 x y).domRestrict (space24000 cap24000)).range := by
  have hsub : ((localConstraintAt 23992 x y).domRestrict (space24000 cap24000)).range ≤
      (test 0 0).range := by
    rintro _ ⟨Q, rfl⟩
    let R := globalPointTranslation x y Q.1
    have hR : R ∈ space24000 cap24000 := translate24000 cap24000_antitone x y Q
    change localConstraintAt 23992 x y Q.1 ∈ _
    rw [localConstraintAt_eq_zero_globalPointTranslation]
    change localConstraintAt 23992 0 0 R ∈ _
    rw [congrArg (localConstraintAt 23992 0 0) R.as_sum, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    by_cases hx : e none < 23992
    · have hE : Eligible24000 cap24000 e := hR he
      have hg := hE.1
      have hw := weight_le_add_mul_totalJetDegree 133477 e
      change e.weight (differentialWeight 133477) ≤ e none + 133477 * e.weight jetDegreeWeight at hw
      have hc : e.weight (differentialWeight 133477) ≤ 23992 * 179526 - 1 := by omega
      have hm : MvPolynomial.monomial e (R.coeff e) ∈ Source :=
        (MvPolynomial.monomial_mem_restrictSupport Geom).mpr (Or.inl ⟨hE, hc⟩)
      exact ⟨⟨_, hm⟩, rfl⟩
    · rw [high_x _ _ (le_of_not_gt hx)]
      exact Submodule.zero_mem _
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

private theorem test_bound (x y : Geom) :
    Module.finrank Geom (test x y).range ≤ 12412918905648594830 := by
  letI := test_finite x y
  refine le_trans (Submodule.finrank_mono ?_) ((Double90.local_rank x y).trans Double90.total_debit)
  rintro _ ⟨Q, rfl⟩
  exact ⟨⟨Q.1, fun _ he => (Q.2 he).1⟩, rfl⟩

private def assemble {ι : Type} (f : ι → Source →ₗ[Geom] Local) :
    Source →ₗ[Geom] (ι → Local) := LinearMap.pi f

private def tests (w : I → K) : Source →ₗ[Geom] (I → Local) :=
  assemble fun i => test (embed (node i)) (embed (w i))

private theorem product_rank {ι : Type} [Fintype ι] (f : ι → Source →ₗ[Geom] Local) (r : ℕ)
    (hf : ∀ i, Module.finrank Geom (f i).range ≤ r) :
    Module.finrank Geom (assemble f).range ≤ Fintype.card ι * r := by
  let V (i : ι) := (f i).range
  let g : Source →ₗ[Geom] (∀ i, V i) := LinearMap.pi fun i => (f i).rangeRestrict
  let h : (∀ i, V i) →ₗ[Geom] (ι → Local) :=
    LinearMap.pi fun i => (V i).subtype.comp (LinearMap.proj i)
  have eq : assemble f = h.comp g := rfl
  rw [eq]
  calc
    _ ≤ Module.finrank Geom h.range := Submodule.finrank_mono (LinearMap.range_comp_le_range g h)
    _ ≤ Module.finrank Geom (∀ i, V i) := h.finrank_range_le
    _ = ∑ i, Module.finrank Geom (V i) := Module.finrank_pi_fintype Geom
    _ ≤ ∑ _ : ι, r := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem word_rank (w : I → K) :
    Module.finrank Geom (tests w).range ≤ 262144 * 12412918905648594830 := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  exact (product_rank (fun i : I => test (embed (node i)) (embed (w i)))
    12412918905648594830 (fun i => test_bound _ _)).trans_eq (congrArg (fun x => x * 12412918905648594830) hc)

private theorem kernel_rank (w : I → K) :
    sourceNeed ≤ Module.finrank Geom (tests w).ker := by
  have h := (tests w).finrank_range_add_finrank_ker
  have cols := exact_finrank24000 179526 133477 (by decide) (by decide) (by decide)
  have eq : Module.finrank Geom Source = 3278789415511437638852320 := cols
  rw [eq] at h
  have hr := word_rank w
  unfold sourceNeed
  omega

private theorem exponent_iff (a : ℕ) (m : JetExp) (k : ℕ) :
    SourceEligibleAD a degreeCap (m.optionElim k) ↔
      m ∈ jetExponents24000 ∧ k + wt m ≤ 23992 * a - 1 := by
  have g : (m.optionElim k).weight jetDegreeWeight = m.weight gradeWeight := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, gradeWeight]
  have j : (m.optionElim k).weight jetDerivativeWeight = m.weight oldWeight := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, jetDerivativeWeight, oldWeight]
  have top : (m.optionElim k).weight topWeight = m 3 := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, topWeight,
      Pi.single_apply, smul_eq_mul]
  have diff : (m.optionElim k).weight differentiated24000 = m 1 + m 2 + m 3 := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, differentiated24000]
  have jw : differentialWeight (d := 3) degreeCap =
      (fun v => v.elim 1 (fun i => degreeCap - i.val)) := by
    funext v
    cases v <;> rfl
  unfold SourceEligibleAD Eligible24000
  rw [g, j, top, diff, jw, Finsupp.weight_optionElim, one_mul]
  simp only [P0_9_2.weight_eq_sum m (fun i => degreeCap - i.val),
    jetExponents24000, Set.mem_setOf_eq, wt, Finsupp.optionElim_apply_some]

private theorem regroup (Q : Source) (m : JetExp) (hm : m ∈ (toRow Q.val).support) :
    m ∈ jetExponents24000 ∧ ((toRow Q.val).coeff m).natDegree + wt m < cutoff + 1 := by
  let k := ((toRow Q.val).coeff m).natDegree
  have hcoeff : Q.val.coeff (m.optionElim k) ≠ 0 := by
    rw [← MvPolynomial.optionEquivRight_coeff_coeff]
    change ((toRow Q.val).coeff m).coeff k ≠ 0
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm)
  have h := (exponent_iff agreement m k).mp
    (Q.property (MvPolynomial.mem_support_iff.mpr hcoeff))
  exact ⟨h.1, Nat.lt_succ_of_le h.2⟩

private theorem kernel_bank (w : I → K) (Q : (tests w).ker) :
    toRow Q.val.val ∈ bank w (cutoff + 1) := by
  refine ⟨fun m hm => (regroup Q.val m hm).1, fun m hm => (regroup Q.val m hm).2, ?_⟩
  intro i S hS
  rw [K1_13_2.atJet_toRow]
  have ha : SatisfiesLocalConstraints (d := 3) 23992 (embed (node i)) (embed (w i)) Q.val.val :=
    congrFun (LinearMap.mem_ker.mp Q.property) i
  exact P0_9_2.pointContact _ _ _ S hS ha

/-- The contact bank receives the entire kernel by the injective regrouping of X. -/
theorem bank_rank (w : I → K) :
    sourceNeed ≤ Module.finrank Geom (bank w (cutoff + 1)) := by
  let f : (tests w).ker →ₗ[Geom] Row 4 :=
    toRow.toLinearMap.comp (Source.subtype.comp (tests w).ker.subtype)
  let g := f.codRestrict (bank w (cutoff + 1)) (kernel_bank w)
  apply (kernel_rank w).trans
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  intro P Q h
  apply Subtype.ext
  apply Subtype.ext
  exact toRow.injective (congrArg Subtype.val h)

end Source

#print axioms bank_rank
end
end Koala6979.Part21
