import ProximityPrize.SubmissionLower.Port79_21Contact
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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
/-- The physical weight at the longer Taylor length is controlled on generators. -/
theorem generator_weight {w : I → K} {r : ℕ} {P : Row 4} (hp : P ∈ bank w (limit r)) :
    K1_13.TrueWeightLE P 4315441919 := by
  intro m hm
  have hb : m.weight gradeWeight ≤ 32160 := (hp.1 m hm).1
  have hw : (P.coeff m).natDegree + wt m < 4308624000 :=
    (hp.2.1 m hm).trans_le (Nat.sub_le _ _)
  rw [P0_9_2.weight_eq_sum m gradeWeight] at hb
  unfold wt at hw
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hb
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Fin.sum_univ_four, gradeWeight, one_mul] at hb
  rw [Fin.sum_univ_four] at hw ⊢
  change (P.coeff m).natDegree +
    (133460*m 0 + 133459*m 1 + 133458*m 2 + 133457*m 3) < 4308624000 at hw
  change (P.coeff m).natDegree +
    (133671*m 0 + 133670*m 1 + 133669*m 2 + 133668*m 3) ≤ 4315441919
  omega

theorem generator_weight_deep {w : I → K} {P : Row 4} (hp : P ∈ bank w (limit 290)) :
    K1_13.TrueWeightLE P 4315263839 := by
  intro m hm
  have hb : m.weight gradeWeight ≤ 32160 := (hp.1 m hm).1
  have hw : (P.coeff m).natDegree + wt m < 4295309770 :=
    hp.2.1 m hm
  rw [P0_9_2.weight_eq_sum m gradeWeight] at hb
  unfold wt at hw
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hb
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Fin.sum_univ_four, gradeWeight, one_mul] at hb
  rw [Fin.sum_univ_four] at hw ⊢
  change (P.coeff m).natDegree +
    (133460*m 0 + 133459*m 1 + 133458*m 2 + 133457*m 3) < 4295309770 at hw
  change (P.coeff m).natDegree +
    (133671*m 0 + 133670*m 1 + 133669*m 2 + 133668*m 3) ≤ 4315263839
  omega

theorem generator_shape {w : I → K} {t : ℕ} {P : Row 4} (hp : P ∈ bank w t) :
    K1_13.InBox (K1_13.shape P) ⟨32160, 13920, 4320⟩ := by
  refine ⟨Finset.sup_le ?_, Finset.sup_le ?_, MvPolynomial.degreeOf_le_iff.mpr ?_⟩
  · intro m hm
    have hb : m.weight gradeWeight ≤ 32160 := (hp.1 m hm).1
    rw [P0_9_2.weight_eq_sum m gradeWeight] at hb
    simpa only [gradeWeight, one_mul] using hb
  · intro m hm
    have hj : m.weight oldWeight ≤ 13920 := (hp.1 m hm).2.1
    rw [P0_9_2.weight_eq_sum m oldWeight] at hj
    exact hj
  · intro m hm
    exact (hp.1 m hm).2.2.1

/-- The mass exceeds the capacity of the first 289 layers. -/
theorem deep_generator (w : I → K) :
    ∃ P : Row 4, P ≠ 0 ∧ P ∈ bank w (limit 290) ∧ generic P ∈ U w 290 := by
  classical
  by_contra hn
  have hz : U w 290 = ⊥ := by
    unfold U spanAt
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨P, rfl⟩
    have h0 : P.val = 0 := by
      by_contra hne
      exact hn ⟨P.val, hne, P.property, generator_mem P.property⟩
    change generic P.val = 0
    rw [h0, map_zero]
  have hu (r : ℕ) : Module.finrank GenericField (U w r) ≤ if r ≤ 289 then slots else 0 := by
    split
    · exact dim_le w r
    · rename_i h
      have he : U w r = ⊥ := le_bot_iff.mp ((nested w (show 290 ≤ r by omega)).trans hz.le)
      rw [he, finrank_bot]
  have h := (layer_mass w).trans (Finset.sum_le_sum fun r _ => hu r)
  rw [← Finset.sum_filter] at h
  have he : (Finset.Icc 1 layers).filter (fun r => r ≤ 289) = Finset.Icc 1 289 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, layers]
    omega
  rw [he, Finset.sum_const, Nat.card_Icc, smul_eq_mul] at h
  exact (by decide : ¬ mass ≤ (289 + 1 - 1) * slots) h

/-- The only facts needed from a mark are the scalar degree and its hits. -/
def Good (w : I → K) (Γ : Finset K) (s : K → Polynomial K) : Prop :=
  ∀ γ ∈ Γ, (s γ).natDegree ≤ degreeCap ∧
    ∃ A : Finset I, agreement ≤ A.card ∧ ∀ i ∈ A, (s γ).eval (node i) = w i

theorem good_of_family2389 {cap : ℕ} {u : P1.Words} {del : Finset I} {Γ : Finset K}
    {M : P1.ModelAt cap u del} (F : P1.FamilyAt 179526 M Γ) (h : M.overhead ≤ 2389) :
    Good M.word Γ F.scalar := by
  intro γ hγ
  let b := F.mark γ hγ
  refine ⟨?_, b.bad.support, b.bad.agreement, b.scalar_hits⟩
  rcases b.scalar_degree with hz | hd
  · simp [hz]
  · change ((F.scalar γ).natDegree : ℤ) ≤ 131071 + M.overhead at hd
    change (F.scalar γ).natDegree ≤ 133460
    omega

/-- The original entry point is still used by the shorter prefix. -/
theorem good_of_family {cap : ℕ} {u : P1.Words} {del : Finset I} {Γ : Finset K}
    {M : P1.ModelAt cap u del} (F : P1.FamilyAt 179526 M Γ) (h : M.overhead ≤ 2368) :
    Good M.word Γ F.scalar :=
  good_of_family2389 F (h.trans (by decide))

variable {w : I → K} {Γ : Finset K} {s : K → Polynomial K}

theorem simultaneous (h : Good w Γ s) {r : ℕ} {Q : Jets} (hQ : Q ∈ U w r) :
    ∀ γ ∈ Γ, GenericOrder Q (extend (s γ)) r := by
  intro γ hγ
  obtain ⟨hd, A, ha, hh⟩ := h γ hγ
  refine layer_order (Polynomial.natDegree_map_le.trans hd) ha ?_ hQ
  intro i hi
  change ((s γ).map embed).eval (embed (node i)) = embed (w i)
  rw [Polynomial.eval_map_apply, hh i hi]

theorem generator_order (h : Good w Γ s) {r : ℕ} {P : Row 4} (hP : P ∈ bank w (limit r)) :
    ∀ γ ∈ Γ, OrderAt P (extend (s γ)) r :=
  fun γ hγ => (generic_order_iff _ _ _).mp
    (simultaneous h (r := r) (generator_mem hP) γ hγ)

/-- Clearing denominators preserves all marked orders and the exact support.
No bound on the X-degree of the cleared combination is required. -/
theorem clear_layer (h : Good w Γ s) {r : ℕ} {Q : Jets} (hQ : Q ∈ U w r) (hne : Q ≠ 0) :
    ∃ P : Row 4, P ≠ 0 ∧ P.support = Q.support ∧
      (∃ c : Polynomial Geom, c ≠ 0 ∧ generic P = MvPolynomial.C (coeffMap c) * Q) ∧
      ∀ γ ∈ Γ, OrderAt P (extend (s γ)) r := by
  classical
  obtain ⟨p, _, _, hs⟩ := generator_basis w r
  have hmem := hQ
  rw [← hs, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨a, ha⟩ := hmem
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial Geom)) a
  choose b hb using hd
  have hn : (d : Polynomial Geom) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  have hd' : coeffMap (d : Polynomial Geom) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hn
  let P : Row 4 := ∑ i, MvPolynomial.C (b i) * p i
  have eq : generic P = MvPolynomial.C (coeffMap d.val) * Q := by
    simp only [P, generic, map_sum, map_mul, MvPolynomial.map_C]
    rw [← ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : coeffMap (b i) = coeffMap d.val * a i := by
      simpa only [Algebra.smul_def] using hb i
    simp only [generic, hi, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul, mul_assoc]
  have hP : P ≠ 0 := by
    intro hz
    rw [hz, map_zero] at eq
    exact mul_ne_zero (by simpa only [ne_eq, MvPolynomial.C_eq_zero] using hd') hne eq.symm
  refine ⟨P, hP, ?_, ⟨d.val, hn, eq⟩, ?_⟩
  · rw [← generic_support P, eq]
    ext m
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero,
      hd', false_or]
  · intro γ hγ
    apply (generic_order_iff _ _ _).mp
    refine simultaneous h ?_ γ hγ
    rw [eq, ← MvPolynomial.smul_eq_C_mul]
    exact (U w r).smul_mem _ hQ


#print axioms clear_layer
end
end Koala6979.Part21
