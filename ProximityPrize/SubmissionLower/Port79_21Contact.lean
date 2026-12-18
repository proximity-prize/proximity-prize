import ProximityPrize.SubmissionLower.Port79_21Symbols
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

section ContactOrder

open K1_13_3_1 (line eval_line order_of_locator_lines line_contacts_zero)

/-- The coefficient of the parameter to degree j spends at most j extra widths. -/
private def LineBound (F : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (F.coeff j).natDegree ≤ b + width * j

private theorem line_mul {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : LineBound F a) (hG : LineBound G b) : LineBound (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro uv huv
  have he : uv.1 + uv.2 = j := Finset.mem_antidiagonal.mp huv
  refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hF uv.1) (hG uv.2)).trans ?_)
  rw [← he, Nat.mul_add]
  omega

private theorem line_one : LineBound 1 0 := by
  intro j
  rw [Polynomial.coeff_one]
  split <;> simp

private theorem line_power {F : Polynomial (Polynomial Geom)} {b : ℕ}
    (hF : LineBound F b) (n : ℕ) : LineBound (F ^ n) (b * n) := by
  induction n with
  | zero => simpa only [pow_zero, Nat.mul_zero] using line_one
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact line_mul ih hF

private theorem line_product (s : Finset (Fin 4))
    (F : Fin 4 → Polynomial (Polynomial Geom)) (b : Fin 4 → ℕ)
    (hF : ∀ i, LineBound (F i) (b i)) :
    LineBound (∏ i ∈ s, F i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using line_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact line_mul (hF i) ih

private theorem line_factor {S V : Polynomial Geom} (hS : S.natDegree ≤ degreeCap)
    (hV : V.natDegree ≤ agreement + 3) (i : Fin 4) :
    LineBound (Polynomial.C (jet S i) + Polynomial.C (jet V i) * Polynomial.X)
      (degreeCap - i.val) := by
  have h0 : (jet S i).natDegree ≤ degreeCap - i.val :=
    (Polynomial.natDegree_hasseDeriv_le S i.val).trans (Nat.sub_le_sub_right hS _)
  have h1 : (jet V i).natDegree ≤ degreeCap - i.val + width := by
    refine (Polynomial.natDegree_hasseDeriv_le V i.val).trans ((Nat.sub_le_sub_right hV _).trans ?_)
    have hi : i.val < 4 := i.isLt
    change 179254 + 3 - i.val ≤ 132615 - i.val + 46642
    omega
  intro j
  rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
  by_cases hz : j = 0
  · simpa [hz] using h0
  · by_cases ho : j = 1
    · simpa [ho] using h1
    · simp [hz, ho]

theorem line_degree {P : Row 4} {r : ℕ} (hw : Bounded (limit r) P)
    {S V : Polynomial Geom} (hS : S.natDegree ≤ degreeCap)
    (hV : V.natDegree ≤ agreement + 3) {j : ℕ} (hj : j < r) :
    ((line P S V).coeff j).natDegree ≤ cutoff := by
  classical
  rw [line, MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  let F := fun i : Fin 4 => Polynomial.C (jet S i) + Polynomial.C (jet V i) * Polynomial.X
  have hc : LineBound (Polynomial.C (P.coeff m)) (P.coeff m).natDegree := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp [Polynomial.coeff_C, hk]
  have hprod : LineBound (∏ i ∈ m.support, F i ^ m i) (wt m) :=
    line_product m.support (fun i => F i ^ m i) (fun i => (degreeCap - i.val) * m i)
      (fun i => line_power (line_factor hS hV i) (m i))
  refine (line_mul hc hprod j).trans ?_
  have hb : (P.coeff m).natDegree + wt m < 4302096000 - (r-1) * 46642 := hw m hm
  change (P.coeff m).natDegree + wt m + 46642 * j ≤ 4302095999
  omega

/-- Cubic perturbations times the locator preserve all selected hits. Their
first r coefficients vanish, which controls the full four-variable shift. -/
theorem order_of_contact {w : I → K} {r : ℕ} {P : Row 4}
    (hw : Bounded (limit r) P) (hc : Contact w P)
    {S : Polynomial Geom} (hS : S.natDegree ≤ degreeCap)
    {H : Finset I} (hH : agreement ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S r := by
  classical
  obtain ⟨A, hsub, hcard⟩ := Finset.exists_subset_card_eq hH
  let x := fun i : I => embed (node i)
  let L : Polynomial Geom := ∏ i ∈ A, (Polynomial.X - Polynomial.C (x i))
  have hmon : L.Monic := Polynomial.monic_prod_of_monic A _ fun i _ =>
    Polynomial.monic_X_sub_C (x i)
  have hdeg : L.natDegree = agreement := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (x i))]
    simp [hcard]
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp ProximityPrize.Benchmark.IRSProfile.domain.injective
  apply order_of_locator_lines P S L hmon.ne_zero
  intro V hV j hj
  have hLV : (L * V).natDegree ≤ agreement + 3 :=
    Polynomial.natDegree_mul_le.trans (by rw [hdeg]; exact Nat.add_le_add_left hV _)
  refine line_contacts_zero (line P S (L * V)) A x hx 24000 ?_ j ?_
  · intro i hi c
    rw [eval_line]
    apply hc
    have hz : L.eval (x i) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hi (by simp)
    have hl : (L * V).eval (embed (node i)) = 0 := by
      change (L * V).eval (x i) = 0
      rw [Polynomial.eval_mul, hz, zero_mul]
    rw [Polynomial.eval_add, Polynomial.eval_smul, hl, smul_zero, add_zero]
    exact hits i (hsub hi)
  · rw [hcard]
    exact (line_degree hw hS hLV hj).trans_lt (by decide)

/-- Translation in all four jet coordinates, over the function field itself. -/
def translate (S : Polynomial Geom) : Jets →ₗ[GenericField] Jets :=
  (MvPolynomial.aeval (fun i : Fin 4 =>
    MvPolynomial.X i + MvPolynomial.C (coeffMap (jet S i)))).toLinearMap

def GenericOrder (Q : Jets) (S : Polynomial Geom) (r : ℕ) : Prop :=
  ∀ m ∈ (translate S Q).support, r ≤ m.sum (fun _ a => a)

theorem translate_generic (P : Row 4) (S : Polynomial Geom) :
    translate S (generic P) = generic (shiftJet P S) := by
  change MvPolynomial.eval₂ MvPolynomial.C
      (fun i : Fin 4 => MvPolynomial.X i + MvPolynomial.C (coeffMap (jet S i)))
      (MvPolynomial.map coeffMap P) = MvPolynomial.map coeffMap (shiftJet P S)
  rw [MvPolynomial.eval₂_map, shiftJet, MvPolynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun c => by simp
  · funext i
    simp [MvPolynomial.map_X, MvPolynomial.map_C]

theorem generic_support (P : Row 4) : (generic P).support = P.support := by
  ext m
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, generic,
    MvPolynomial.coeff_map]
  exact (map_ne_zero_iff coeffMap (IsFractionRing.injective (Polynomial Geom) GenericField))

theorem generic_order_iff (P : Row 4) (S : Polynomial Geom) (r : ℕ) :
    GenericOrder (generic P) S r ↔ OrderAt P S r := by
  unfold GenericOrder OrderAt
  rw [translate_generic, generic_support]

theorem layer_order {w : I → K} {r : ℕ} {S : Polynomial Geom} (hS : S.natDegree ≤ degreeCap)
    {H : Finset I} (hH : agreement ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i))
    {Q : Jets} (hQ : Q ∈ U w r) : GenericOrder Q S r := by
  unfold U spanAt at hQ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨P, rfl⟩
    exact (generic_order_iff _ _ _).2
      (order_of_contact P.property.2.1 P.property.2.2 hS hH hits)
  · intro m hm
    simp at hm
  · intro P R _ _ hP hR m hm
    rw [map_add] at hm
    exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hP m) (hR m)
  · intro c P _ hP m hm
    rw [map_smul] at hm
    exact hP m (MvPolynomial.support_smul hm)

end ContactOrder


#print axioms layer_order
end
end Koala6979.Part21
