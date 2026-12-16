import ProximityPrize.SubmissionLower.Link09Height

/-! The residual pair and the lower ideal conversion from the independent
69.79 construction. The concrete estimates are now in Height2415. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Koala6979.Finish14
section ContactElimRay79
noncomputable section
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair toGeneric
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open Koala6971.HeightContact (seed_motion)
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

/-- The output still records the coprime residual pair, the exact padded
degrees, and the two alternatives at every retained label. -/
def Contact (Γ : Finset K) (s : K → Polynomial K) (r : ℕ) : Prop :=
    ∃ (book : Finset K) (Q : Lower) (F G : GenericRow) (J : PaddedPair27 F G),
      book ⊆ Γ ∧ book.card ≤ 59600 ∧ Q ≠ 0 ∧ Q.totalDegree ≤ 332 ∧
      MvPolynomial.weightedTotalDegree Fin.val Q ≤ 104 ∧ IsRelPrime F G ∧
      ∀ γ ∈ Γ, γ ∉ book → MvPolynomial.eval (trajectory (extend (s γ))) Q = 0 ∨
        LowerOrder (seedResultant27 (pad F J.a) (pad G J.b))
          (trajectory (extend (s γ))) r


/-- One seed book works simultaneously for every large irreducible head factor.
The exceptional lower equation may depend on the head factor. -/
def Strong87 (Γ : Finset K) (s : K → Polynomial K) (allow lo k : ℕ) : Prop :=
  ∃ E ⊆ Γ, E.card ≤ 59600 ∧
  ∀ g : MvPolynomial (Fin 4) GenericX, Irreducible g →
    lo ≤ g.totalDegree → 8*g.totalDegree+20*g.degreeOf 3≤364 →
    (MvPolynomial.weightedTotalDegree Fin.val g≤11 ∨ g.totalDegree≤12) →
    MvPolynomial.weightedTotalDegree Fin.val g ≤ 12 → 0 < g.degreeOf 3 →
    ∃ Q R : Lower, Q ≠ 0 ∧ R ≠ 0 ∧
      Q.totalDegree ≤ 452 ∧ MvPolynomial.weightedTotalDegree Fin.val Q ≤ 160 ∧
      R.totalDegree ≤ 166649800 ∧ MvPolynomial.weightedTotalDegree Fin.val R ≤ 56350000 ∧
      (∃ top : Bool, Q.totalDegree ≤ commonTotalAt allow g.totalDegree (g.weightedTotalDegree Fin.val) top ∧
        MvPolynomial.weightedTotalDegree Fin.val Q ≤ commonIndexAt allow (g.weightedTotalDegree Fin.val) top) ∧
      ∀ a ∈ Γ, a ∉ E →
        MvPolynomial.eval (fun i => inclX (jet (extend (s a)) i)) g = 0 →
          MvPolynomial.eval (trajectory (extend (s a))) Q = 0 ∨
            LowerOrder R (trajectory (extend (s a))) k

section Translation
open MvPolynomial
private theorem products (M : Ideal Lower) (t : Fin 3 → Lower)
    (ht : ∀ i, t i ∈ M) (e : Fin 3 →₀ ℕ) (A : Finset (Fin 3)) :
    (∏ i ∈ A, t i ^ e i) ∈ M ^ (∑ i ∈ A, e i) := by
  induction A using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert i A hi ih =>
    rw [prod_insert hi,sum_insert hi,pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ht i) (e i)) ih

theorem lower_order_mem {R : Lower} {y : Fin 3 → GenericX} {d : ℕ}
    (ho : LowerOrder R y d) : R ∈ RingHom.ker (MvPolynomial.eval y) ^ d := by
  let ψ := K1_13_4.translate (-y)
  let T := K1_13_4.translate y R
  have hψ : ψ.comp (K1_13_4.translate y) = RingHom.id Lower := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ,K1_13_4.translate]
    · intro i
      simp [ψ,K1_13_4.translate,add_assoc]
  have he : ψ T = R := DFunLike.congr_fun hψ R
  have hx (i : Fin 3) : ψ (MvPolynomial.X i) ∈ RingHom.ker (MvPolynomial.eval y) := by
    rw [RingHom.mem_ker]
    simp [ψ,K1_13_4.translate]
  rw [← he, MvPolynomial.as_sum T, map_sum]
  apply Ideal.sum_mem
  intro e hm
  refine Ideal.pow_le_pow_right (ho e hm) ?_
  rw [MvPolynomial.monomial_eq, map_mul]
  apply Ideal.mul_mem_left
  simp only [Finsupp.prod,map_prod,map_pow]
  exact products _ (fun i => ψ (MvPolynomial.X i)) hx e e.support

end Translation


#print axioms lower_order_mem
end
end ContactElimRay79
end Koala6979.Finish14
