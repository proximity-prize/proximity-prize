import ProximityPrize.SubmissionLower.Z6969Pack0795

/-! The highest derivative chart is linear after specializing the two labels.
Recover each decoder by interpolation at shifted indeterminates. A common
denominator then uses one separant per interpolation point. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7029.LinearChart

noncomputable section
open K1 K1_10_2 MvPolynomial
open K1_10_2_1 (specialize eval_specialize specialize_pderiv)
open K1_10_2_2 (received received_degree dy dy_degree)
open scoped Polynomial BigOperators

abbrev atLabel (γ : K) := specialize (Polynomial.C γ) (Polynomial.C (γ ^ p))
private abbrev inc : (Polynomial K) →+* Frac := algebraMap (Polynomial K) Frac
private abbrev liftK : K →+* Frac := inc.comp Polynomial.C
private abbrev shift (x : K) : (Polynomial K) →+* Frac :=
  inc.comp (Polynomial.taylorAlgHom x).toRingHom

private theorem shift_inj (x : K) : Function.Injective (shift x) :=
  (IsFractionRing.injective (Polynomial K) Frac).comp (Polynomial.taylor_injective x)

private theorem shift_const (x a : K) : shift x (Polynomial.C a) = liftK a := by
  change inc (Polynomial.taylor x (Polynomial.C a)) = _
  rw [Polynomial.taylor_C]
  rfl

private def sample (j : I) : Frac := inc (Polynomial.X + Polynomial.C (node j))

private theorem sample_inj : Function.Injective sample := by
  intro i j he
  apply node.injective
  apply Polynomial.C_injective
  exact add_left_cancel ((IsFractionRing.injective (Polynomial K) Frac) he)

private theorem sample_value (P : Polynomial K) (j : I) :
    (P.map liftK).eval (sample j) = shift (node j) P := by
  have h : shift (node j) Polynomial.X = sample j := by
    change inc (Polynomial.taylor _ Polynomial.X) = _
    rw [Polynomial.taylor_X]; rfl
  rw [← h, Polynomial.eval_map]
  have hm : (shift (node j)).comp Polynomial.C = liftK := by
    ext x
    exact shift_const (node j) x
  simpa only [hm, Polynomial.eval₂_C_X] using
    (Polynomial.hom_eval₂ P Polynomial.C (shift (node j)) Polynomial.X).symm

private def moved (g : Row) (j : I) : GenericRow := MvPolynomial.map (shift (node j)) g

private theorem moved_degree (g : Row) (j : I) : (moved g j).totalDegree ≤ g.totalDegree := by
  rw [totalDegree_eq, totalDegree_eq]
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ g)

private theorem moved_at (g : Row) (j : I) (s t : K) (P : Polynomial K) :
    MvPolynomial.eval (![inc P, liftK s, liftK t]) (moved g j) =
      ((specialize (Polynomial.C s) (Polynomial.C t) g).map (shift (node j))).eval (inc P) := by
  have hh : (MvPolynomial.eval (![inc P, liftK s, liftK t])).comp (MvPolynomial.map (shift (node j))) =
      (Polynomial.evalRingHom (inc P)).comp ((Polynomial.mapRingHom (shift (node j))).comp (specialize (Polynomial.C s) (Polynomial.C t))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [specialize]
    · intro i
      fin_cases i <;> simp [specialize, shift_const]
  exact RingHom.congr_fun hh g

private theorem moved_value (g : Row) (j : I) (γ : K) (P : Polynomial K) :
    MvPolynomial.eval (point γ P) (moved g j) =
      ((atLabel γ g).map (shift (node j))).eval (inc P) := by
  have hp : point γ P = ![inc P, liftK γ, liftK (γ ^ p)] := by
    funext i
    fin_cases i <;> rfl
  rw [hp]
  exact moved_at g j γ (γ ^ p) P

private def den (g : Row) (j : I) := moved (dy g) j
private def num (g : Row) (j : I) := den g j * MvPolynomial.X 0 - moved g j

private theorem pointwise (g : Row) (γ : K) (P : Polynomial K)
    (hr : RegularRoot g γ P) (hlin : (atLabel γ g).natDegree ≤ 1) (j : I) :
    MvPolynomial.eval (point γ P) (den g j) ≠ 0 ∧
      MvPolynomial.eval (point γ P) (num g j) =
      MvPolynomial.eval (point γ P) (den g j) * (P.map liftK).eval (sample j) := by
  obtain ⟨a,b,he⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hlin
  have hd : atLabel γ (dy g) = Polynomial.C a := by
    unfold dy atLabel
    rw [specialize_pderiv, he]
    simp
  have hroot : (atLabel γ g).eval P = 0 := by
    rw [atLabel, eval_specialize]
    exact hr.1
  have hreg : (atLabel γ (dy g)).eval P ≠ 0 := by
    rw [atLabel, eval_specialize]
    exact hr.2
  rw [hd, Polynomial.eval_C] at hreg
  rw [he, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_C] at hroot
  have hdv : MvPolynomial.eval (point γ P) (den g j) = shift (node j) a := by
    rw [den, moved_value, hd, Polynomial.map_C, Polynomial.eval_C]
  rw [hdv]
  refine ⟨(map_ne_zero_iff _ (shift_inj _)).mpr hreg, ?_⟩
  rw [num, map_sub, map_mul, hdv, MvPolynomial.eval_X, moved_value, he, sample_value]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hz := congrArg (shift (node j)) hroot
  rw [map_add, map_mul, map_zero] at hz
  change shift (node j) a * inc P - _ = _
  linear_combination -hz

private def weightAt (S : Finset I) (i j : I) : Frac :=
  (Lagrange.basis S sample j).eval (liftK (node i))

private theorem interpolate (S : Finset I) (P : Polynomial K)
    (hP : P.degree < (S.card : ℕ)) (i : I) :
    (∑ j ∈ S, (P.map liftK).eval (sample j) * weightAt S i j) = liftK (P.eval (node i)) := by
  have he := Lagrange.eq_interpolate (s := S) sample_inj.injOn
    (lt_of_le_of_lt (Polynomial.degree_map_le (f := liftK)) hP)
  rw [Lagrange.interpolate_apply] at he
  have hv := congrArg (Polynomial.evalRingHom (liftK (node i))) he
  rw [map_sum] at hv
  simpa only [weightAt, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_map_apply] using hv.symm

private def denominator (S : Finset I) (g : Row) : GenericRow :=
  ∏ j ∈ S, den g j

private def top (S : Finset I) (g : Row) (i : I) : GenericRow :=
  ∑ j ∈ S, denominator (S.erase j) g * num g j * MvPolynomial.C (weightAt S i j)

def linearCut (S : Finset I) (u : Words) (g : Row) (i : I) : GenericRow :=
  top S g i - denominator S g * received u i

private theorem denominator_degree {g : Row} {d : ℕ} (hg : g.totalDegree ≤ d + 1)
    (S : Finset I) : (denominator S g).totalDegree ≤ S.card * d := by
  refine (totalDegree_finsetProd S (den g)).trans ?_
  rw [← Finset.sum_const_nat (s := S) (m := d) (f := fun _ => d) (by intros; rfl)]
  exact Finset.sum_le_sum fun j _ => (moved_degree (dy g) j).trans
    (by have ht := dy_degree g; omega)

theorem linearCut_degree {g : Row} {d : ℕ} (hg : g.totalDegree ≤ d + 1)
    (S : Finset I) (u : Words) (i : I) :
    (linearCut S u g i).totalDegree ≤ S.card * d + 1 := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro j hj
    have hnum : (num g j).totalDegree ≤ d + 1 := by
      apply (totalDegree_sub _ _).trans
      apply max_le _ ((moved_degree g j).trans hg)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      exact Nat.add_le_add_right ((moved_degree (dy g) j).trans (by have := dy_degree g; omega)) 1
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, add_zero]
    apply (totalDegree_mul _ _).trans
    have hc := congrArg (fun n => n * d) (Finset.card_erase_add_one hj)
    simp only [Nat.add_mul, one_mul] at hc
    have hden := denominator_degree hg (S.erase j)
    omega
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (denominator_degree hg S) (received_degree u i))

theorem eval_linearCut (S : Finset I) (u : Words) (g : Row) (γ : K) (P : Polynomial K)
    (hr : RegularRoot g γ P) (hlin : (atLabel γ g).natDegree ≤ 1)
    (hP : P.degree < (S.card : ℕ)) (i : I) :
    MvPolynomial.eval (point γ P) (linearCut S u g i) = 0 ↔
      P.eval (node i) = u 0 i + γ * u 1 i := by
  let ev := MvPolynomial.eval (point γ P)
  have hn : ev (denominator S g) ≠ 0 := by
    rw [denominator, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => (pointwise g γ P hr hlin j).1
  have ht : ev (top S g i) = ev (denominator S g) * liftK (P.eval (node i)) := by
    rw [top, map_sum, ← interpolate S P hP, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have he : denominator (S.erase j) g * den g j = denominator S g := S.prod_erase_mul _ hj
    have hv := (pointwise g γ P hr hlin j).2
    change ev (num g j) = ev (den g j) * _ at hv
    have hC : ev (MvPolynomial.C (weightAt S i j)) = weightAt S i j := MvPolynomial.eval_C _
    rw [map_mul, map_mul, hC, hv, ← he, map_mul]
    ring
  have hreceived : ev (received u i) = liftK (u 0 i + γ * u 1 i) := by
    dsimp only [ev]
    simp only [received, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      show point γ P 1 = liftK γ from rfl]
  change ev (linearCut S u g i) = 0 ↔ _
  rw [linearCut, map_sub, map_mul, ht, hreceived, ← mul_sub, mul_eq_zero, or_iff_right hn,
    sub_eq_zero]
  exact liftK.injective.eq_iff

end
end Koala7029.LinearChart
