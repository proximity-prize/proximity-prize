import ProximityPrize.SubmissionLower.Z6969Pack0795

set_option Elab.async false
/-! Rank-three parameter bank. -/

set_option autoImplicit true
section
namespace P1_3At7000
noncomputable section
open P1 Polynomial
def leftCoeff {u T R D} (B : RankThree u T R D) (l : Fin 2) : (Polynomial K) :=
  B.a * (B.β l).map twist
abbrev Plane := K1_10.Plane
abbrev Adjugate := K1_10.Adjugate
inductive Bank where
  | st
  | ts
def Bank.first : Bank → ℕ
  | .st => 26
  | .ts => 26
def Bank.second : Bank → ℕ
  | .st => 26
  | .ts => 26
structure ScalarSource (bank : Bank) where
  poly : MvPolynomial (Fin 2) K1_10.SeedPoly
  nonzero : poly ≠ 0
  y_degree : poly.degreeOf 1 ≤ 5
  s_degree : ∀ e ∈ poly.support, (poly.coeff e).degreeOf 0 ≤ bank.first + 5
  t_degree : ∀ e ∈ poly.support, (poly.coeff e).degreeOf 1 ≤ bank.second
  total : ∀ e ∈ poly.support, e 1 + (poly.coeff e).totalDegree ≤ 57
def ScalarSource.atLabel {bank} (A : ScalarSource bank) (γ : K) : MvPolynomial (Fin 2) K :=
  A.poly.map (MvPolynomial.eval ![γ, γ ^ p])
def ScalarSource.atDecoder {bank} (A : ScalarSource bank) (γ : K) (P : (Polynomial K)) : (Polynomial K) :=
  MvPolynomial.aeval ![Polynomial.X, P] (A.atLabel γ)
abbrev cutDegree : ℕ := (2 * (k - 1) - 1) * (57 - 1) + 1
def incidenceRatio : ℚ :=
  (((blockLength - (k - 1)) * cutDegree : ℕ) : ℚ) / ((agreement - (k - 1) : ℕ) : ℚ)
def Bank.graphFee (bank : Bank) : ℕ := bank.first + 5 + p * bank.second
end
end P1_3At7000
end
section
namespace P1_3At7000
noncomputable section
open P1
open scoped BigOperators
open P0_6 (sum_rows ceil_sq_div_eq)
theorem jet_quotient (bank : Bank) :
    K1_10.jetDim 4 bank.first bank.second -
      K1_10.jetDim 3 (bank.first - 1) (bank.second - 1) = 7275 := by
  cases bank <;> decide +kernel
end
end P1_3At7000
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
namespace P1_3_1At7000
noncomputable section
open MvPolynomial K1_11
open K1_10_1 (Contacts relationBounds)
open P0_6_1 (exists_kernel_outside)
abbrev Multipliers (F : Type*) [Field F] (bank : P1_3At7000.Bank) :=
  JetSpace F 2 (bank.first - 1) (bank.second - 1)
variable {F : Type*} [Field F] {N : ℕ} {L : MvPolynomial (Fin 5) F}
variable (bank : P1_3At7000.Bank) (C : Contacts N L) {h : ℕ}
    (hdeg : ∀ j, L.weightedTotalDegree (sourceWeights 131071 j) = relationBounds h j)
private theorem first_sub_add (b : P1_3At7000.Bank) : b.first - 1 + 1 = b.first := by cases b <;> rfl
private theorem second_sub_add (b : P1_3At7000.Bank) : b.second - 1 + 1 = b.second := by cases b <;> rfl
def localMultiply (i : Fin N) : Multipliers F bank →ₗ[F] JetSpace F 3 bank.first bank.second where
  toFun Q := ⟨weightedTruncation contactWeight 4 (C.shifted i L * Q.val), by
    simpa only [first_sub_add, second_sub_add] using
      truncated_mul_mem_jet 2 (bank.first - 1) (bank.second - 1) 1 1 (C.shifted i L)
        ((contactShift_parameter_weights _ _ _ _ _ L).1.trans (le_of_eq (hdeg 2)))
        ((contactShift_parameter_weights _ _ _ _ _ L).2.trans (le_of_eq (hdeg 3))) Q⟩
  map_add' Q R := by apply Subtype.ext; simp [mul_add]
  map_smul' a Q := by apply Subtype.ext; simp
abbrev LocalSpace (i : Fin N) :=
  (JetSpace F 3 bank.first bank.second) ⧸ LinearMap.range (localMultiply bank C hdeg i)
theorem local_finrank (i : Fin N) :
    Module.finrank F (LocalSpace bank C hdeg i) =
      J 4 bank.first bank.second - J 3 (bank.first - 1) (bank.second - 1) := by
  have hinj : Function.Injective (localMultiply bank C hdeg i) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro Q hQ
    by_contra hn
    have hprod : weightedTruncation contactWeight 4 (C.shifted i L * Q.val) = 0 :=
      congrArg (fun x : JetSpace F 3 bank.first bank.second => x.val) hQ
    have horder := C.order_one i
    change (contactLift contactWeight (C.shifted i L)).natTrailingDegree = 1 at horder
    have hL : C.shifted i L ≠ 0 := by
      intro hz
      simp [hz] at horder
    exact contact_product_not_high_order contactWeight 4 (C.shifted i L) Q.val
      horder hL (fun hz => hn (Subtype.ext hz)) (jetSpace_support_bound _ _ _ Q)
      ((weightedTruncation_eq_zero_iff _ _ _).mp hprod)
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (localMultiply bank C hdeg i))
  rw [LinearMap.finrank_range_of_inj hinj, jetSpace_finrank, jetSpace_finrank] at hq
  change Module.finrank F (LocalSpace bank C hdeg i) + J 3 (bank.first - 1) (bank.second - 1) =
    J 4 bank.first bank.second at hq
  omega
end
end P1_3_1At7000
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace P1_3_1At7000
noncomputable section
open MvPolynomial
open K1_11 (scalarWeightY scalarWeightYS scalarWeightT scalarWeightTotal scalarImages)
open K1_10_1 (groupSeeds)
open P1 (K p)
open P1_3At7000 (Bank ScalarSource)
open K1_10_1 (grouped_coeff joinExponents joinExponents_apply group_eval)
def toScalarSource {bank : Bank} (Q : MvPolynomial (Fin 4) K) (hn : Q ≠ 0)
    (hy : Q.weightedTotalDegree scalarWeightY ≤ 5)
    (hs : Q.weightedTotalDegree scalarWeightYS ≤ bank.first + 5)
    (ht : Q.weightedTotalDegree scalarWeightT ≤ bank.second)
    (htot : Q.weightedTotalDegree scalarWeightTotal ≤ 57) : ScalarSource bank := by
  have bounds (e f : Fin 2 →₀ ℕ) (hf : f ∈ ((groupSeeds Q).coeff e).support) :
      e 1 ≤ 5 ∧ f 0 ≤ bank.first + 5 ∧ f 1 ≤ bank.second ∧ e 1 + (f 0 + f 1) ≤ 57 := by
    have he : joinExponents e f ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff, ← grouped_coeff]
      exact MvPolynomial.mem_support_iff.mp hf
    have ⟨h0, h1, h2, h3⟩ := joinExponents_apply e f
    have hy' := (le_weightedTotalDegree scalarWeightY he).trans hy
    have hs' := (le_weightedTotalDegree scalarWeightYS he).trans hs
    have ht' := (le_weightedTotalDegree scalarWeightT he).trans ht
    have htot' := (le_weightedTotalDegree scalarWeightTotal he).trans htot
    simp [scalarWeightY, scalarWeightYS, scalarWeightT, scalarWeightTotal,
      Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_succ,
      h0, h1, h2, h3, smul_eq_mul] at hy' hs' ht' htot'
    omega
  refine ⟨groupSeeds Q, (map_ne_zero_iff (groupSeeds (F := K)).toRingHom
    (groupSeeds (F := K)).injective).mpr hn, ?_, ?_, ?_, ?_⟩
  · rw [degreeOf_eq_sup]
    apply Finset.sup_le
    intro e he
    obtain ⟨f, hf⟩ := support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
    exact (bounds e f hf).1
  · intro e _
    rw [degreeOf_eq_sup]
    exact Finset.sup_le (fun f hf => (bounds e f hf).2.1)
  · intro e _
    rw [degreeOf_eq_sup]
    exact Finset.sup_le (fun f hf => (bounds e f hf).2.2.1)
  · intro e he
    have hcoeff := MvPolynomial.mem_support_iff.mp he
    obtain ⟨f, hf⟩ := support_nonempty.mpr hcoeff
    have he' := (bounds e f hf).2.2.2
    have hb : ((groupSeeds Q).coeff e).totalDegree ≤ 57 - e 1 := by
      apply Finset.sup_le
      intro g hg
      have hh := (bounds e g hg).2.2.2
      simp [Finsupp.sum_fintype, Fin.sum_univ_succ]
      omega
    omega
theorem toScalarSource_atDecoder {bank : Bank} (Q : MvPolynomial (Fin 4) K) (hn)
    (hy : Q.weightedTotalDegree scalarWeightY ≤ 5)
    (hs : Q.weightedTotalDegree scalarWeightYS ≤ bank.first + 5)
    (ht) (htot) (γ : K) (P : Polynomial K) :
    (toScalarSource Q hn hy hs ht htot).atDecoder γ P =
      aeval (scalarImages P γ (γ ^ p)) Q := group_eval Q P γ (γ ^ p)
end
end P1_3_1At7000
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_3_2At7000
noncomputable section
open P1 MvPolynomial
open P1_3At7000 (cutDegree)
open K1_10_2 (Row toGeneric)
open K1_10_2_2 (dx dy flow numerator)
open scoped Polynomial
open K1_10_2_2 (dx_degree dy_degree)
open K1_10_2_2 (clearPower separant taylorNumerator received nodeCut toGeneric_degree order_le_clearPower received_degree)
variable {u : ℕ}
private theorem separant_degree {g : Row} (h : g.totalDegree ≤ u + 1) : (dy g).totalDegree ≤ u := by
  have := dy_degree g
  omega
private theorem flow_degree {g f : Row} {d : ℕ}
    (hg : g.totalDegree ≤ u + 1) (hf : f.totalDegree ≤ d) (hd : 0 < d) :
    (flow g f).totalDegree ≤ d + u := by
  have ha := separant_degree hg
  have hx := dx_degree g
  have hfx := dx_degree f
  have hfy := dy_degree f
  unfold flow
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    omega
  · apply (totalDegree_mul _ _).trans
    omega
private theorem numerator_degree (hu : 0 < u) {g : Row} (hg : g.totalDegree ≤ u + 1) (n : ℕ) :
    (numerator g n).totalDegree ≤ (2*n+1)*u+1 := by
  induction n with
  | zero =>
    simpa [numerator, totalDegree_neg] using (dx_degree g).trans hg
  | succ n ih =>
    have ha := separant_degree hg
    have hf := flow_degree hg ih (by omega)
    have hfa := flow_degree hg ha hu
    rw [numerator, show 2 * (n+1) + 1 = (2*n+1)+2 by omega, Nat.add_mul]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_mul _ _).trans
      omega
    · apply (totalDegree_mul _ _).trans
      have hc := totalDegree_mul
        (MvPolynomial.C ((2*n+1 : ℕ) : (Polynomial K)) : Row) (flow g (dy g))
      rw [totalDegree_C, zero_add] at hc
      omega
private theorem sep_pow_degree (g : Row) (hg : g.totalDegree ≤ u + 1) (a : ℕ) :
    (separant g ^ a).totalDegree ≤ a * u :=
  (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left a ((toGeneric_degree _).trans (separant_degree hg)))
private theorem taylorNumerator_degree (hu : 0 < u) (g : Row) (hg : g.totalDegree ≤ u + 1) (x : K) :
    (taylorNumerator g x).totalDegree ≤ clearPower * u + 1 := by
  unfold taylorNumerator
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_X]
    exact Nat.add_le_add_right (sep_pow_degree g hg clearPower) 1
  · apply totalDegree_finsetSum_le
    intro n hn
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, add_zero]
    apply (totalDegree_mul _ _).trans
    have h1 := sep_pow_degree g hg (clearPower - (2*n+1))
    have h2 := (toGeneric_degree (numerator g n)).trans (numerator_degree hu hg n)
    have h3 := Nat.sub_add_cancel (order_le_clearPower hn)
    change _ ≤ clearPower * u + 1
    have he := congrArg (fun x : ℕ => x * u) h3
    rw [Nat.add_mul] at he
    omega
theorem nodeCut_degree (hu : 0 < u) (w : Words) (g : Row) (hg : g.totalDegree ≤ u + 1) (i : I) :
    (nodeCut w g i).totalDegree ≤ clearPower * u + 1 := by
  unfold nodeCut
  apply (totalDegree_sub _ _).trans
  refine max_le (taylorNumerator_degree hu g hg _) ((totalDegree_mul _ _).trans ?_)
  exact Nat.add_le_add (sep_pow_degree g hg clearPower) (received_degree w i)
theorem degree_after_jets (g : Row) (j : Fin 5) :
    (K1_10_2.derivativeOrder g j).totalDegree ≤ g.totalDegree - j.val := by
  have h (n : ℕ) :
      (((MvPolynomial.pderiv (R := (Polynomial K)) (0 : Fin 3))^[n]) g).totalDegree ≤
        g.totalDegree - n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (dy_degree _).trans ((Nat.sub_le_sub_right ih 1).trans_eq (Nat.sub_sub _ _ _))
  exact h j.val
end
end P1_3_2At7000
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
namespace P1_3_2At7000
noncomputable section
open P1 MvPolynomial
open P1_3At7000 (ScalarSource incidenceRatio)
open K1_10_2 (Row RegularRoot derivativeOrder toGeneric atTrajectory point)
open scoped Polynomial
open K1_10_2_1 (seedRow seedRow_degree regroup specialize specialize_regroup decoderView decoderView_injective decoderView_degree eval_decoderView exists_simple_derivative eval_specialize specialize_iterate specialize_pderiv)
open K1_10_2_2 (nodeCut eval_nodeCut)
open K1_10_2 (derivativeOrder_degree eval_toGeneric)
private theorem regroup_degree {bank : P1_3At7000.Bank} (A : ScalarSource bank) : (regroup A.poly).totalDegree ≤ 57 := by
  classical
  have hsum : regroup A.poly =
      ∑ e ∈ A.poly.support, regroup (monomial e (A.poly.coeff e)) := by
    conv_lhs => rw [A.poly.as_sum]
    rw [map_sum]
  rw [hsum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [regroup, eval₂Hom_monomial, Finsupp.prod_pow, Fin.prod_univ_two]
  change (seedRow (A.poly.coeff e) *
    ((C (Polynomial.X : (Polynomial K)) : Row) ^ e 0 * (MvPolynomial.X (0 : Fin 3) : Row) ^ e 1)).totalDegree ≤ 57
  have hx : ((C (Polynomial.X : (Polynomial K)) : Row) ^ e 0).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  calc
    _ ≤ (seedRow (A.poly.coeff e)).totalDegree +
        (((C (Polynomial.X : (Polynomial K)) : Row) ^ e 0) * (MvPolynomial.X (0 : Fin 3) : Row) ^ e 1).totalDegree :=
      totalDegree_mul _ _
    _ ≤ (A.poly.coeff e).totalDegree + e 1 := by
      apply Nat.add_le_add (seedRow_degree _)
      exact (totalDegree_mul _ _).trans (by rw [hx, zero_add, totalDegree_X_pow])
    _ ≤ 57 := by simpa only [Nat.add_comm] using A.total e he
theorem assign_charts {bank : P1_3At7000.Bank} (A : ScalarSource bank) (Γ : Finset K)
    (P : ∀ γ ∈ Γ, (Polynomial K))
    (hF : ∀ γ (hγ : γ ∈ Γ), A.atLabel γ ≠ 0 ∧ A.atDecoder γ (P γ hγ) = 0) :
    ∃ g : Row, g.totalDegree ≤ 57 ∧
      ∀ γ (hγ : γ ∈ Γ), atTrajectory g γ (P γ hγ) = 0 ∧
        ∃ j : Fin 5, RegularRoot (derivativeOrder g j) γ (P γ hγ) ∧
          ∀ i : Fin 5, i < j → atTrajectory (pderiv 0 (derivativeOrder g i)) γ (P γ hγ) = 0 := by
  let g := regroup A.poly
  refine ⟨g, regroup_degree A, ?_⟩
  intro γ hγ
  let Q := P γ hγ
  let specializeLabel := specialize (Polynomial.C γ) (Polynomial.C (γ ^ p))
  have hview : specializeLabel g = decoderView (A.atLabel γ) :=
    specialize_regroup A.poly γ (γ ^ p)
  have hne : specializeLabel g ≠ 0 := by
    rw [hview]
    intro hz
    exact (hF γ hγ).1 (decoderView_injective (hz.trans (map_zero _).symm))
  have hdegree : (specializeLabel g).natDegree ≤ 5 := by
    rw [hview]
    apply (decoderView_degree _).trans
    rw [degreeOf_eq_sup, Finset.sup_le_iff]
    intro e he
    exact (le_degreeOf_of_mem_support 1 (support_map_subset _ _ he)).trans A.y_degree
  have hroot : (specializeLabel g).IsRoot Q := by
    change (specializeLabel g).eval Q = 0
    rw [hview, eval_decoderView]
    exact (hF γ hγ).2
  have hzero : atTrajectory g γ Q = 0 := by
    change MvPolynomial.eval ![Q, Polynomial.C γ, Polynomial.C (γ ^ p)] g = 0
    rw [← eval_specialize]
    exact hroot
  refine ⟨hzero, ?_⟩
  classical
  let d (i : ℕ) := ((pderiv (R := Polynomial K) (0 : Fin 3))^[i]) g
  have hex : ∃ i : ℕ, i < 5 ∧ atTrajectory (pderiv 0 (d i)) γ Q ≠ 0 := by
    obtain ⟨j, hj, _, hsep⟩ :=
      exists_simple_derivative p 5 _ hne hdegree (by decide) Q hroot
    refine ⟨j, hj, ?_⟩
    change MvPolynomial.eval ![Q, Polynomial.C γ, Polynomial.C (γ ^ p)]
      (pderiv 0 (derivativeOrder g ⟨j, hj⟩)) ≠ 0
    rw [← eval_specialize, specialize_pderiv, derivativeOrder, specialize_iterate]
    exact hsep
  let m := Nat.find hex
  obtain ⟨hb,hn⟩ := Nat.find_spec hex
  have hpre (i : ℕ) (hi : i < m) : atTrajectory (pderiv 0 (d i)) γ Q = 0 := by
    by_contra he
    exact Nat.find_min hex hi ⟨by omega,he⟩
  refine ⟨⟨m,hb⟩,⟨?_,hn⟩,fun i hi => hpre i hi⟩
  change atTrajectory (d m) γ Q = 0
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [hm]; exact hzero
  have hd : d m = pderiv 0 (d (m-1)) := by
    conv => lhs; rw [← Nat.sub_add_cancel hm]
    exact Function.iterate_succ_apply' _ _ _
  rw [hd]
  exact hpre _ (by omega)
end
end P1_3_2At7000
end
