import ProximityPrize.SubmissionLower.Link09Rank24Core
import ProximityPrize.SubmissionLower.TwinMass
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
namespace Koala6978.Jet4.Row4Bank24000
noncomputable section
open K1_13 (Geom)
open K1_13_2 (SourceExponent SourcePolynomial topWeight)
open K1_13_2_2 (JetExp oldWeight gradeWeight)
open PolynomialDifferential ReedSolomon.HiddenDerivative MvPolynomial Finset
open scoped BigOperators
open TwinCone.Fixed (Addr allowed moments)
private theorem sumCount24000 (e : SourceExponent) :
    e.weight jetDegreeWeight = e (some 0) + e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four]
private theorem sumIndex24000 (e : SourceExponent) :
    e.weight jetDerivativeWeight = e (some 1) + 2 * e (some 2) + 3 * e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, jetDerivativeWeight,
    smul_eq_mul, Nat.mul_comm]
private theorem sumDiff24000 (e : SourceExponent) :
    e.weight differentiated24000 = e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, differentiated24000]
private theorem sumTop24000 (e : SourceExponent) : e.weight topWeight = e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, topWeight, Pi.single_apply, smul_eq_mul]
private theorem sumOld24000 (m : JetExp) : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, oldWeight, smul_eq_mul, Nat.mul_comm]
private theorem sumGrade24000 (m : JetExp) : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, smul_eq_mul]
private theorem weight_add24000 (D : ℕ) (hD : 3 < D) (e : SourceExponent) :
    e.weight (differentialWeight D) + e.weight jetDerivativeWeight =
      e none + D * (e.weight jetDegreeWeight) := by
  rw [sumIndex24000, sumCount24000]
  have hs (j a : ℕ) (hj : j ≤ D) : (D - j) * a + j * a = D * a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hj]
  simp only [Finsupp.weight_eq_sum, Fintype.sum_option, differentialWeight, smul_eq_mul, Nat.mul_one]
  rw [Fin.sum_univ_four]
  change e none + (e (some 0) * D + e (some 1) * (D - 1) + e (some 2) * (D - 2) +
    e (some 3) * (D - 3)) + (e (some 1) + 2 * e (some 2) + 3 * e (some 3)) =
      e none + D * (e (some 0) + e (some 1) + e (some 2) + e (some 3))
  rw [Nat.mul_comm (e (some 0)) D, Nat.mul_comm (e (some 1)) (D - 1), Nat.mul_comm (e (some 2)) (D - 2),
    Nat.mul_comm (e (some 3)) (D - 3)]
  simp only [Nat.mul_add]
  have h₁ := hs 1 (e (some 1)) (by omega)
  have h₂ := hs 2 (e (some 2)) (by omega)
  have h₃ := hs 3 (e (some 3)) (by omega)
  omega
def axis (m : JetExp) : Addr := ⟨m.weight gradeWeight,m 1,m 2,m 3⟩

theorem axis_ok {m : JetExp} (hm : m ∈ jetColumns24000) : allowed (axis m) := by
  have h := jetExponents24000_finite.mem_toFinset.mp hm
  simp only [jetExponents24000,Set.mem_setOf_eq,sumGrade24000,sumOld24000,cap24000] at h
  simp only [allowed,axis,sumGrade24000]
  omega

theorem axis_unique : Set.InjOn axis (↑jetColumns24000 : Set JetExp) := by
  intro a _ b _ h
  simp only [axis,Addr.mk.injEq,sumGrade24000] at h
  ext i
  fin_cases i
  · exact (show a 0 = b 0 by omega)
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem axis_has (a : Addr) (h : allowed a) : ∃ m ∈ jetColumns24000, axis m = a := by
  rcases a with ⟨q,b,c,f⟩
  simp only [allowed] at h
  let v : JetExp := Finsupp.equivFunOnFinite.symm ![q-b-c-f,b,c,f]
  have hg : v.weight gradeWeight = q := by
    rw [sumGrade24000]
    simp [v]
    omega
  refine ⟨v,jetExponents24000_finite.mem_toFinset.mpr ?_,?_⟩
  · simp only [jetExponents24000,Set.mem_setOf_eq,hg,sumOld24000,cap24000]
    simpa [v] using (show q ≤ 32160 ∧ b+2*c+3*f ≤ 13920 ∧ f ≤ 3839 ∧
      b+c+f ≤ (if q<27600 then 13920 else (1041100-26*q)/25) ∧ c+f ≤ 6049 ∧
      c+2*f ≤ 7679 from ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩)
  · rw [axis,hg]
    simp [v]

theorem bank_moments : jetColumns24000.card = 1857289729142357 ∧
    ∑ m ∈ jetColumns24000, m.weight gradeWeight = 35368828190159318194 ∧
    ∑ m ∈ jetColumns24000, m.weight oldWeight = 18848280386252927114 := by
  have h := moments jetColumns24000 axis (fun _ hm => axis_ok hm) axis_unique axis_has
  simpa only [axis,sumOld24000] using h

theorem jetColumns24000_card : jetColumns24000.card = 1857289729142357 := bank_moments.1

private def width24000 (A D : ℕ) (m : JetExp) : ℕ :=
  23992 * A + m.weight oldWeight - D * m.weight gradeWeight

private theorem width_mem (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (m : JetExp) (k : ℕ) :
    m.optionElim k ∈ columns24000 A D hD ↔ m ∈ jetColumns24000 ∧ k < width24000 A D m := by
  have g : (m.optionElim k).weight jetDegreeWeight = m.weight gradeWeight := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, gradeWeight]
  have j : (m.optionElim k).weight jetDerivativeWeight = m.weight oldWeight := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, jetDerivativeWeight, oldWeight]
  have top : (m.optionElim k).weight topWeight = m 3 := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, topWeight,
      Pi.single_apply, smul_eq_mul]
  have diff : (m.optionElim k).weight differentiated24000 = m 1 + m 2 + m 3 := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, differentiated24000]
  have hw := weight_add24000 D hD (m.optionElim k)
  rw [g,j,Finsupp.optionElim_apply_none] at hw
  simp only [columns24000,jetColumns24000,Set.Finite.mem_toFinset,exponents24000,Set.mem_setOf_eq,
    SourceEligibleAD,Eligible24000,g,j,top,diff,jetExponents24000,Finsupp.optionElim_apply_some,
    width24000]
  omega

theorem card_columns24000 (A D : ℕ) (hA : 0 < A) (hD : 3 < D) :
    (columns24000 A D hD).card = ∑ m ∈ jetColumns24000, width24000 A D m := by
  let W : Finset (Σ _ : JetExp, ℕ) := jetColumns24000.sigma (fun m => range (width24000 A D m))
  have hw : ∀ (m : JetExp) (k : ℕ), (⟨m,k⟩ : Σ _ : JetExp, ℕ) ∈ W ↔
      m.optionElim k ∈ columns24000 A D hD := by
    intro m k
    rw [width_mem A D hA hD]
    simp only [W,mem_sigma,mem_range]
  have hc : (columns24000 A D hD).card = W.card := by
    refine card_bij' (fun e _ => (⟨e.some,e none⟩ : Σ _ : JetExp, ℕ))
      (fun u _ => u.1.optionElim u.2) ?_ ?_ ?_ ?_
    · intro e he
      exact (hw _ _).mpr (by simpa using he)
    · rintro ⟨m,k⟩ h
      exact (hw _ _).mp h
    · intro e _
      exact Finsupp.optionElim_some e
    · rintro ⟨m,k⟩ _
      simp
  rw [hc]
  simp only [W,card_sigma,card_range]

theorem exact_finrank24000 (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (hb : D * 32160 ≤ 23992 * A) :
    Module.finrank K1_13.Geom (Source24000 A D) =
      23992 * A * 1857289729142357 + 18848280386252927114 - D * 35368828190159318194 := by
  rw [finrank_source24000 A D hD,card_columns24000 A D hA hD]
  have hsum : (∑ m ∈ jetColumns24000, width24000 A D m) +
      D * (∑ m ∈ jetColumns24000, m.weight gradeWeight) =
      jetColumns24000.card * (23992*A) + ∑ m ∈ jetColumns24000, m.weight oldWeight := by
    have he : (∑ _ ∈ jetColumns24000, 23992*A) = jetColumns24000.card * (23992*A) := by
      rw [sum_const,smul_eq_mul]
    rw [Finset.mul_sum,← he,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro m hm
    have h := jetExponents24000_finite.mem_toFinset.mp hm
    exact Nat.sub_add_cancel ((Nat.mul_le_mul_left D h.1).trans (hb.trans (Nat.le_add_right _ _)))
  rw [bank_moments.1,bank_moments.2.1,bank_moments.2.2,Nat.mul_comm 1857289729142357] at hsum
  exact Nat.eq_sub_of_add_eq hsum

#print axioms jetColumns24000_card
#print axioms exact_finrank24000
end
end Koala6978.Jet4.Row4Bank24000
