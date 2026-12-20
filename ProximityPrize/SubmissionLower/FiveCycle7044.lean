import ProximityPrize.SubmissionLower.FiveExtend7044

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Five

open Polynomial MvPolynomial Finset
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE OfDim sectionIdeal pointIdeal dim_le_after_section)
open K1_13_6_2_4_1 (Grade positiveDiagonal positiveDiagonal_apply unitGrade squarefree
  forms_of_counts)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal
  gradedIdeal_homogeneous mixedDegree_eq properCut mixedDegree_nonneg diagonal_hilbert
  gradedIdeal_degree_le)
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc
  emb45Exp_apply_last emb45Exp_zero emb45Exp_add emb45Exp_single toGeo5 proj54 ext5
  proj54_toGeo5 proj54_X_last proj54_rename ker_proj54 mem_ext5_iff
  lastSlotSet lastSlotSet_finite instFiniteLastSlotSet lastSlotSet_nsmul_finite
  zero_mem_nsmul_lastSlotSet DimLE4 OfDim4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Seed
open scoped BigOperators Pointwise ENat
noncomputable section


local instance : CommRing Poly5 := inferInstance

structure Shape where
  B : Family
  finite : ∀ i, Finite (B i)
  zero : ∀ i, 0 ∈ B i
  coords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ B i

attribute [local instance] Shape.finite

def mass (b : Shape) (P : Ideal Poly5) (S : Finset (Fin 5)) : ℚ :=
  mixedDegree b.B (geo P) S

def Fits (b : Shape) (i : Fin 5) (p : Poly5) : Prop :=
  (∀ m ∈ (up p).support, m ∈ b.B i) ∧ (∀ m ∈ (up p ^ 2).support, m ∈ b.B i)

theorem mass_nonneg (b : Shape) (P : Ideal Poly5) (S : Finset (Fin 5))
    (hdim : Bound P S.card) : 0 ≤ mass b P S :=
  mixedDegree_nonneg b.B b.zero (geo P) S hdim

theorem cut_mass (b : Shape) (P : Ideal Poly5) (S : Finset (Fin 5)) (i : Fin 5)
    (hi : i ∉ S) (hdim : Bound P (S.card + 1)) (D : Poly5)
    (hD : Fits b i D) (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    mass b (P ⊔ Ideal.span {D}) S ≤ mass b P (insert i S) := by
  unfold mass
  rw [geo_sup_span]
  exact properCut b.B b.zero (geo P) S i hi hdim (up D) hD.1 hD.2 (geo_isLeftRegular hreg)

private theorem mass_step (b : Shape)
    {S : Finset (Fin 5)} {J Q : Ideal Poly5} (hJ : Bound J S.card) {a : Poly5}
    (ha : ∀ x : Poly5, x * a ∈ J ↔ x ∈ Q) :
    mass b J S = mass b (J ⊔ Ideal.span {a}) S + mass b Q S := by
  classical
  have hcolon := geo_colon ha
  have hdiag (U : Finset (Fin 5)) :
      let f := MvPolynomial.monomialMap GeoField (diagonalExponents b.B (positiveDiagonal U))
      (MvPolynomial.affineHilbertPolynomial ((geo J).comap f)).coeff S.card =
        (MvPolynomial.affineHilbertPolynomial ((sectionIdeal (geo J) (up a)).comap f)).coeff S.card +
          (MvPolynomial.affineHilbertPolynomial ((geo Q).comap f)).coeff S.card := by
    let t := positiveDiagonal U
    have ht : ∀ i, 0 < t i := fun i => by rw [positiveDiagonal_apply]; split <;> decide
    let f := MvPolynomial.monomialMap GeoField (diagonalExponents b.B t)
    have hf : Function.Surjective f :=
      Low48BentCycle.diagonal_surjective b.zero b.coords ht
    obtain ⟨A, hA⟩ := hf (up a)
    change (MvPolynomial.affineHilbertPolynomial ((geo J).comap f)).coeff S.card =
      (MvPolynomial.affineHilbertPolynomial ((sectionIdeal (geo J) (up a)).comap f)).coeff S.card +
        (MvPolynomial.affineHilbertPolynomial ((geo Q).comap f)).coeff S.card
    have hsection : (sectionIdeal (geo J) (up a)).comap f = (geo J).comap f ⊔ Ideal.span {A} := by
      have hk : (geo J).comap f ⊔ Ideal.span {A} =
          ((geo J).comap f ⊔ Ideal.span {A}) ⊔ Ideal.comap f ⊥ :=
        (sup_eq_left.mpr ((Ideal.comap_mono bot_le).trans le_sup_left)).symm
      calc
        (sectionIdeal (geo J) (up a)).comap f =
            (((geo J).comap f ⊔ Ideal.span {A}).map f).comap f := by
          rw [Ideal.map_sup, Ideal.map_comap_of_surjective f hf, Ideal.map_span,
            Set.image_singleton, hA, sectionIdeal]
        _ = (geo J).comap f ⊔ Ideal.span {A} :=
          (Ideal.comap_map_of_surjective f hf _).trans hk.symm
    have hAann (x : MvPolynomial (diagonalExponents b.B t) GeoField) :
        x * A ∈ (geo J).comap f ↔ x ∈ (geo Q).comap f := by
      simp only [Ideal.mem_comap, map_mul, hA, hcolon]
    have hd := Low48BentCycle.diagonal_degree_le b.B (geo J) t hJ
    have hlow := K1_13_7_6_1.hilbertCoeff_step
      (J := (geo J).comap f) (K := (geo J).comap f ⊔ Ideal.span {A})
      le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self A)) hAann hd
    rw [hsection]
    exact le_antisymm (K1_13_6_2_4_2_1.proof _ _ A hAann _ hd) hlow
  unfold mass mixedDegree
  rw [geo_sup_span, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [hdiag U, mul_add]

private lemma local_step {H J Q P : Ideal Poly5} (hHJ : H ≤ J) (hQ : Q.IsPrime)
    {a : Poly5} (ha : ∀ x, x * a ∈ J ↔ x ∈ Q) (hP : H.IsMinimalPrime P) :
    localLength (R := Poly5) J P hP.isPrime =
      (if Q = P then 1 else 0) + localLength (R := Poly5) (J ⊔ Ideal.span {a}) P hP.isPrime := by
  classical
  have := hP.isPrime
  let A := Localization.AtPrime P
  let f : Poly5 →+* A := algebraMap Poly5 A
  have hf := K1_13_7_6_1.length_factor
    (K1_13_7_6_1.factor_localizes (S := A) P.primeCompl ha)
  change Module.length A (A ⧸ J.map f) = _ +
    Module.length A (A ⧸ (J ⊔ Ideal.span {a}).map f)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, hf]
  congr 1
  by_cases h : Q = P
  · subst Q
    rw [ite_eq_left rfl]
    have he : P.map f = IsLocalRing.maximalIdeal A := Localization.AtPrime.map_eq_maximalIdeal
    rw [he]
    have : IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A) :=
      isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal A).1
    exact Module.length_eq_one A _
  · rw [ite_eq_right h]
    have hHQ : H ≤ Q := fun x hx => (ha x).mp (J.mul_mem_right _ (hHJ hx))
    have hnot : ¬ Q ≤ P := fun hle => h (hle.antisymm (hP.2 ⟨hQ, hHQ⟩ hle))
    obtain ⟨s, hs, hsp⟩ := Set.not_subset.mp hnot
    have he : Q.map f = ⊤ :=
      (Q.map f).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem f hs)
        (IsLocalization.map_units A (⟨s, hsp⟩ : P.primeCompl))
    rw [he]
    exact Module.length_eq_zero

private lemma length_top (P : Ideal Poly5) (hP : P.IsPrime) : localLength (R := Poly5) ⊤ P hP = 0 := by
  have := hP
  let A := Localization.AtPrime P
  change Module.length A (A ⧸ (⊤ : Ideal Poly5).map (algebraMap Poly5 A)) = 0
  rw [Ideal.map_top]
  exact Module.length_eq_zero

private def weight (J P : Ideal Poly5) : ℕ := by
  classical
  exact if h : P.IsPrime then (localLength (R := Poly5) J P h).toNat else 0

private lemma weight_eq {J P : Ideal Poly5} (h : P.IsPrime) :
    weight J P = (localLength (R := Poly5) J P h).toNat := dite_eq_left h

private theorem cycleBudget (b : Shape)
    {H : Ideal Poly5} {S : Finset (Fin 5)} (hH : Bound H S.card)
    {ι : Type*} (T : Finset ι) {C : ι → Ideal Poly5}
    (hinj : Set.InjOn C (T : Set ι)) (hp : ∀ a ∈ T, H.IsMinimalPrime (C a))
    (J : Ideal Poly5) (hHJ : H ≤ J) :
    (∀ a (ha : a ∈ T), localLength (R := Poly5) J (C a) (hp a ha).isPrime ≠ ⊤) ∧
      (∑ a ∈ T, (weight J (C a) : ℚ) * mass b (C a) S) ≤ mass b J S := by
  classical
  let D (P : Ideal Poly5) := mass b P S
  change _ ∧ (∑ a ∈ T, (weight J (C a) : ℚ) * D (C a)) ≤ D J
  revert hHJ
  induction J using WellFounded.induction (wellFounded_gt (α := Ideal Poly5)) with
  | h J ih =>
    intro hHJ
    by_cases hJ : J = ⊤
    · subst J
      have hz (a : ι) (ha : a ∈ T) : localLength (R := Poly5) ⊤ (C a) (hp a ha).isPrime = 0 :=
        length_top _ (hp a ha).isPrime
      refine ⟨fun a ha => by simp [hz a ha], ?_⟩
      have hs : (∑ a ∈ T, (weight ⊤ (C a) : ℚ) * D (C a)) = 0 :=
        Finset.sum_eq_zero fun a ha => by simp [weight_eq (hp a ha).isPrime, hz a ha]
      rw [hs]
      have htop : geo (⊤ : Ideal Poly5) = ⊤ := by
        unfold geo; rw [Ideal.map_top]
      simp [D, mass, mixedDegree, htop, MvPolynomial.affineHilbertPolynomial_top]
    obtain ⟨a, Q, haJ, hQ, hann⟩ := K1_13_7_6_1.exists_prime_factor hJ
    let K := J ⊔ Ideal.span {a}
    have hJK : J ≤ K := le_sup_left
    have haK : a ∈ K := Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
    have hlt : J < K := lt_of_le_of_ne hJK fun he => haJ (he ▸ haK)
    have hHQ : H ≤ Q := fun x hx => (hann x).mp (J.mul_mem_right _ (hHJ hx))
    obtain ⟨hfinK, hboundK⟩ := ih K hlt (hHJ.trans hJK)
    have hstep (i : ι) (hi : i ∈ T) :
        localLength (R := Poly5) J (C i) (hp i hi).isPrime =
          (if Q = C i then 1 else 0) + localLength (R := Poly5) K (C i) (hp i hi).isPrime :=
      local_step hHJ hQ hann (hp i hi)
    have hDQ : 0 ≤ D Q := mass_nonneg b Q S (Bound.mono hHQ hH)
    have hweight (i : ι) (hi : i ∈ T) :
        (weight J (C i) : ℚ) = (weight K (C i) : ℚ) + (if Q = C i then 1 else 0) := by
      rw [weight_eq (hp i hi).isPrime, weight_eq (J := K) (hp i hi).isPrime, hstep i hi]
      split_ifs with hEq
      · rw [ENat.toNat_add (by simp) (hfinK i hi)]; simp [add_comm]
      · simp
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hstep i hi]
      have hfinite : (if Q = C i then 1 else 0 : ℕ∞) ≠ ⊤ := by split_ifs <;> simp
      exact WithTop.add_ne_top.mpr ⟨hfinite, hfinK i hi⟩
    · have hindicator : (∑ i ∈ T, if Q = C i then D Q else 0) ≤ D Q := by
        by_cases hex : ∃ i ∈ T, Q = C i
        · obtain ⟨i, hi, he⟩ := hex
          rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left he]
          intro j hj hji
          exact ite_eq_right fun hjQ => hji (hinj hj hi (hjQ.symm.trans he))
        · rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (fun h => hex ⟨i, hi, h⟩))]
          exact hDQ
      calc
        _ = (∑ i ∈ T, (weight K (C i) : ℚ) * D (C i)) +
            (∑ i ∈ T, if Q = C i then D Q else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hweight i hi, add_mul]
          split_ifs with he
          · rw [← he, one_mul]
          · rw [zero_mul]
        _ ≤ D K + D Q := add_le_add hboundK hindicator
        _ = D J := (mass_step b (Bound.mono hHJ hH) hann).symm

/-- **Cycle Comparison Theorem over `Poly5` (`cycleComparison`).** -/
theorem cycleComparison (b : Shape)
    (J : Ideal Poly5) (S : Finset (Fin 5)) (hJ : Bound J S.card)
    {ι : Type*} (T : Finset ι) (C : ι → Ideal Poly5) (w : ι → ℕ)
    (hinj : Set.InjOn C (T : Set ι))
    (h : ∀ a ∈ T, ∃ hm : J.IsMinimalPrime (C a), (w a : ℕ∞) ≤ localLength (R := Poly5) J (C a) hm.isPrime) :
    (∑ a ∈ T, (w a : ℚ) * mass b (C a) S) ≤ mass b J S := by
  have hp (a : ι) (ha : a ∈ T) : J.IsMinimalPrime (C a) := (h a ha).choose
  obtain ⟨hfin, hbudget⟩ := cycleBudget b hJ T hinj hp J le_rfl
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) hbudget
  have hlen : (w a : ℕ∞) ≤ localLength (R := Poly5) J (C a) (hp a ha).isPrime := (h a ha).choose_spec
  have hw : w a ≤ weight J (C a) := by
    rw [weight_eq (hp a ha).isPrime]
    exact ENat.toNat_le_toNat hlen (hfin a ha)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw)
    (mass_nonneg b (C a) S (Bound.mono (hp a ha).le hJ))

/-- **Divisor Bound over `Poly5` (`divisor`):**
Cutting a prime `P` by `D ∉ P` in slot `i` bounds the weighted sum of minimal primes `C a`
by `mass b P (insert i S)`. -/
theorem divisor (b : Shape)
    (P : Ideal Poly5) (S : Finset (Fin 5)) (i : Fin 5)
    (hP : P.IsPrime) (hi : i ∉ S) (hdim : Bound P (S.card + 1))
    (D : Poly5) (hD : Fits b i D) (hprop : D ∉ P)
    {ι : Type*} (T : Finset ι) (C : ι → Ideal Poly5) (w : ι → ℕ)
    (hinj : Set.InjOn C (T : Set ι))
    (hcomp : ∀ a ∈ T, ∃ hm : (P ⊔ Ideal.span {D}).IsMinimalPrime (C a),
      (w a : ℕ∞) ≤ localLength (R := Poly5) (P ⊔ Ideal.span {D}) (C a) hm.isPrime) :
    (∑ a ∈ T, (w a : ℚ) * mass b (C a) S) ≤ mass b P (insert i S) := by
  have := hP
  have hr : IsLeftRegular (Ideal.Quotient.mk P D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  exact (cycleComparison b (P ⊔ Ideal.span {D}) S (after_section hr hdim)
    T C w hinj hcomp).trans (cut_mass b P S i hi hdim D hD hr)

theorem one_le_localLength {J P : Ideal Poly5} (h : J.IsMinimalPrime P) :
    (1 : ℕ∞) ≤ localLength (R := Poly5) J P h.isPrime := by
  have := h.isPrime
  let A := Localization.AtPrime P
  have hne : J.map (algebraMap Poly5 A) ≠ ⊤ := by
    have hle := Ideal.map_mono (f := algebraMap Poly5 A) h.le
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal P A] at hle
    exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hle
  have : Nontrivial (A ⧸ J.map (algebraMap Poly5 A)) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact Order.one_le_iff_ne_zero.mpr Module.length_pos.ne'

end
end Koala7044.Five
