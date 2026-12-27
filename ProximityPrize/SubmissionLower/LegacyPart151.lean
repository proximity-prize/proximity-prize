-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart144
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option autoImplicit false
namespace K1_13_7_6_1
noncomputable section
variable {R : Type*} [CommRing R]
theorem exists_prime_factor [IsNoetherianRing R] {J : Ideal R} (hJ : J ≠ ⊤) :
    ∃ (a : R) (Q : Ideal R), a ∉ J ∧ Q.IsPrime ∧ ∀ x : R, x * a ∈ J ↔ x ∈ Q := by
  let _ := Ideal.Quotient.nontrivial_iff.mpr hJ
  obtain ⟨Q, hQ, -⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R
    (1 : R ⧸ J) one_ne_zero
  obtain ⟨hp, z, hz⟩ := isAssociatedPrime_iff.mp hQ
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hann (x : R) : x * a ∈ J ↔ x ∈ Q := by
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot]
    change x * a ∈ J ↔ Ideal.Quotient.mk J (x * a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  refine ⟨a, Q, fun ha => hp.ne_top (Q.eq_top_of_isUnit_mem (hann 1 |>.mp ?_) isUnit_one),
    hp, hann⟩
  simpa only [one_mul] using ha
variable {k : Type*} [CommRing k] [Algebra k R]
def factorMul {J Q : Ideal R} {a : R} (ha : ∀ x : R, x * a ∈ J ↔ x ∈ Q) :
    (R ⧸ Q) →ₗ[k] R ⧸ J :=
  (Q.restrictScalars k).liftQ
    ((Ideal.Quotient.mkₐ k J).toLinearMap ∘ₗ LinearMap.mulLeft k a) fun x hx => by
      change Ideal.Quotient.mk J (a * x) = 0
      rw [mul_comm]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((ha x).mpr hx)
@[simp]
theorem factorMul_mk {J Q : Ideal R} {a : R} (ha : ∀ x : R, x * a ∈ J ↔ x ∈ Q) (x : R) :
    factorMul (k := k) ha (Ideal.Quotient.mk Q x) = Ideal.Quotient.mk J (a * x) := rfl
theorem factorMul_injective {J Q : Ideal R} {a : R} (ha : ∀ x : R, x * a ∈ J ↔ x ∈ Q) :
    Function.Injective (factorMul (k := k) ha) := by
  refine (LinearMap.ker_eq_bot.mp ?_)
  ext z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [LinearMap.mem_ker, factorMul_mk, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq_zero_iff_mem, mul_comm, ha]
theorem factorMul_exact {J Q : Ideal R} {a : R} (ha : ∀ x : R, x * a ∈ J ↔ x ∈ Q) :
    Function.Exact (factorMul (k := k) ha)
      (Ideal.Quotient.factorₐ k (le_sup_left : J ≤ J ⊔ Ideal.span {a})).toLinearMap := by
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk (J ⊔ Ideal.span {a}) x = 0 ↔
    Ideal.Quotient.mk J x ∈ LinearMap.range (factorMul (k := k) ha)
  rw [Ideal.Quotient.eq_zero_iff_mem, sup_comm J, Ideal.mem_span_singleton_sup]
  constructor
  · rintro ⟨y, b, hb, rfl⟩
    exact ⟨Ideal.Quotient.mk Q y, by simp [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, mul_comm]⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [factorMul_mk, mul_comm] at hz
    have hb : x - y * a ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_sub, hz, sub_self])
    exact ⟨y, x - y * a, hb, add_sub_cancel _ _⟩
theorem length_factor {J Q : Ideal R} {a : R} (ha : ∀ x : R, x * a ∈ J ↔ x ∈ Q) :
    Module.length R (R ⧸ J) =
      Module.length R (R ⧸ Q) + Module.length R (R ⧸ (J ⊔ Ideal.span {a})) :=
  Module.length_eq_add_of_exact _ _ (factorMul_injective (k := R) ha)
    (Ideal.Quotient.factor_surjective le_sup_left) (factorMul_exact (k := R) ha)
end
end K1_13_7_6_1
end
section
set_option autoImplicit false
namespace K1_13_7_6_1
noncomputable section
open Filter MvPolynomial Polynomial
variable {k σ : Type*} [Field k] [Finite σ]
theorem hilbertFunction_step {J K Q : Ideal (MvPolynomial σ k)} {a : MvPolynomial σ k}
    (hJK : J ≤ K) (haK : a ∈ K) (ha : ∀ x, x * a ∈ J ↔ x ∈ Q)
    {N : ℕ} (hN : a.totalDegree ≤ N) :
    affineHilbertFunction K N + affineHilbertFunction Q (N - a.totalDegree) ≤
      affineHilbertFunction J N := by
  let π := ((Ideal.Quotient.factorₐ k hJK).toLinearMap.domRestrict (quotientDegreeLE J N)).codRestrict
    (quotientDegreeLE K N) fun x => by
      obtain ⟨p, hp, hpx⟩ := mem_quotientDegreeLE.mp x.2
      change Ideal.Quotient.factor hJK x ∈ quotientDegreeLE K N
      rw [← hpx, Ideal.Quotient.factor_mk]
      exact mk_mem_quotientDegreeLE hp
  have hsurj : Function.Surjective π := by
    intro y
    obtain ⟨p, hp, hpy⟩ := mem_quotientDegreeLE.mp y.2
    exact ⟨⟨Ideal.Quotient.mk J p, mk_mem_quotientDegreeLE hp⟩, Subtype.ext hpy⟩
  let μ := ((factorMul (k := k) ha).domRestrict (quotientDegreeLE Q (N - a.totalDegree))).codRestrict
    (quotientDegreeLE J N) fun x => by
      obtain ⟨p, hp, hpx⟩ := mem_quotientDegreeLE.mp x.2
      change factorMul ha x ∈ quotientDegreeLE J N
      rw [← hpx, factorMul_mk]
      exact mk_mem_quotientDegreeLE ((totalDegree_mul a p).trans (by omega))
  have hμ : ∀ x, μ x ∈ LinearMap.ker π := by
    intro x
    obtain ⟨p, -, hpx⟩ := mem_quotientDegreeLE.mp x.2
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change Ideal.Quotient.factor hJK (factorMul ha x) = 0
    rw [← hpx, factorMul_mk, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (K.mul_mem_right _ haK)
  have hinj : Function.Injective (μ.codRestrict (LinearMap.ker π) hμ) := fun x y hxy =>
    Subtype.ext (factorMul_injective ha (congrArg (fun z => (z.val.val : MvPolynomial σ k ⧸ J)) hxy))
  have hker := LinearMap.finrank_le_finrank_of_injective hinj
  have hrank := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank
  unfold affineHilbertFunction
  omega
theorem hilbertCoeff_step {J K Q : Ideal (MvPolynomial σ k)} {a : MvPolynomial σ k}
    (hJK : J ≤ K) (haK : a ∈ K) (ha : ∀ x, x * a ∈ J ↔ x ∈ Q)
    {d : ℕ} (hd : (affineHilbertPolynomial J).natDegree ≤ d) :
    (affineHilbertPolynomial K).coeff d + (affineHilbertPolynomial Q).coeff d ≤
      (affineHilbertPolynomial J).coeff d := by
  have hJQ : J ≤ Q := fun x hx => (ha x).mp (J.mul_mem_right _ hx)
  have hKd := (natDegree_affineHilbertPolynomial_le_of_le hJK).trans hd
  have hQd := (natDegree_affineHilbertPolynomial_le_of_le hJQ).trans hd
  let b := a.totalDegree
  let P : (Polynomial ℚ) := affineHilbertPolynomial K + taylor (-(b : ℚ)) (affineHilbertPolynomial Q)
  have hPd : P.natDegree ≤ d :=
    (natDegree_add_le_of_le hKd ((natDegree_taylor _ _).trans_le hQd)).trans (max_self d).le
  have hcoeff : P.coeff d =
      (affineHilbertPolynomial K).coeff d + (affineHilbertPolynomial Q).coeff d := by
    simp only [P, coeff_add, coeff_taylor_of_natDegree_le _ hQd]
  rw [← hcoeff]
  refine coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hPd hd ?_
  obtain ⟨T, hT⟩ := exists_eval_affineHilbertPolynomial Q
  filter_upwards [eventually_eval_affineHilbertPolynomial J,
    eventually_eval_affineHilbertPolynomial K, eventually_ge_atTop (T + b)] with N hJ hK hTN
  have hbN : b ≤ N := by omega
  simp only [P, Polynomial.eval_add, taylor_eval]
  rw [hJ, hK, ← sub_eq_add_neg, ← Nat.cast_sub hbN, hT _ (by omega)]
  exact_mod_cast hilbertFunction_step hJK haK ha hbN
end
end K1_13_7_6_1
end
section
set_option autoImplicit false
namespace K1_13_7_6_1
noncomputable section
theorem factor_localizes {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] {J Q : Ideal R} {a : R}
    (ha : ∀ x : R, x * a ∈ J ↔ x ∈ Q) (z : S) :
    z * algebraMap R S a ∈ J.map (algebraMap R S) ↔ z ∈ Q.map (algebraMap R S) := by
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
  rw [← IsLocalization.mk'_one (M := M) S a, ← IsLocalization.mk'_mul,
    IsLocalization.mk'_mem_map_algebraMap_iff, IsLocalization.mk'_mem_map_algebraMap_iff]
  simp only [← mul_assoc, ha]
end
end K1_13_7_6_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_2
noncomputable section
open K1_13_6 K1_13_6_2 K1_13_6_2_4 MvPolynomial
open scoped BigOperators
def c1 : Prop :=
  ∀ {σ : Type} [Finite σ] (J Q : Ideal (MvPolynomial σ GeoField))
    (a : MvPolynomial σ GeoField),
    (∀ x, x * a ∈ J ↔ x ∈ Q) →
    ∀ d : ℕ, (affineHilbertPolynomial J).natDegree ≤ d →
      (affineHilbertPolynomial J).coeff d ≤
        (affineHilbertPolynomial (J ⊔ Ideal.span {a})).coeff d +
          (affineHilbertPolynomial Q).coeff d
theorem dim_mono {J Q : Ideal GeoJets5} {d : ℕ} (hJQ : J ≤ Q) (hJ : DimLE J d) :
    DimLE Q d :=
  (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hJQ)).trans hJ
end
end K1_13_6_2_4_2
end
section
set_option autoImplicit false
namespace K1_14_3_4_4
noncomputable section
open K1_13_7_6_1
open scoped BigOperators
section Cyclic
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
private theorem factor_flat [Module.Flat R S] {J D : Ideal R} {a : R}
    (ha : ∀ x : R, x * a ∈ J ↔ x ∈ D) (x : S) :
    x * algebraMap R S a ∈ J.map (algebraMap R S) ↔
      x ∈ D.map (algebraMap R S) := by
  let f := factorMul (k := R) ha
  have hf : Function.Injective (f.lTensor S) :=
    Module.Flat.lTensor_preserves_injective_linearMap f (factorMul_injective ha)
  let eJ := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J
  let eD := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S D
  have he : f.lTensor S (eD (Ideal.Quotient.mk (D.map (algebraMap R S)) x)) =
      eJ (Ideal.Quotient.mk (J.map (algebraMap R S)) (x * algebraMap R S a)) := by
    simp only [eD, eJ, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
      LinearMap.lTensor_tmul, f]
    have hS : x * algebraMap R S a = a • x := by rw [Algebra.smul_def, mul_comm]
    rw [hS, TensorProduct.smul_tmul]
    congr 1
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hx
    apply eD.injective
    apply hf
    simp only [he, hx, map_zero]
  · intro hx
    apply eJ.injective
    simp only [← he, hx, map_zero]
end Cyclic
variable {R : Type*} [CommRing R]
def localColength (q : PrimeSpectrum R) (J : Ideal R) : ℕ∞ :=
  let A := Localization.AtPrime q.asIdeal
  Module.length A (A ⧸ J.map (algebraMap R A))
theorem localColength_eq_zero_of_not_le {q : PrimeSpectrum R} {J : Ideal R}
    (h : ¬ J ≤ q.asIdeal) : localColength q J = 0 := by
  let A := Localization.AtPrime q.asIdeal
  obtain ⟨s, hs, hsq⟩ := Set.not_subset.mp h
  have htop : J.map (algebraMap R A) = ⊤ :=
    (J.map (algebraMap R A)).eq_top_of_isUnit_mem
      (Ideal.mem_map_of_mem (algebraMap R A) hs)
      (IsLocalization.map_units A (⟨s, hsq⟩ : q.asIdeal.primeCompl))
  change Module.length A (A ⧸ J.map (algebraMap R A)) = 0
  rw [htop]
  exact Module.length_eq_zero
private theorem localColength_step {B J D : Ideal R} (hBJ : B ≤ J)
    {a : R} (hD : D.IsPrime) (ha : ∀ x : R, x * a ∈ J ↔ x ∈ D)
    {q : PrimeSpectrum R} (hq : q.asIdeal ∈ B.minimalPrimes) :
    localColength q J = (if D = q.asIdeal then 1 else 0) +
      localColength q (J ⊔ Ideal.span {a}) := by
  classical
  let A := Localization.AtPrime q.asIdeal
  let f : R →+* A := algebraMap R A
  have hmul := length_factor (factor_localizes (S := A) q.asIdeal.primeCompl ha)
  change Module.length A (A ⧸ J.map f) = _ +
    Module.length A (A ⧸ (J ⊔ Ideal.span {a}).map f)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, hmul]
  congr 1
  by_cases h : D = q.asIdeal
  · subst D
    rw [ite_eq_left rfl, show q.asIdeal.map f = IsLocalRing.maximalIdeal A from
      Localization.AtPrime.map_eq_maximalIdeal]
    have : IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A) :=
      isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal A).1
    exact Module.length_eq_one A _
  · rw [ite_eq_right h]
    have hBD : B ≤ D := fun x hx => (ha x).mp (J.mul_mem_right _ (hBJ hx))
    have hn : ¬ D ≤ q.asIdeal := fun hle => h (hle.antisymm (hq.2 ⟨hD, hBD⟩ hle))
    exact localColength_eq_zero_of_not_le hn
section Weighted
variable {S k : Type*} [CommRing S] [Field k] [Algebra R S] [Algebra k S]
  [Module.Flat R S]
private def lengthAfter (I : Ideal R) : ℕ∞ :=
  Module.length k (S ⧸ I.map (algebraMap R S))
private theorem lengthAfter_step {J D : Ideal R} {a : R}
    (ha : ∀ x : R, x * a ∈ J ↔ x ∈ D) :
    lengthAfter (S := S) (k := k) J =
      lengthAfter (S := S) (k := k) D + lengthAfter (S := S) (k := k) (J ⊔ Ideal.span {a}) := by
  let f : R →+* S := algebraMap R S
  let b := f a
  let H := J.map f
  let E := D.map f
  have hb : ∀ x : S, x * b ∈ H ↔ x ∈ E := factor_flat ha
  have h := Module.length_eq_add_of_exact
    (factorMul (k := k) hb)
    (Ideal.Quotient.factorₐ k (le_sup_left : H ≤ H ⊔ Ideal.span {b})).toLinearMap
    (factorMul_injective hb) (Ideal.Quotient.factor_surjective le_sup_left) (factorMul_exact hb)
  unfold lengthAfter
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  exact h
private theorem sum_indicator_le (D : Ideal R) (qs : Finset (PrimeSpectrum R)) (d : ℕ∞) :
    (∑ q ∈ qs, if D = q.asIdeal then d else 0) ≤ d := by
  classical
  by_cases he : ∃ q ∈ qs, D = (q : PrimeSpectrum R).asIdeal
  · obtain ⟨q, hq, heq⟩ := he
    rw [Finset.sum_eq_single_of_mem q hq, ite_eq_left heq]
    intro r _ hr
    exact ite_eq_right (fun her => hr (PrimeSpectrum.ext (her.symm.trans heq)))
  · rw [Finset.sum_eq_zero fun q hq => ite_eq_right (fun h => he ⟨q, hq, h⟩)]
    exact zero_le
theorem weighted_lengths [IsNoetherianRing R] (B : Ideal R)
    (qs : Finset (PrimeSpectrum R)) (hmin : ∀ q ∈ qs, q.asIdeal ∈ B.minimalPrimes)
    (J : Ideal R) (hBJ : B ≤ J) :
    ∑ q ∈ qs, localColength q J * Module.length k (S ⧸ q.asIdeal.map (algebraMap R S)) ≤
      Module.length k (S ⧸ J.map (algebraMap R S)) := by
  classical
  change ∑ q ∈ qs, localColength q J * lengthAfter (S := S) (k := k) q.asIdeal ≤
    lengthAfter (S := S) (k := k) J
  revert hBJ
  induction J using WellFounded.induction (wellFounded_gt (α := Ideal R)) with
  | h J ih =>
    intro hBJ
    by_cases hJ : J = ⊤
    · subst J
      have hz (q : PrimeSpectrum R) : localColength q ⊤ = 0 :=
        localColength_eq_zero_of_not_le fun h => q.isPrime.ne_top (top_le_iff.mp h)
      simp [hz]
    obtain ⟨a, D, haJ, hD, hann⟩ := exists_prime_factor hJ
    let T := J ⊔ Ideal.span {a}
    have hJT : J ≤ T := le_sup_left
    have haT : a ∈ T := Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
    have hlt : J < T := lt_of_le_of_ne hJT fun he => haJ (he ▸ haT)
    let d := lengthAfter (S := S) (k := k) D
    have hterm (q : PrimeSpectrum R) (hq : q ∈ qs) :
        localColength q J * lengthAfter (S := S) (k := k) q.asIdeal =
          localColength q T * lengthAfter (S := S) (k := k) q.asIdeal +
            (if D = q.asIdeal then d else 0) := by
      rw [localColength_step hBJ hD hann (hmin q hq), add_mul, add_comm]
      by_cases he : D = q.asIdeal
      · simp [he, d, T]
      · simp [he, T]
    calc
      _ = (∑ q ∈ qs, localColength q T * lengthAfter (S := S) (k := k) q.asIdeal) +
          (∑ q ∈ qs, if D = q.asIdeal then d else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hterm
      _ ≤ lengthAfter (S := S) (k := k) T + d :=
        add_le_add (ih T hlt (hBJ.trans hJT)) (sum_indicator_le D qs d)
      _ = lengthAfter (S := S) (k := k) J := by
        rw [lengthAfter_step hann, add_comm]
end Weighted
end
end K1_14_3_4_4
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_2_1
noncomputable section
open Filter MvPolynomial Polynomial
variable {σ k : Type*} [Field k] [Finite σ]
private theorem bounded_multiplier (J : Ideal (MvPolynomial σ k)) (a : MvPolynomial σ k) :
    ∃ C : ℕ, ∀ p ∈ J ⊔ Ideal.span {a}, ∃ b : MvPolynomial σ k,
      b.totalDegree ≤ p.totalDegree + C ∧ Ideal.Quotient.mk J p = Ideal.Quotient.mk J (a * b) := by
  classical
  let K := J ⊔ Ideal.span {a}
  let _ := Fintype.ofFinite σ
  let _ : LinearOrder σ := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  let m : MonomialOrder σ := MonomialOrder.degLex
  obtain ⟨B, hB⟩ := m.exists_finset_standardExponents_iff K
  have hchoose (e : ↥B) : ∃ f ∈ K, f ≠ 0 ∧ m.degree f ≤ e.val := by
    have he : e.val ∉ m.standardExponents K := fun h => (hB _).mp h _ e.property le_rfl
    simp only [MonomialOrder.standardExponents, Set.mem_ofPred_eq, not_forall, not_imp,
      not_not] at he
    obtain ⟨p, hp, hp0, hle⟩ := he
    exact ⟨p, hp, hp0, hle⟩
  choose f hf hf0 hfe using hchoose
  have hlift (e : ↥B) : ∃ u : MvPolynomial σ k,
      Ideal.Quotient.mk J (f e) = Ideal.Quotient.mk J (a * u) := by
    have he := hf e
    change f e ∈ J ⊔ Ideal.span {a} at he
    rw [sup_comm] at he
    obtain ⟨u, v, hv, heq⟩ := Ideal.mem_span_singleton_sup.mp he
    exact ⟨u, by rw [← heq, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hv, add_zero, mul_comm]⟩
  choose u hu using hlift
  obtain ⟨C, hC⟩ := Finite.exists_le (fun e => (u e).totalDegree)
  refine ⟨C, fun p hp => ?_⟩
  obtain ⟨g, r, hpr, hd, hr⟩ := m.div (b := f) (fun e => m.isUnit_leadingCoeff.mpr (hf0 e)) p
  have heq : p = (∑ e ∈ g.support, g e * f e) + r := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hpr
  have hsum : (∑ e ∈ g.support, g e * f e) ∈ K :=
    K.sum_mem (fun e _ => K.mul_mem_left _ (hf e))
  have hrK : r ∈ K := by
    rw [← add_sub_cancel_left (∑ e ∈ g.support, g e * f e) r, ← heq]
    exact K.sub_mem hp hsum
  have hrstd : r ∈ m.standardSpace K := by
    intro c hc
    exact (hB c).mpr (fun e he hle => hr c hc ⟨e, he⟩ ((hfe ⟨e, he⟩).trans hle))
  rw [m.eq_zero_of_mem_standardSpace_of_mem hrstd hrK, add_zero] at heq
  refine ⟨∑ e ∈ g.support, g e * u e, ?_, ?_⟩
  · rw [← mem_restrictTotalDegree]
    apply Submodule.sum_mem
    intro e he
    rw [mem_restrictTotalDegree]
    have hgd : (g e).totalDegree ≤ p.totalDegree := by
      have hprod := degLex_totalDegree_monotone (hd e)
      rw [totalDegree_mul_of_isDomain (hf0 e) (Finsupp.mem_support_iff.mp he)] at hprod
      omega
    exact (totalDegree_mul _ _).trans (Nat.add_le_add hgd (hC e))
  · rw [heq, Finset.mul_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl (fun e _ => by simp only [map_mul, hu, mul_left_comm])
private theorem hilbertFunction_upper {J Q : Ideal (MvPolynomial σ k)} {a : MvPolynomial σ k}
    (ha : ∀ x, x * a ∈ J ↔ x ∈ Q) :
    ∃ C : ℕ, ∀ N : ℕ, affineHilbertFunction J N ≤
      affineHilbertFunction (J ⊔ Ideal.span {a}) N + affineHilbertFunction Q (N + C) := by
  let K := J ⊔ Ideal.span {a}
  have hJK : J ≤ K := le_sup_left
  obtain ⟨C, hC⟩ := bounded_multiplier J a
  refine ⟨C, fun N => ?_⟩
  let π := ((Ideal.Quotient.factorₐ k hJK).toLinearMap.domRestrict (quotientDegreeLE J N)).codRestrict
    (quotientDegreeLE K N) fun x => by
      obtain ⟨p, hp, hpx⟩ := mem_quotientDegreeLE.mp x.property
      change Ideal.Quotient.factor hJK x ∈ quotientDegreeLE K N
      rw [← hpx, Ideal.Quotient.factor_mk]
      exact mk_mem_quotientDegreeLE hp
  have hsurj : Function.Surjective π := by
    intro y
    obtain ⟨p, hp, hpy⟩ := mem_quotientDegreeLE.mp y.property
    exact ⟨⟨Ideal.Quotient.mk J p, mk_mem_quotientDegreeLE hp⟩, Subtype.ext hpy⟩
  let μ := (K1_13_7_6_1.factorMul (k := k) ha).domRestrict (quotientDegreeLE Q (N + C))
  let ι := (quotientDegreeLE J N).subtype.comp (LinearMap.ker π).subtype
  have him (z : LinearMap.ker π) : ι z ∈ LinearMap.range μ := by
    obtain ⟨p, hp, hpz⟩ := mem_quotientDegreeLE.mp z.val.property
    have hz : π z.val = 0 := LinearMap.mem_ker.mp z.property
    have hpK : p ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp (by
      have hz' := congrArg (fun w : quotientDegreeLE K N => (w : MvPolynomial σ k ⧸ K)) hz
      change Ideal.Quotient.factor hJK (z.val : MvPolynomial σ k ⧸ J) = 0 at hz'
      rwa [← hpz, Ideal.Quotient.factor_mk] at hz')
    obtain ⟨b, hb, he⟩ := hC p hpK
    refine ⟨⟨Ideal.Quotient.mk Q b, mk_mem_quotientDegreeLE (hb.trans (Nat.add_le_add_right hp C))⟩, ?_⟩
    change K1_13_7_6_1.factorMul ha (Ideal.Quotient.mk Q b) = (z.val : MvPolynomial σ k ⧸ J)
    rw [K1_13_7_6_1.factorMul_mk, ← he, hpz]
  have hinj : Function.Injective (ι.codRestrict (LinearMap.range μ) him) := by
    intro x y hxy
    have hxy' : (x.val : MvPolynomial σ k ⧸ J) = (y.val : MvPolynomial σ k ⧸ J) :=
      congrArg (fun w : LinearMap.range μ => (w : MvPolynomial σ k ⧸ J)) hxy
    exact Subtype.ext (Subtype.ext hxy')
  have hdim := (LinearMap.finrank_le_finrank_of_injective hinj).trans μ.finrank_range_le
  have hrank := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank
  exact hrank.ge.trans (Nat.add_le_add_left hdim _)
theorem proof : K1_13_6_2_4_2.c1 := by
  intro σ _ J Q a ha d hd
  let K := J ⊔ Ideal.span {a}
  have hJQ : J ≤ Q := fun x hx => (ha x).mp (J.mul_mem_right _ hx)
  have hKd := (natDegree_affineHilbertPolynomial_le_of_le (show J ≤ K from le_sup_left)).trans hd
  have hQd := (natDegree_affineHilbertPolynomial_le_of_le hJQ).trans hd
  obtain ⟨C, hC⟩ := hilbertFunction_upper ha
  let P : (Polynomial ℚ) := affineHilbertPolynomial K + taylor (C : ℚ) (affineHilbertPolynomial Q)
  have hPd : P.natDegree ≤ d :=
    (natDegree_add_le_of_le hKd ((natDegree_taylor _ _).trans_le hQd)).trans (max_self d).le
  have hcoeff : P.coeff d =
      (affineHilbertPolynomial K).coeff d + (affineHilbertPolynomial Q).coeff d := by
    simp only [P, coeff_add, coeff_taylor_of_natDegree_le _ hQd]
  change (affineHilbertPolynomial J).coeff d ≤
    (affineHilbertPolynomial K).coeff d + (affineHilbertPolynomial Q).coeff d
  rw [← hcoeff]
  refine coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hd hPd ?_
  have hshift : Tendsto (fun n : ℕ => n + C) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n C) tendsto_id
  filter_upwards [eventually_eval_affineHilbertPolynomial J, eventually_eval_affineHilbertPolynomial K,
    hshift.eventually (eventually_eval_affineHilbertPolynomial Q)] with N hJ hK hQ
  simp only [P, Polynomial.eval_add, taylor_eval]
  rw [← Nat.cast_add, hJ, hK, hQ]
  exact_mod_cast hC N
end
end K1_13_6_2_4_2_1
end
end
