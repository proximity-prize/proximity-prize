import ProximityPrize.SubmissionLower.LegacyPart144
import ProximityPrize.SubmissionLower.LegacyPart146
import ProximityPrize.SubmissionLower.LegacyPart150

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart151
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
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
end UnitLegacyPart151

section UnitLegacyPart152
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_4_3
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 Polynomial
theorem cancel_principal {R : Type*} [CommRing R] {M : Ideal R} {f a : R} {n : ℕ}
    (hM : M = Ideal.span {f}) (hf : Function.Injective (fun x : R => f * x))
    (h : f * a ∈ M ^ (n + 1)) : a ∈ M ^ n := by
  rw [pow_succ', show M * M ^ n = Ideal.span {f} * M ^ n from congrArg (· * M ^ n) hM] at h
  obtain ⟨b, hb, he⟩ := Ideal.mem_span_singleton_mul.mp h
  exact (hf he) ▸ hb
private theorem pow_le_factor_sup {R : Type*} [CommRing R] {M F T : Ideal R}
    (hM : M = F ⊔ T) (n : ℕ) : M ^ (n + 1) ≤ F * M ^ n ⊔ T ^ (n + 1) := by
  induction n with
  | zero => simpa using hM.le
  | succ n ih =>
    have hTM : T ≤ M := hM ▸ le_sup_right
    calc
      M ^ (n + 1 + 1) = (F ⊔ T) * M ^ (n + 1) := by rw [pow_succ', ← hM]
      _ = F * M ^ (n + 1) ⊔ T * M ^ (n + 1) := Ideal.sup_mul F T _
      _ ≤ F * M ^ (n + 1) ⊔ T * (F * M ^ n ⊔ T ^ (n + 1)) :=
        sup_le_sup_left (Ideal.mul_mono_right ih) _
      _ ≤ F * M ^ (n + 1) ⊔ T ^ (n + 1 + 1) := by
        rw [Ideal.mul_sup, ← mul_assoc T F, mul_comm T F, mul_assoc, ← pow_succ' T]
        apply sup_le le_sup_left (sup_le ?_ le_sup_right)
        rw [pow_succ' M]
        exact (Ideal.mul_mono_right (Ideal.mul_mono_left hTM)).trans le_sup_left
theorem cancel_pair {R : Type*} [CommRing R] [IsDomain R] {M : Ideal R}
    {f t a : R} {n : ℕ} (hf : Prime f) (hM : M = Ideal.span {f, t})
    (h : f * a ∈ M ^ (n + 1)) : a ∈ M ^ n := by
  let F : Ideal R := Ideal.span {f}
  let T : Ideal R := Ideal.span {t}
  have hs : M = F ⊔ T := hM.trans (Ideal.span_insert _ _)
  have hinj : Function.Injective (fun x : R => f * x) := fun _ _ h => mul_left_cancel₀ hf.ne_zero h
  by_cases ht : f ∣ t
  · have hTF : T ≤ F := Ideal.span_singleton_le_span_singleton.mpr ht
    exact cancel_principal (hs.trans (sup_eq_left.mpr hTF)) hinj h
  have hparts := pow_le_factor_sup hs n h
  obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp hparts
  obtain ⟨x, hx, rfl⟩ := Ideal.mem_span_singleton_mul.mp hb
  change c ∈ (Ideal.span ({t} : Set R)) ^ (n + 1) at hc
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hc
  obtain ⟨y, rfl⟩ := hc
  have hdiv : f ∣ t ^ (n + 1) * y := ⟨a - x, by
    rw [mul_sub, ← he, add_sub_cancel_left]⟩
  obtain ⟨z, rfl⟩ := (hf.dvd_or_dvd hdiv).resolve_left (fun hd => ht (hf.dvd_of_dvd_pow hd))
  have ha : x + t ^ (n + 1) * z = a := hinj (by
    change f * (x + t ^ (n + 1) * z) = f * a
    rw [mul_add, ← mul_left_comm (t ^ (n + 1)) f]
    exact he)
  have htM : t ∈ M := hM ▸ Ideal.subset_span (by simp)
  rw [← ha]
  exact (M ^ n).add_mem hx ((M ^ n).mul_mem_right _
    (Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow htM (n + 1))))
theorem order_dual_iff (I : Ideal Ambient) [I.IsPrime] (hd : dual I) (P : Jet) (n : ℕ) :
    orderOn I P n ↔ parentLocalMap I (toJet P) ∈ (I.map (parentLocalMap I)) ^ n := by
  simp only [orderOn, ite_eq_left hd, sup_bot_eq]
  rw [← Ideal.map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl (ParentLocal I)]
  rfl
theorem order_rankOne_iff (I : Ideal Ambient) [I.IsPrime] (hd : ¬ dual I) (P : Jet) (n : ℕ) :
    orderOn I P n ↔ jetQuotientMap I (parentLocalMap I (toJet P)) ∈
      ((I.map (parentLocalMap I)).map (jetQuotientMap I)) ^ n := by
  simp only [orderOn, ite_eq_right hd]
  rw [← Ideal.map_pow (jetQuotientMap I) (I.map (parentLocalMap I)) n,
    Ideal.mem_quotient_iff_mem_sup, ← Ideal.map_pow, ← Ideal.map_sup,
    IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl (ParentLocal I)]
  rfl
theorem lower_order {I : Ideal Ambient} {P : Jet} {a b : ℕ} (hab : a ≤ b)
    (h : orderOn I P b) : orderOn I P a := by
  classical
  obtain ⟨s, hs, h⟩ := h
  let J : Ideal Ambient := if dual I then ⊥ else jetImageIdeal I
  have hle : I ^ b ⊔ J ≤ I ^ a ⊔ J := sup_le_sup_right (Ideal.pow_le_pow_right hab) J
  exact ⟨s, hs, hle h⟩
theorem cancel_unit {I : Ideal Ambient} (hp : I.IsPrime) {g : Equation} {P : Jet} {m : ℕ}
    (hg : ordinaryIncl g ∉ I) (h : orderOn I (C g * P) m) : orderOn I P m := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a * ordinaryIncl g, fun hz => (hp.mem_or_mem hz).elim ha hg, ?_⟩
  simpa only [map_mul, ordinaryIncl_apply, mul_assoc] using h
theorem cancel_power {I : Ideal Ambient} {f : Equation} {P : Jet} {m r e : ℕ}
    (cancel : ∀ Q n, orderOn I (C f * Q) (n + 1) → orderOn I Q n) (he : e < r)
    (hm : r ≤ m) (h : orderOn I (C (f ^ e) * P) m) : orderOn I P (m + 1 - r) := by
  let n := m + 1 - r
  have hne : n + e ≤ m := by omega
  have h' := lower_order hne h
  clear h hne he hm
  induction e with
  | zero => simpa using h'
  | succ e ih =>
    apply ih
    apply cancel
    simpa only [pow_succ', map_mul, mul_assoc, Nat.add_assoc, Nat.succ_eq_add_one] using h'
end
end K1_14_2_2_4_3
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1
noncomputable section
open K1_13_6 K1_13_6_3_6 MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
theorem degree_slotWeight {σ : Type} (s : σ → Fin 5) (a : σ →₀ ℕ) :
    (Finsupp.weight (slotWeight s) a).degree = a.degree := by
  have h : Finsupp.degree.comp (Finsupp.weight (slotWeight s)) = Finsupp.degree := by
    ext j
    simp [Finsupp.weight_single, slotWeight, unitGrade]
  exact DFunLike.congr_fun h a
private theorem piece_fg {σ : Type} [Finite σ] (s : σ → Fin 5) (t : Grade) :
    (piece s t).FG := by
  change (weightedHomogeneousSubmodule GeoField (slotWeight s) t).FG
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported, ← Module.Finite.iff_fg]
  have hs : {a : σ →₀ ℕ | Finsupp.weight (slotWeight s) a = t}.Finite := by
    refine (Finsupp.finite_of_degree_eq t.degree).subset ?_
    intro a ha
    change Finsupp.weight (slotWeight s) a = t at ha
    change a.degree = t.degree
    exact (degree_slotWeight s a).symm.trans (congrArg Finsupp.degree ha)
  have := hs.to_subtype
  exact Module.Finite.of_basis
    (basisRestrictSupport GeoField {a : σ →₀ ℕ | Finsupp.weight (slotWeight s) a = t})
abbrev quotientPiece {σ : Type} (s : σ → Fin 5) (J : Ideal (MvPolynomial σ GeoField))
    (t : Grade) :=
  (piece s t).map (Ideal.Quotient.mkₐ GeoField J).toLinearMap
instance {σ : Type} [Finite σ] (s : σ → Fin 5) (J : Ideal (MvPolynomial σ GeoField))
    (t : Grade) : Module.Finite GeoField (quotientPiece s J t) :=
  Module.Finite.iff_fg.mpr ((piece_fg s t).map _)
theorem homogeneous_cut_exact {σ : Type} [Finite σ] (s : σ → Fin 5)
    (J : Ideal (MvPolynomial σ GeoField)) (hJ : J.IsHomogeneous (piece s))
    (i : Fin 5) (g : MvPolynomial σ GeoField) (hg : g ∈ piece s (unitGrade i)) :
    (J ⊔ Ideal.span {g}).IsHomogeneous (piece s) ∧
      ∀ t : Grade, gradedHilbert s (J ⊔ Ideal.span {g}) (t + unitGrade i) +
        gradedHilbert s (J.colon {g}) t = gradedHilbert s J (t + unitGrade i) := by
  have hspan : (Ideal.span {g}).IsHomogeneous (piece s) :=
    Ideal.homogeneous_span _ _ (by
      intro x hx
      obtain rfl : x = g := hx
      exact ⟨unitGrade i, hg⟩)
  refine ⟨hJ.sup hspan, ?_⟩
  intro t
  let K := J ⊔ Ideal.span {g}
  let A := J.colon {g}
  let e := unitGrade i
  let q := Ideal.Quotient.factorₐ GeoField (show J ≤ K from le_sup_left)
  let cut : quotientPiece s J (t + e) →ₗ[GeoField] quotientPiece s K (t + e) :=
    (q.toLinearMap.domRestrict _).codRestrict _ fun y => by
      obtain ⟨b, hb, hby⟩ := y.property
      exact ⟨b, hb, by simpa [q] using congrArg q hby⟩
  have hsurj : Function.Surjective cut := by
    intro y
    obtain ⟨b, hb, hby⟩ := y.property
    exact ⟨⟨Ideal.Quotient.mk J b, ⟨b, hb, rfl⟩⟩, Subtype.ext (by simpa [cut, q] using hby)⟩
  let mu := (quotientMul J g).restrictScalars GeoField
  let emb : quotientPiece s A t →ₗ[GeoField] quotientPiece s J (t + e) :=
    (mu.domRestrict _).codRestrict _ fun y => by
      obtain ⟨b, hb, hby⟩ := y.property
      have hbg : b * g ∈ piece s (t + e) :=
        IsWeightedHomogeneous.mul hb hg
      refine ⟨b * g, hbg, ?_⟩
      change Ideal.Quotient.mk J (b * g) = mu y.val
      change Ideal.Quotient.mk A b = y.val at hby
      rw [← hby]
      exact (quotientMul_mk J g b).symm
  have hInj : Function.Injective emb := fun y z h =>
    Subtype.ext (quotientMul_injective J g (congrArg Subtype.val h))
  have hker : LinearMap.ker cut = LinearMap.range emb := by
    ext y
    obtain ⟨b, hb, hby⟩ := y.property
    have hy : y = ⟨Ideal.Quotient.mk J b, ⟨b, hb, rfl⟩⟩ := Subtype.ext hby.symm
    rw [hy, LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hz
      have hkb : b ∈ K := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        simpa [cut, q] using congrArg Subtype.val hz
      obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hkb
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hc
      let m := weightedHomogeneousComponent (slotWeight s) t d
      have hm : m ∈ piece s t := weightedHomogeneousComponent_mem _ _ _
      have ha' := weightedHomogeneousComponent_mem_of_mem _ _ hJ ha (t + e)
      have hb' : b.IsWeightedHomogeneous (slotWeight s) (t + e) := hb
      have hdecomp := congrArg (weightedHomogeneousComponent (slotWeight s) (t + e)) hac
      rw [map_add, component_mul_of_grade s hg, weightedHomogeneousComponent_eq_self hb'] at hdecomp
      refine ⟨⟨Ideal.Quotient.mk A m, ⟨m, hm, rfl⟩⟩, Subtype.ext ?_⟩
      change quotientMul J g (Ideal.Quotient.mk A m) = Ideal.Quotient.mk J b
      rw [quotientMul_mk, ← hdecomp, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha', zero_add]
    · rintro ⟨z, hz⟩
      obtain ⟨a, _, haz⟩ := z.property
      apply Subtype.ext
      change Ideal.Quotient.mk K b = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hm : a * g ∈ K :=
        Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩)
      have he := congrArg Subtype.val hz
      change mu z.val = Ideal.Quotient.mk J b at he
      rw [← haz] at he
      change quotientMul J g (Ideal.Quotient.mk A a) = Ideal.Quotient.mk J b at he
      rw [quotientMul_mk, Ideal.Quotient.eq] at he
      have hsub : a * g - (a * g - b) ∈ K := K.sub_mem hm ((show J ≤ K from le_sup_left) he)
      rwa [sub_sub_cancel] at hsub
  have hrank := cut.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, LinearMap.finrank_range_of_inj hInj] at hrank
  exact hrank
end
end K1_13_6_2_4_1
end
section
set_option maxHeartbeats 350000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_4_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2
open IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev SeedChart := MvPolynomial (Fin 2) Seeds
private abbrev seedVariables : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 2) (Fin 2))
private def seedChart : Ambient ≃+* SeedChart :=
  ((MvPolynomial.renameEquiv FX seedVariables).trans
    (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv
private theorem seedMap :
    mapGenericSeed = (algebraMap SeedChart FibreRing).comp seedChart.toRingHom := by
  have hChart :
      (algebraMap SeedChart FibreRing).comp seedChart.toRingHom =
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
          (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (generic i)) ∘ seedVariables) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [seedChart]
      rfl
    · intro i
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Function.comp_apply]
      change algebraMap SeedChart FibreRing
        (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
          (MvPolynomial.renameEquiv FX seedVariables (MvPolynomial.X i))) = _
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.algebraMap_def]
      cases seedVariables i <;> simp [generic]
  rw [hChart]
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [mapGenericSeed, MvPolynomial.eval₂Hom_C]
  · intro i
    simp only [mapGenericSeed, MvPolynomial.eval₂Hom_X', Function.comp_apply]
    fin_cases i <;> rfl
private theorem height_bivariate_maximal {F : Type*} [Field F]
    (J : Ideal (MvPolynomial (Fin 2) F)) [J.IsMaximal] : J.height = 2 := by
  let e := (MvPolynomial.finSuccEquiv F 1).toRingEquiv
  let P := J.map e.toRingHom
  let A := MvPolynomial (Fin 1) F
  have hP : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
  let q := P.comap (Polynomial.C : A →+* Polynomial A)
  have hq : q.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
  have hdim : q.height = 1 := by
    let e₁ := (MvPolynomial.uniqueAlgEquiv F (Fin 1)).toRingEquiv
    let q' := q.map e₁.toRingHom
    have hq' : q'.IsMaximal := Ideal.map_isMaximal_of_equiv e₁
    exact (e₁.height_map q).symm.trans
      (IsPrincipalIdealRing.height_eq_one_of_isMaximal q' (Polynomial.not_isField F))
  have hqP : P.LiesOver q := ⟨rfl⟩
  calc
    J.height = P.height := (e.height_map J).symm
    _ = q.height + 1 := Polynomial.height_eq_height_add_one q P
    _ = 2 := by rw [hdim, one_add_one_eq_two]
private theorem localized_height {A F : Type*} [CommRing A] [Field F]
    [Algebra A (MvPolynomial (Fin 2) F)] (S : Submonoid A)
    [IsLocalization S (MvPolynomial (Fin 2) F)]
    (P : Ideal A) [P.IsPrime]
    (hproper : P.map (algebraMap A (MvPolynomial (Fin 2) F)) ≠ ⊤)
    (hfin : Module.Finite F
      (MvPolynomial (Fin 2) F ⧸ P.map (algebraMap A (MvPolynomial (Fin 2) F)))) :
    P.height = 2 := by
  let B := MvPolynomial (Fin 2) F
  let Q := P.map (algebraMap A B)
  have hd := (IsLocalization.map_algebraMap_ne_top_iff_disjoint S B P).mp hproper
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S B P inferInstance hd
  let : Field (B ⧸ Q) := fieldOfFiniteDimensional F _
  have : Q.IsMaximal := Ideal.Quotient.maximal_of_isField Q (Field.toIsField _)
  exact (IsLocalization.height_map_of_disjoint S P hd).symm.trans (height_bivariate_maximal Q)
theorem active_height {I : Ideal Ambient} (hI : Active I) : I.height = 2 := by
  let S : Submonoid SeedChart := (nonZeroDivisors Seeds).map MvPolynomial.C
  let P := I.map seedChart.toRingHom
  let J := I.map mapGenericSeed
  have hJ : J = P.map (algebraMap SeedChart FibreRing) := by
    rw [Ideal.map_map, ← seedMap]
  have hP : P.IsPrime := by
    change (I.map (seedChart : Ambient →+* SeedChart)).IsPrime
    rw [Ideal.map_comap_of_equiv seedChart]
    exact hI.prime.comap _
  have hproper : J ≠ ⊤ := by
    intro ht
    let : Subsingleton (FibreRing ⧸ J) := Ideal.Quotient.subsingleton_iff.mpr ht
    exact hI.seed_size.1.ne' (Module.finrank_eq_zero_of_subsingleton SeedField (FibreRing ⧸ J))
  have hfin : Module.Finite SeedField (FibreRing ⧸ J) := hI.seed_finite
  have hproperP : P.map (algebraMap SeedChart FibreRing) ≠ ⊤ := by
    rw [← hJ]
    exact hproper
  have hfinP : Module.Finite SeedField (FibreRing ⧸ P.map (algebraMap SeedChart FibreRing)) := by
    rw [← hJ]
    exact hfin
  have hlocal : IsLocalization S FibreRing :=
    MvPolynomial.isLocalization (nonZeroDivisors Seeds) SeedField
  have hPheight : P.height = 2 := by
    exact localized_height (A := SeedChart) (F := SeedField) S P hproperP hfinP
  rw [← RingEquiv.height_map seedChart I]
  exact hPheight
theorem local_mem_of_order {I : Ideal Ambient} [I.IsPrime]
    {J : Ideal Ambient} {f : Ambient} {n : ℕ}
    (h : ∃ a : Ambient, a ∉ I ∧ a * f ∈ I ^ n ⊔ J) :
    algebraMap Ambient (Localization.AtPrime I) f ∈
      (maximalIdeal (Localization.AtPrime I)) ^ n ⊔
        J.map (algebraMap Ambient (Localization.AtPrime I)) := by
  let R := Localization.AtPrime I
  let φ := algebraMap Ambient R
  obtain ⟨a, ha, haf⟩ := h
  have hb := Ideal.mem_map_of_mem φ haf
  rw [Ideal.map_sup, Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal, map_mul] at hb
  let B := (maximalIdeal R) ^ n ⊔ J.map φ
  have hu : IsUnit (φ a) := (IsLocalization.AtPrime.isUnit_to_map_iff R I a).mpr ha
  obtain ⟨u, hu⟩ := hu
  change φ a * φ f ∈ B at hb
  rw [← hu] at hb
  simpa [← mul_assoc] using B.mul_mem_left (↑u⁻¹ : R) hb
end
end K1_14_2_2_4_4
end
section
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_4_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4
open IsLocalRing
theorem proof : K1_14_2_2_4.c4 := by
  classical
  intro P Q I hI n hn hP hQ
  let : I.IsPrime := hI.prime
  let R := Localization.AtPrime I
  let : CommRing R := inferInstanceAs (CommRing (Localization.AtPrime I))
  let φ := algebraMap Ambient R
  have hdim : ringKrullDim R = 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height I R, active_height hI]
    rfl
  change (↑(if dual I then n ^ 2 else n : ℕ) : ℕ∞) ≤
    Module.length R (R ⧸ ((Ideal.span {toJet P, toJet Q}).map φ : Submodule R R))
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  by_cases hD : dual I
  · rw [ite_eq_left hD]
    rw [orderOn, ite_eq_left hD] at hP hQ
    have hp := local_mem_of_order hP
    have hq := local_mem_of_order hQ
    have hbase : IsRegularRing FX := inferInstance
    have hambient : IsRegularRing Ambient := MvPolynomial.isRegularRing_of_isRegularRing FX
    have hregular : IsRegularLocalRing R :=
      IsRegularRing.isRegularLocalRing_localization (R := Ambient) I
    have hfactor : UniqueFactorizationMonoid Ambient :=
      MvPolynomial.uniqueFactorizationMonoid (Fin 4)
    have hlocalFactor : UniqueFactorizationMonoid R :=
      UniqueFactorizationMonoid.of_isLocalization I.primeCompl R
    have hdomain : IsDomain R := inferInstanceAs (IsDomain (Localization.AtPrime I))
    exact square_length_of_hilbert (maximalIdeal R) (regular_surface_hilbert (R := R) hdim)
      hn (by simpa only [Ideal.map_bot, sup_bot_eq] using hp)
      (by simpa only [Ideal.map_bot, sup_bot_eq] using hq)
  · rw [ite_eq_right hD]
    rw [orderOn, ite_eq_right hD] at hP hQ
    obtain ⟨G, _, hG⟩ := K1_14_2_2_5.jet_image_principal hI hD
    have hGI : jetPlaneIncl G ∈ I := by
      change G ∈ I.comap jetPlaneIncl
      rw [hG]
      exact Ideal.mem_span_singleton_self G
    have hX : φ (jetPlaneIncl G) ∈ maximalIdeal R :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R I _).mpr hGI
    have hM : 1 < (maximalIdeal R).height := by
      have h := maximalIdeal_height_eq_ringKrullDim (R := R)
      rw [hdim] at h
      have he : (maximalIdeal R).height = 2 := WithBot.coe_injective h
      rw [he]
      decide
    have hp := local_mem_of_order hP
    have hq := local_mem_of_order hQ
    simp only [hG, Ideal.map_span, Set.image_singleton] at hp hq
    exact linear_length hX hM hp hq
end
end K1_14_2_2_4_4
end
end
end UnitLegacyPart152

section UnitLegacyPart153
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option maxHeartbeats 800000
namespace K1_14_2_2_4_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 Polynomial
open scoped Classical
private abbrev Variables := Option (Option (Fin 2))
private abbrev Flat := MvPolynomial Variables FX
private def unflatten : Flat ≃+* Jet :=
  (MvPolynomial.optionEquivLeft FX (Option (Fin 2))).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.optionEquivLeft FX (Fin 2)).toRingEquiv)
private theorem unflatten_apply (q : Flat) :
    unflatten q =
      (MvPolynomial.optionEquivLeft FX (Option (Fin 2)) q).map
        (MvPolynomial.optionEquivLeft FX (Fin 2)).toRingHom := rfl
private theorem flatten_coeff (P : Jet) (j i : ℕ) (d : Fin 2 →₀ ℕ) :
    (unflatten.symm P).coeff ((d.optionElim i).optionElim j) =
      ((P.coeff j).coeff i).coeff d := by
  have h := congrArg (fun Q : Jet => ((Q.coeff j).coeff i).coeff d)
    (unflatten.apply_symm_apply P)
  rw [unflatten_apply, coeff_map] at h
  change (((MvPolynomial.optionEquivLeft FX (Fin 2)
    ((MvPolynomial.optionEquivLeft FX (Option (Fin 2)) (unflatten.symm P)).coeff j)).coeff i).coeff d)
    = _ at h
  rw [MvPolynomial.optionEquivLeft_coeff_coeff, MvPolynomial.optionEquivLeft_coeff_coeff] at h
  exact h
private def ambientIndex : Fin 4 ≃ Variables :=
  finSuccEquivLast.trans (Equiv.optionCongr finSuccEquivLast)
def ambientToJet : Ambient ≃+* Jet :=
  (MvPolynomial.renameEquiv FX ambientIndex).toRingEquiv.trans unflatten
theorem toJet_equiv : toJet = ambientToJet.symm.toRingHom := by
  have h : toJet.comp ambientToJet.toRingHom = RingHom.id Ambient := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change toJet (unflatten (MvPolynomial.rename ambientIndex (MvPolynomial.C a))) = _
      simp [unflatten_apply, toJet, toRoot, rootIncl, rootSeeds]
    · intro k
      change toJet (unflatten (MvPolynomial.rename ambientIndex (MvPolynomial.X k))) = _
      have hseed (i : Fin 2) : ambientIndex i.castSucc.castSucc = some (some i) := by
        unfold ambientIndex
        rw [Equiv.trans_apply, finSuccEquivLast_castSucc]
        change some (finSuccEquivLast i.castSucc) = _
        rw [finSuccEquivLast_castSucc]
      have h0 : ambientIndex 0 = some (some 0) := hseed 0
      have h1 : ambientIndex 1 = some (some 1) := hseed 1
      have h2 : ambientIndex 2 = some none := by
        change ambientIndex (Fin.last 2).castSucc = _
        unfold ambientIndex
        rw [Equiv.trans_apply, finSuccEquivLast_castSucc]
        change some (finSuccEquivLast (Fin.last 2)) = _
        rw [finSuccEquivLast_last]
      have h3 : ambientIndex 3 = none := by
        change ambientIndex (Fin.last 3) = _
        unfold ambientIndex
        rw [Equiv.trans_apply, finSuccEquivLast_last]
        rfl
      fin_cases k <;>
        simp [unflatten_apply, h0, h1, h2, h3, toJet, toRoot, rootIncl, rootSeeds]
  apply RingHom.ext
  intro P
  have hp := DFunLike.congr_fun h (ambientToJet.symm P)
  change toJet (ambientToJet (ambientToJet.symm P)) = ambientToJet.symm P at hp
  rwa [RingEquiv.apply_symm_apply] at hp
private def jetWeight : Variables → ℕ := fun o => o.elim 1 (fun a => a.elim 1 fun _ => 0)
private def seedWeight : Variables → ℕ := fun o => o.elim 0 (fun a => a.elim 0 fun _ => 1)
private theorem jetWeight_apply (j i : ℕ) (d : Fin 2 →₀ ℕ) :
    ((d.optionElim i).optionElim j).weight jetWeight = i + j := by
  unfold jetWeight
  rw [Finsupp.weight_optionElim, Finsupp.weight_elim_one_zero,
    Finsupp.optionElim_apply_none, one_mul, Nat.add_comm]
private theorem seedWeight_apply (j i : ℕ) (d : Fin 2 →₀ ℕ) :
    ((d.optionElim i).optionElim j).weight seedWeight = d.degree := by
  unfold seedWeight
  rw [Finsupp.weight_optionElim, Finsupp.weight_optionElim,
    zero_mul, zero_add, zero_mul, zero_add, ← Finsupp.degree_eq_weight_one]
private def rowDegree (weight : Variables → ℕ) (P : Jet) : ℕ :=
  (unflatten.symm P).weightedTotalDegree weight
private theorem rowDegree_mul (weight : Variables → ℕ) {P Q : Jet}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    rowDegree weight (P * Q) = rowDegree weight P + rowDegree weight Q := by
  unfold rowDegree
  rw [map_mul, MvPolynomial.weightedTotalDegree_mul]
  · simpa using hP
  · simpa using hQ
private theorem rowDegree_le_iff (weight : Variables → ℕ) (P : Jet) (n : ℕ) :
    rowDegree weight P ≤ n ↔
      ∀ j i (d : Fin 2 →₀ ℕ), ((P.coeff j).coeff i).coeff d ≠ 0 →
        ((d.optionElim i).optionElim j).weight weight ≤ n := by
  rw [rowDegree, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
  constructor
  · intro h j i d hd
    apply h
    exact MvPolynomial.mem_support_iff.mpr (by rwa [flatten_coeff])
  · intro h e he
    have heq : (e.some.some.optionElim (e.some none)).optionElim (e none) = e := by
      rw [Finsupp.optionElim_some, Finsupp.optionElim_some]
    rw [← heq]
    exact h _ _ _ (by rw [← flatten_coeff, heq]; exact MvPolynomial.mem_support_iff.mp he)
private theorem jetDegree_le_iff (P : Jet) (b : ℕ) :
    rowDegree jetWeight P ≤ b ↔
      ∀ j i, (P.coeff j).coeff i ≠ 0 → i + j ≤ b := by
  rw [rowDegree_le_iff]
  simp only [jetWeight_apply]
  constructor
  · intro h j i hji
    obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun hz => hji (MvPolynomial.support_eq_empty.mp hz))
    exact h j i d (MvPolynomial.mem_support_iff.mp hd)
  · intro h j i d hd
    exact h j i (fun hz => hd (by simp [hz]))
private theorem seedDegree_le_iff (P : Jet) (u : ℕ) :
    rowDegree seedWeight P ≤ u ↔ ∀ j i, ((P.coeff j).coeff i).totalDegree ≤ u := by
  rw [rowDegree_le_iff]
  simp only [seedWeight_apply, MvPolynomial.totalDegree, Finset.sup_le_iff,
    MvPolynomial.mem_support_iff]
  exact ⟨fun h j i d hd => h j i d hd, fun h j i d hd => h j i d hd⟩
private theorem ordinary_degrees {H : Equation} (hH : H ≠ 0) :
    H.natDegree ≤ rowDegree jetWeight (C H) ∧
      seedDegree H ≤ rowDegree seedWeight (C H) := by
  constructor
  · have htop : H.coeff H.natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hH
    simpa using (jetDegree_le_iff _ _).mp le_rfl 0 H.natDegree (by simpa using htop)
  · apply Finset.sup_le
    intro i _
    simpa using (seedDegree_le_iff (C H) _).mp le_rfl 0 i
theorem factor_caps {P D T : Jet} {H : Equation} {s : Shape}
    (hP : P ≠ 0) (hH : H ≠ 0) (hcap : RowCaps P s)
    (hf : P = D * (C H * T)) :
    seedDegree H ≤ s.U ∧ H.natDegree ≤ s.B ∧
      RowCaps T (residualShape s (seedDegree H) H.natDegree) := by
  have hprod : D * (C H * T) ≠ 0 := by rw [← hf]; exact hP
  have hD := left_ne_zero_of_mul hprod
  have hCT := right_ne_zero_of_mul hprod
  have hC := left_ne_zero_of_mul hCT
  have hT := right_ne_zero_of_mul hCT
  have hB : rowDegree jetWeight P ≤ s.B :=
    (jetDegree_le_iff _ _).mpr fun j i h => (hcap j i h).1
  have hU : rowDegree seedWeight P ≤ s.U := (seedDegree_le_iff _ _).mpr fun j i => by
    by_cases h : (P.coeff j).coeff i = 0
    · simp [h]
    · exact (hcap j i h).2.2
  have hJ : P.natDegree ≤ s.J := by
    have hp : P.coeff P.natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hP
    obtain ⟨i, hi⟩ := support_nonempty.mpr hp
    exact (hcap _ i (mem_support_iff.mp hi)).2.1
  rw [hf, rowDegree_mul _ hD hCT, rowDegree_mul _ hC hT] at hB hU
  rw [hf, natDegree_mul hD hCT, natDegree_mul hC hT] at hJ
  obtain ⟨hOrd, hSeed⟩ := ordinary_degrees hH
  refine ⟨by omega, by omega, ?_⟩
  have hbT : rowDegree jetWeight T ≤ s.B - H.natDegree := by omega
  have huT : rowDegree seedWeight T ≤ s.U - seedDegree H := by omega
  intro j i hij
  have hb := (jetDegree_le_iff T _).mp hbT j i hij
  have hu := (seedDegree_le_iff T _).mp huT j i
  have hjT := le_natDegree_of_ne_zero (show T.coeff j ≠ 0 from fun hz => hij (by simp [hz]))
  exact ⟨hb, Nat.le_min.mpr ⟨by omega, by omega⟩, hu⟩
theorem natDegree_zero_of_factors (D : Jet)
    (h : ∀ G : Jet, Irreducible G → G ∣ D → G.natDegree = 0) : D.natDegree = 0 := by
  induction D using WfDvdMonoid.induction_on_irreducible with
  | zero => exact natDegree_zero
  | unit D hD => exact natDegree_eq_zero_of_isUnit hD
  | mul Q G hQ hG ih =>
    rw [natDegree_mul hG.ne_zero hQ, h G hG (dvd_mul_right _ _),
      ih (fun F hF hd => h F hF (dvd_mul_of_dvd_right hd G)), zero_add]
theorem dvd_of_dvd_residual {P F : Jet} {s : Shape} (A : FixedPart P s)
    (h : F ∣ A.residual) : F ∣ P :=
  calc
    F ∣ fixedIncl A.equation * A.residual :=
      dvd_mul_of_dvd_right (α := Jet) h (fixedIncl A.equation)
    _ = P := A.factorization.symm
end
end K1_14_2_2_4_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace K1_14_2_2_7_3_3_1
noncomputable section
open K1_13_6_3_5_3 (CurveField CurvePlace poleOrder)
open K1_13_6_3_5_3_3 (finite_of_transcendental poleOrder_eq_zero_iff)
open K1_14_2_2_7_3_3 (PoleProfile)
open K1_14_3R_3_1 (functionDegree jetPencilDegree pencilAlgebra toFunction)
open K1_14_3R_3_1_3 (GaussAt PlaceResidue exists_gauss_extension inverseChart pencilAlgebra_polynomial placeWeight weightedPoleDegree)
open scoped BigOperators Polynomial WithZero
def c1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (x : F),
    Transcendental k x → Module.Finite (IntermediateField.adjoin k {x}) F →
      Module.Finite (Polynomial k) (inverseChart (k := k) x)
def c2 : Prop := K1_14_3R_3_1_3.c2
def c3 : Prop := K1_14_3R_3_1_3.c4
def c4 : Prop := K1_14_3R_3_1_3.c5
section Poles
variable {k F : Type} [Field k] [Field F] [Algebra k F]
private theorem pole_value_mono : Monotone (fun a : ℤᵐ⁰ => (WithZero.log a).toNat) := by
  intro a b hab
  by_cases ha : a = 0
  · simp [ha]
  · exact Int.toNat_le_toNat ((WithZero.log_le_log ha
      (ne_of_gt ((WithZero.pos_iff_ne_zero.mpr ha).trans_le hab))).mpr hab)
private theorem pole_add (p : CurvePlace k F) (a b : F) :
    poleOrder p.value (a + b) ≤ max (poleOrder p.value a) (poleOrder p.value b) :=
  (pole_value_mono (p.value.map_add a b)).trans pole_value_mono.map_max.le
private theorem pole_mul (p : CurvePlace k F) (a b : F) :
    poleOrder p.value (a * b) ≤ poleOrder p.value a + poleOrder p.value b := by
  unfold poleOrder
  obtain rfl | ha := eq_or_ne a 0
  · simp
  obtain rfl | hb := eq_or_ne b 0
  · simp
  rw [map_mul, WithZero.log_mul (by simpa using ha) (by simpa using hb)]
  omega
private theorem pole_scalar (p : CurvePlace k F) (a : k) :
    poleOrder p.value (algebraMap k F a) = 0 := by
  obtain rfl | ha := eq_or_ne a 0
  · simp [poleOrder]
  · simp [poleOrder, p.on_constants a ha]
private theorem pole_of_algebraic (p : CurvePlace k F) {x : F} (hx : IsAlgebraic k x) :
    poleOrder p.value x = 0 := by
  let : p.value.IsTrivialOn k := ⟨p.on_constants⟩
  obtain rfl | hx0 := eq_or_ne x 0
  · simp [poleOrder]
  · have hv : p.value x = 1 := by
      by_contra h
      exact (Valuation.transcendental_of_ne_one k x hx0 h) hx
    simp [poleOrder, hv]
private theorem poles_and_degree (h1 : c1) (h2 : c2) (hF : CurveField k F) (x : F) :
    (fun p : CurvePlace k F => poleOrder p.value x).HasFiniteSupport ∧
      (∀ p : CurvePlace k F, poleOrder p.value x ≠ 0 →
        FiniteDimensional k (PlaceResidue p)) ∧
      weightedPoleDegree (k := k) x = functionDegree k x := by
  by_cases hx : IsAlgebraic k x
  · have hp : ∀ p : CurvePlace k F, poleOrder p.value x = 0 :=
      fun p => pole_of_algebraic p hx
    refine ⟨?_, fun p h => (h (hp p)).elim, ?_⟩
    · simp [Function.HasFiniteSupport, Function.support, hp]
    · simp [weightedPoleDegree, functionDegree, hx, hp]
  · have hfinite := finite_of_transcendental hF hx
    exact h2 k F x hx hfinite (h1 k F x hx hfinite)
private theorem residue_finite (h1 : c1) (h2 : c2) (hF : CurveField k F) (p : CurvePlace k F) :
    FiniteDimensional k (PlaceResidue p) := by
  obtain ⟨a, ha⟩ := p.normalized (WithZero.exp 1)
  have h : poleOrder p.value a ≠ 0 := by simp [poleOrder, ha]
  exact (poles_and_degree h1 h2 hF a).2.1 p h
end Poles
section Pencil
variable {k F : Type} [Field k] [Field F] [Algebra k F]
local instance : Algebra (RatFunc k) (RatFunc F) := pencilAlgebra k (F := F)
private theorem gauss_constants {p : CurvePlace k F} {q : CurvePlace (RatFunc k) (RatFunc F)}
    (h : GaussAt p q) (x : F) : q.value (RatFunc.C x) = p.value x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · simpa [Polynomial.support_C hx] using h (Polynomial.C x)
private theorem place_ext {p q : CurvePlace k F} (h : p.value = q.value) : p = q := by
  cases p
  cases q
  cases h
  rfl
private theorem gauss_unique {p : CurvePlace k F} {q r : CurvePlace (RatFunc k) (RatFunc F)}
    (hq : GaussAt p q) (hr : GaussAt p r) : q = r := by
  apply place_ext
  apply Valuation.ext
  intro a
  induction a using RatFunc.induction_on with
  | _ P Q hQ => rw [q.value.map_div, r.value.map_div, hq P, hq Q, hr P, hr Q]
private def pencil (x y : F) : RatFunc F := RatFunc.C x + RatFunc.X * RatFunc.C y
private theorem gauss_pencil {p : CurvePlace k F} {q : CurvePlace (RatFunc k) (RatFunc F)}
    (h : GaussAt p q) (x y : F) :
    poleOrder q.value (pencil x y) = max (poleOrder p.value x) (poleOrder p.value y) := by
  let P : (Polynomial F) := Polynomial.C x + Polynomial.X * Polynomial.C y
  have hP : algebraMap (Polynomial F) (RatFunc F) P = pencil x y := by
    simp only [P, pencil, map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hc0 : P.coeff 0 = x := by simp [P]
  have hc1 : P.coeff 1 = y := by simp [P]
  have hrest (i : ℕ) (hi : 2 ≤ i) : P.coeff i = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    simp [P, add_comm]
  have hmax : P.support.sup (fun i => p.value (P.coeff i)) = max (p.value x) (p.value y) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases h0 : i = 0
      · simp [h0, hc0]
      by_cases h1 : i = 1
      · simp [h1, hc1]
      · simp [hrest i (by omega)]
    · have hcoeff (i : ℕ) : p.value (P.coeff i) ≤ P.support.sup (fun j => p.value (P.coeff j)) := by
        by_cases hi : P.coeff i = 0
        · simp [hi]
        · exact Finset.le_sup (f := fun j => p.value (P.coeff j))
            (Polynomial.mem_support_iff.mpr hi)
      exact max_le (hc0 ▸ hcoeff 0) (hc1 ▸ hcoeff 1)
  unfold poleOrder
  rw [← hP, h P, hmax, pole_value_mono.map_max]
private theorem pencil_pole_degree (h1 : c1) (h2 : c2) (h3 : c3) (h4 : c4)
    (hF : CurveField k F) (x y : F) :
    (∑ᶠ p : CurvePlace k F, placeWeight p * max (poleOrder p.value x) (poleOrder p.value y)) =
      jetPencilDegree k x y := by
  classical
  let lift (p : CurvePlace k F) := (exists_gauss_extension p).choose
  have hlift (p : CurvePlace k F) : GaussAt p (lift p) := (exists_gauss_extension p).choose_spec
  have hinj : Function.Injective lift := by
    intro p r he
    apply place_ext
    apply Valuation.ext
    intro a
    rw [← gauss_constants (hlift p), ← gauss_constants (hlift r), he]
  let g (q : CurvePlace (RatFunc k) (RatFunc F)) := placeWeight q * poleOrder q.value (pencil x y)
  have hsupp : Function.support g ⊆ Set.range lift := by
    intro q hq
    rcases h4 k F (residue_finite h1 h2 hF) q with htriv | ⟨p, hp⟩
    · have halg : algebraMap (RatFunc k) (RatFunc F) RatFunc.X = RatFunc.X := by
        simpa only [Polynomial.map_X, RatFunc.algebraMap_X] using
          (pencilAlgebra_polynomial (k := k) (F := F) Polynomial.X)
      have hX : q.value (RatFunc.X : RatFunc F) = 1 := by
        rw [← halg]
        exact q.on_constants _ RatFunc.X_ne_zero
      have hle : q.value (pencil x y) ≤ 1 := by
        unfold pencil
        apply (q.value.map_add _ _).trans
        rw [map_mul, hX, one_mul]
        exact max_le (htriv x) (htriv y)
      exact (hq (by simp [g, (poleOrder_eq_zero_iff _ _).2 hle])).elim
    · exact ⟨p, gauss_unique (hlift p) hp⟩
  have hsum : (∑ᶠ q, g q) = ∑ᶠ q ∈ Set.range lift, g q := by
    rw [← finsum_mem_support g]
    apply finsum_mem_inter_support_eq'
    intro q hq
    simp [hq, hsupp hq]
  calc
    _ = ∑ᶠ p, g (lift p) := by
      apply finsum_congr
      intro p
      simp only [g, gauss_pencil (hlift p), h3 k F p (residue_finite h1 h2 hF p) _ (hlift p)]
    _ = ∑ᶠ q ∈ Set.range lift, g q := (finsum_mem_range hinj).symm
    _ = weightedPoleDegree (k := RatFunc k) (pencil x y) := hsum.symm
    _ = jetPencilDegree k x y := (poles_and_degree h1 h2 (pencil_curve_field hF) _).2.2
end Pencil
theorem of_children (h1 : c1) (h2 : c2) (h3 : c3) (h4 : c4) : K1_14_2_2_7_3_3.c1 := by
  classical
  intro k A _ _ _ _ hft hdim x y
  let F := FractionRing A
  have hF : CurveField k F := affine_curve_field hdim
  let order (p : CurvePlace k F) (a : A) := poleOrder p.value (toFunction a)
  have hdegree (a : A) := poles_and_degree h1 h2 hF (toFunction a)
  obtain ⟨T, hT⟩ := hft.out
  let E : Set (CurvePlace k F) := ⋃ a : ↥T, Function.support (fun p => order p a.1)
  have hE : E.Finite := Set.finite_iUnion fun a : ↥T => (hdegree a.1).1
  let S := hE.toFinset
  have hz (p : CurvePlace k F) (hp : p ∉ S) (a : A) : order p a = 0 := by
    have ha : a ∈ Algebra.adjoin k (↑T : Set A) := by rw [hT]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem b hb =>
      by_contra hne
      apply hp
      exact hE.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨⟨b, hb⟩, hne⟩)
    | algebraMap c =>
      simpa [order, toFunction, IsScalarTower.algebraMap_apply k A F] using
        pole_scalar (F := F) p c
    | add a b _ _ ha hb =>
      exact Nat.eq_zero_of_le_zero (by simpa [order, toFunction, ha, hb] using
        (pole_add p (toFunction a) (toFunction b)).trans (show
          max (order p a) (order p b) ≤ 0 by simp [ha, hb]))
    | mul a b _ _ ha hb =>
      exact Nat.eq_zero_of_le_zero (by simpa [order, toFunction, ha, hb] using
        (pole_mul p (toFunction a) (toFunction b)).trans (show
          order p a + order p b ≤ 0 by simp [ha, hb]))
  let e := S.equivFin.symm
  have hsum (g : CurvePlace k F → ℕ) (hg : ∀ p ∉ S, g p = 0) :
      (∑ i, g (e i)) = ∑ᶠ p, g p := by
    rw [e.sum_comp (fun p : S => g p), Finset.sum_coe_sort]
    exact (finsum_eq_finsetSum_of_support_subset _ (fun p hp => by
      by_contra h
      exact hp (hg p h))).symm
  refine ⟨{
    places := S.card
    order := fun i => order (e i)
    weight := fun i => placeWeight (e i : CurvePlace k F)
    scalar := fun i c => by
      simpa [order, toFunction, IsScalarTower.algebraMap_apply k A F] using
        pole_scalar (F := F) (e i) c
    add := fun i a b => by simpa [order, toFunction] using pole_add (e i : CurvePlace k F) (toFunction a) (toFunction b)
    mul := fun i a b => by simpa [order, toFunction] using pole_mul (e i : CurvePlace k F) (toFunction a) (toFunction b)
    degree_eq := fun a => (hsum (fun p => placeWeight p * order p a)
      (fun p hp => by simp [hz p hp a])).trans (hdegree a).2.2
    pencil_eq := ?_ }⟩
  exact (hsum (fun p => placeWeight p * max (order p x) (order p y))
    (fun p hp => by simp [hz p hp x, hz p hp y])).trans
      (pencil_pole_degree h1 h2 h3 h4 hF _ _)
end
end K1_14_2_2_7_3_3_1
end
section
set_option autoImplicit false
namespace K1_14_2_2_7_3_3_1_1
open K1_14_3R_3_1_3 (chartAlgebra)
open K1_14_3R_3_1_3_1 (adjoin_inv finite_normalization fraction_chart fractionChartAlgebra polynomial_frobenius_lattices)
open scoped Polynomial
theorem proof : K1_14_2_2_7_3_3_1.c1 := by
  intro k F _ _ _ x hx hfinite
  have hxi : Transcendental k x⁻¹ := fun h => hx (IsAlgebraic.inv_iff.mp h)
  let K := IntermediateField.adjoin k ({x⁻¹} : Set F)
  let : Algebra (Polynomial k) F := chartAlgebra x⁻¹
  let : Algebra (Polynomial k) K := fractionChartAlgebra x⁻¹ hxi
  have : IsFractionRing (Polynomial k) K := (fraction_chart hxi).1
  have : IsScalarTower (Polynomial k) K F := (fraction_chart hxi).2
  have : Module.Finite K F := by
    change Module.Finite (IntermediateField.adjoin k ({x⁻¹} : Set F)) F
    rwa [adjoin_inv]
  exact finite_normalization (Polynomial k) K F (polynomial_frobenius_lattices k)
end K1_14_2_2_7_3_3_1_1
end
section
namespace K1_14_2_2_7_3_3_1_3
theorem proof : K1_14_2_2_7_3_3_1.c3 :=
  K1_14_3R_3_1_3_4.proof
end K1_14_2_2_7_3_3_1_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace K1_14_3R_3_1_3_2
noncomputable section
open K1_13_6_3_5_3 (CurvePlace poleOrder)
open K1_14_3R_3_1 (functionDegree)
open K1_14_3R_3_1_3 (PlaceResidue chartAlgebra placeConstants placeWeight weightedPoleDegree)
open scoped BigOperators Polynomial
section Residues
variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [IsScalarTower k (Polynomial k) F]
variable [IsDedekindDomain (Normalization k F)] [IsFractionRing (Normalization k F) F]
variable [Algebra k (Normalization k F)] [IsScalarTower k (Polynomial k) (Normalization k F)]
private def primeResidueEquiv (x : F) (hx : x ≠ 0) (hu : coordinate k F = x⁻¹)
    (P : OriginPrimes k F) [P.val.IsPrime] :
    P.val.ResidueField ≃ₐ[k] PlaceResidue (primePole x hx hu P).val := by
  let B := Normalization k F
  let p := (primePole x hx hu P).val
  let Q := primeAtOrigin (hu.symm ▸ inv_ne_zero hx) P
  let T := Q.valuationSubringAtPrime F
  have : IsLocalization P.val.primeCompl T := by
    change IsLocalization Q.asIdeal.primeCompl (Q.valuationSubringAtPrime F)
    infer_instance
  let loc : Localization.AtPrime P.val ≃ₐ[B] T :=
    IsLocalization.algEquiv P.val.primeCompl _ _
  have hT : T.toSubring = p.value.valuationSubring.toSubring :=
    congrArg ValuationSubring.toSubring (Q.valuationSubringAtPrime_eq_valuationSubring (K := F))
  let e : Localization.AtPrime P.val ≃+* p.value.valuationSubring :=
    loc.toRingEquiv.trans (RingEquiv.subringCongr hT)
  refine { IsLocalRing.ResidueField.mapEquiv e with commutes' := fun a => ?_ }
  change IsLocalRing.ResidueField.mapEquiv e
      (IsLocalRing.residue _ (algebraMap k (Localization.AtPrime P.val) a)) =
    IsLocalRing.residue _ (placeConstants p a)
  rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
  congr 1
  apply Subtype.ext
  rw [IsScalarTower.algebraMap_apply k B (Localization.AtPrime P.val)]
  change (RingEquiv.subringCongr hT (loc (algebraMap B _ (algebraMap k B a)))).val = _
  rw [RingEquiv.coe_subringCongr_apply, loc.commutes]
  change algebraMap B F (algebraMap k B a) = algebraMap k F a
  rw [IsScalarTower.algebraMap_apply k (Polynomial k) B, ← IsScalarTower.algebraMap_apply (Polynomial k) B F,
    ← IsScalarTower.algebraMap_apply k (Polynomial k) F]
private theorem primePole_residue [Module.Finite (Polynomial k) (Normalization k F)]
    (x : F) (hx : x ≠ 0) (hu : coordinate k F = x⁻¹) (P : OriginPrimes k F) :
    FiniteDimensional k (PlaceResidue (primePole x hx hu P).val) ∧
      placeWeight (primePole x hx hu P).val = P.val.inertiaDeg (Polynomial k) := by
  let B := Normalization k F
  let p := origin k
  let Q := P.val
  let R := (Polynomial k) ⧸ p
  let S := B ⧸ Q
  have : Q.IsPrime := P.property.1
  have : Q.LiesOver p := P.property.2
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q p
  let : Field R := Ideal.Quotient.field p
  let : Field S := Ideal.Quotient.field Q
  let e : S ≃ₐ[k] PlaceResidue (primePole x hx hu P).val :=
    (AlgEquiv.ofBijective (IsScalarTower.toAlgHom k S Q.ResidueField)
      Q.bijective_algebraMap_quotient_residueField).trans (primeResidueEquiv x hx hu P)
  have : Module.Finite k R := Module.Finite.of_surjective
    (originQuotient (k := k)).symm.toLinearMap (originQuotient (k := k)).symm.surjective
  have : Module.Finite (Polynomial k) S := Module.Finite.of_surjective
    (IsScalarTower.toAlgHom (Polynomial k) B S).toLinearMap (Ideal.Quotient.mk_surjective (I := Q))
  have : Module.Finite R S := Module.Finite.of_restrictScalars_finite (Polynomial k) R S
  have : Module.Finite k S := Module.Finite.trans R S
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, ?_⟩
  have hrank : Module.finrank k R = 1 :=
    (originQuotient (k := k)).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  rw [placeWeight, ← e.toLinearEquiv.finrank_eq, Ideal.inertiaDeg_eq_of_isMaximal p Q,
    ← Module.finrank_mul_finrank k R S, hrank, one_mul]
end Residues
theorem proof : K1_14_3R_3_1_3.c2 := by
  classical
  intro k F _ _ _ x hx hfield hnorm
  let : Algebra (Polynomial k) F := chartAlgebra (k := k) x⁻¹
  have : IsScalarTower k (Polynomial k) F := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap k F a = Polynomial.aeval x⁻¹ (Polynomial.C a)
    rw [Polynomial.aeval_C]
  have hu : coordinate k F = x⁻¹ := Polynomial.aeval_X _
  have htr : Transcendental k (coordinate k F) := by
    rw [hu]
    exact fun hi => hx (IsAlgebraic.inv_iff.mp hi)
  have : FiniteDimensional (chartField (k := k) (coordinate k F)) F := by
    rw [hu, chartField_inv]
    exact hfield
  let B := Normalization k F
  have : Module.Finite (Polynomial k) B := hnorm
  have : IsDedekindDomain B := normalization_dedekind htr
  have : IsFractionRing B F := normalization_fraction htr
  let : Algebra k B := Algebra.compHom B (algebraMap k (Polynomial k))
  have : IsScalarTower k (Polynomial k) B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.IsTorsionFree (Polynomial k) B := normalization_torsionFree htr
  have : Module.Free (Polynomial k) B := inferInstance
  let e := Equiv.ofBijective (primePole x hx.ne_zero hu) (primePole_bijective x hx.ne_zero hu)
  have hres (P : OriginPrimes k F) :=
    primePole_residue x hx.ne_zero hu P
  have : Fintype (PolePlaces k F x) := Fintype.ofEquiv (OriginPrimes k F) e
  let f := fun v : CurvePlace k F => placeWeight v * poleOrder v.value x
  have hf : Finite (Function.support (fun v : CurvePlace k F => poleOrder v.value x)) := by
    change Finite (PolePlaces k F x)
    infer_instance
  refine ⟨Set.finite_coe_iff.mp hf, ?_, ?_⟩
  · intro v hv
    obtain ⟨P, hP⟩ := e.surjective ⟨v, hv⟩
    have hv' : (primePole x hx.ne_zero hu P).val = v := congrArg Subtype.val hP
    rw [← hv']
    exact (hres P).1
  change finsum f = functionDegree k x
  calc
    finsum f = ∑ᶠ v : PolePlaces k F x, f v.val := by
      rw [finsum_subtype_eq_finsum_cond, ← finsum_mem_univ f]
      exact finsum_mem_inter_support_eq' f Set.univ {v | poleOrder v.value x ≠ 0}
        fun v hv => iff_of_true (Set.mem_univ _) (fun h => hv (by simp [f, h]))
    _ = ∑ᶠ P : OriginPrimes k F, P.val.ramificationIdx (Polynomial k) * P.val.inertiaDeg (Polynomial k) := by
      symm
      apply finsum_eq_of_bijective e e.bijective
      intro P
      change _ = placeWeight (primePole x hx.ne_zero hu P).val *
        poleOrder (primePole x hx.ne_zero hu P).val.value x
      rw [(hres P).2, primePole_order, mul_comm]
    _ = Module.finrank (Polynomial k) B := by
      rw [finsum_eq_sum_of_fintype, Ideal.sum_ramification_inertia_eq_finrank]
    _ = functionDegree k x := by
      rw [normalization_rank htr, hu, chartField_inv, functionDegree, ite_eq_right hx]
end
end K1_14_3R_3_1_3_2
end
end
end UnitLegacyPart153

section UnitLegacyPart154
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_Fast072
set_option autoImplicit true
section
namespace K1_14_2_2_7_3_3_1_2
theorem proof : K1_14_2_2_7_3_3_1.c2 :=
  K1_14_3R_3_1_3_2.proof
end K1_14_2_2_7_3_3_1_2
end
section
namespace K1_14_4
noncomputable section
open K1_14 Finset
open scoped BigOperators
theorem shapeSum_swap (s : Shape) (g : ℕ → ℕ → ℕ) :
    (∑ j ∈ range (s.J + 1), ∑ q ∈ Ico j (s.B + 1), g q j) = shapeSum s g := by
  have h (j : ℕ) : (range (s.B + 1)).filter (j ≤ ·) = Ico j (s.B + 1) := by
    ext q
    simp [and_comm]
  simp_rw [← h, sum_filter, shapeSum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter]
  congr 1
  ext j
  simp
  omega
theorem slots_antitone (U : ℕ) : Antitone (slots U) := by
  intro a b hab
  by_cases hb : b ≤ U
  · have ha := hab.trans hb
    rw [slots, ite_eq_left hb, slots, ite_eq_left ha]
    unfold triangle
    have h := Nat.sub_le_sub_left hab U
    exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  · simp [slots, hb]
theorem sum_slot_drops (A : ℕ → ℕ) (hm : Antitone A) (n L : ℕ) :
    (∑ r ∈ range n, if r < L then A r - A (r + 1) else 0) + A (min n L) = A 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : n < L
    · rw [min_eq_left h.le] at ih
      rw [ite_eq_left h, min_eq_left (by omega : n + 1 ≤ L)]
      rw [add_assoc, Nat.sub_add_cancel (hm (show n ≤ n + 1 by omega))]
      exact ih
    · rw [min_eq_right (by omega : L ≤ n)] at ih
      rwa [ite_eq_right h, add_zero, min_eq_right (by omega : L ≤ n + 1)]
theorem sum_interval (top j t d c : ℕ) (hj : j ≤ t) :
    (∑ W ∈ range top, if t ≤ W + j ∧ W + d < top then c else 0) =
      c * (top + j - t - d) := by
  have hI : (range top).filter (fun W => t ≤ W + j ∧ W + d < top) =
      Ico (t - j) (top - d) := by
    ext W
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [← sum_filter, hI]
  have hwidth : top - d - (t - j) = top + j - t - d := by omega
  simp [hwidth, Nat.mul_comm]
theorem power_threshold (top step W j r : ℕ) (hW : W < top) (hs : 0 < step) :
    r < 1 + (top - 1 - W) / step - j ↔ W + step * (j + r) < top := by
  have h : r < 1 + (top - 1 - W) / step - j ↔ j + r ≤ (top - 1 - W) / step := by omega
  rw [h, Nat.le_div_iff_mul_le hs, Nat.mul_comm (j + r)]
  omega
end
end K1_14_4
end
end Merged_Fast072
section Merged_Fast074
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_4_3
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 Polynomial
def c1 : Prop :=
  ∀ (I : Ideal Ambient) (hI : Active I) (f : Equation),
    dual I → Irreducible f → 0 < f.natDegree → f.natDegree < p →
    I.comap ordinaryIncl = Ideal.span {f} →
    letI : I.IsPrime := hI.prime
    let a := parentLocalMap I
    Prime (a (ordinaryIncl f)) ∧ ∃ t, I.map a = Ideal.span {a (ordinaryIncl f), t}
def c2 : Prop :=
  ∀ (I : Ideal Ambient) (hI : Active I) (f : Equation),
    ¬ dual I → Irreducible f → 0 < f.natDegree → seedDegree f < p →
    I.comap ordinaryIncl = Ideal.span {f} →
    letI : I.IsPrime := hI.prime
    let a := parentLocalMap I
    let q := jetQuotientMap I
    let f' := q (a (ordinaryIncl f))
    Function.Injective (fun x : JetQuotient I => f' * x) ∧
      (I.map a).map q = Ideal.span {f'}
theorem of_children (h1 : c1) (h2 : c2) : K1_14_2_2_4.c3 := by
  intro H P I m r hH hs hy hI hr hrm hhigh ho
  by_cases hmem : ordinaryIncl H ∈ I
  · obtain ⟨f, g, e, hfac, he, hf, hpos, hdeg, hseed, hcontract, hg⟩ :=
      ordinary_factorization hI hH hhigh hmem
    have hpow : orderOn I (C (f ^ e) * P) m := by
      have hrow : C H * P = C g * (C (f ^ e) * P) := by
        rw [hfac, map_mul, mul_comm (C (f ^ e)) (C g), mul_assoc]
      apply cancel_unit hI.prime hg
      rwa [← hrow]
    refine cancel_power (f := f) ?_ he hrm hpow
    have : I.IsPrime := hI.prime
    intro Q n hQ
    by_cases hd : dual I
    · obtain ⟨hprime, t, ht⟩ := h1 I hI f hd hf hpos (hdeg.trans_lt hy) hcontract
      apply (order_dual_iff I hd Q n).mpr
      apply cancel_pair hprime ht
      simpa only [map_mul, ordinaryIncl_apply] using
        (order_dual_iff I hd (C f * Q) (n + 1)).mp hQ
    · obtain ⟨hinj, hgen⟩ := h2 I hI f hd hf hpos (hseed.trans_lt hs) hcontract
      apply (order_rankOne_iff I hd Q n).mpr
      apply cancel_principal hgen hinj
      simpa only [map_mul, ordinaryIncl_apply] using
        (order_rankOne_iff I hd (C f * Q) (n + 1)).mp hQ
  · exact lower_order (by omega) (cancel_unit hI.prime hmem ho)
end
end K1_14_2_2_4_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace K1_14_2_2_4_3_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 K1_14_2_2_4_3
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev Reduction (I : Ideal Ambient) := MvPolynomial (Fin 2) (JetImageRing I)
abbrev GenericFibre (I : Ideal Ambient) := MvPolynomial (Fin 2) (JetImageField I)
def reduceJets (I : Ideal Ambient) : Ambient →+* Reduction I :=
  specializeJets (Ideal.Quotient.mk (I.comap jetInclude))
abbrev fibreDenominators (I : Ideal Ambient) : Submonoid (Reduction I) :=
  (JetImageRing I)⁰.map (MvPolynomial.C (σ := Fin 2))
private theorem presentation_jetInclude : seedPresentation.toRingHom.comp jetInclude = MvPolynomial.C := by
  apply MvPolynomial.ringHom_ext
  · simp [jetInclude]
  · intro i
    change seedPresentation (MvPolynomial.rename (Fin.natAdd 2) (MvPolynomial.X i)) = _
    rw [MvPolynomial.rename_X]
    exact seedPresentation_jet i
theorem specialize_jetInclude {A : Type*} [CommRing A] (q : Seeds →+* A) (s : Seeds) :
    specializeJets q (jetInclude s) = MvPolynomial.C (q s) := by
  change MvPolynomial.map q (seedPresentation (jetInclude s)) = _
  rw [show seedPresentation (jetInclude s) = MvPolynomial.C s from
      RingHom.congr_fun presentation_jetInclude s,
    MvPolynomial.map_C]
theorem reduce_surjective (I : Ideal Ambient) : Function.Surjective (reduceJets I) :=
  (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp seedPresentation.surjective
theorem reduce_kernel (I : Ideal Ambient) : RingHom.ker (reduceJets I) = jetImageIdeal I := by
  rw [reduceJets, specializeJets, ← RingHom.comap_ker, MvPolynomial.ker_map,
    ← presentation_jetInclude, ← Ideal.map_map,
    Ideal.comap_map_of_bijective seedPresentation.toRingHom seedPresentation.bijective, Ideal.mk_ker]
  exact (imageIdeal_eq I).symm
theorem fibre_comp (I : Ideal Ambient) :
    imageFibreMap I = (algebraMap (Reduction I) (GenericFibre I)).comp (reduceJets I) := by
  apply RingHom.ext
  intro z
  change MvPolynomial.map ((algebraMap (JetImageRing I) (JetImageField I)).comp
    (Ideal.Quotient.mk (I.comap jetInclude))) (seedPresentation z) = _
  rw [← MvPolynomial.map_map]
  rfl
theorem image_le (I : Ideal Ambient) : jetImageIdeal I ≤ I :=
  Ideal.map_le_iff_le_comap.mpr le_rfl
private theorem disjoint_denominators (I : Ideal Ambient) [I.IsPrime] :
    Disjoint (fibreDenominators I : Set (Reduction I)) (I.map (reduceJets I) : Set (Reduction I)) := by
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  rw [Set.disjoint_left]
  rintro _ ⟨d, hd, rfl⟩ hm
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.comap jetInclude) d
  have hs : reduceJets I (jetInclude s) = MvPolynomial.C (Ideal.Quotient.mk (I.comap jetInclude) s) :=
    specialize_jetInclude _ s
  rw [← hs] at hm
  change jetInclude s ∈ (I.map (reduceJets I)).comap (reduceJets I) at hm
  rw [Ideal.comap_map_of_surjective _ (reduce_surjective I), ← RingHom.ker_eq_comap_bot, reduce_kernel,
    sup_eq_left.mpr (image_le I)] at hm
  exact (nonZeroDivisors.ne_zero hd) (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
theorem fibre_prime (I : Ideal Ambient) [I.IsPrime] : (I.map (imageFibreMap I)).IsPrime := by
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  have hp : (I.map (reduceJets I)).IsPrime :=
    Ideal.map_isPrime_of_surjective (reduce_surjective I) (reduce_kernel I ▸ image_le I)
  rw [fibre_comp, ← Ideal.map_map]
  exact IsLocalization.isPrime_of_isPrime_disjoint (fibreDenominators I) (GenericFibre I)
    _ hp (disjoint_denominators I)
theorem fibre_comap (I : Ideal Ambient) [I.IsPrime] :
    (I.map (imageFibreMap I)).comap (imageFibreMap I) = I := by
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  have hp : (I.map (reduceJets I)).IsPrime :=
    Ideal.map_isPrime_of_surjective (reduce_surjective I) (reduce_kernel I ▸ image_le I)
  have hu := IsLocalization.under_map_of_isPrime_disjoint (fibreDenominators I)
    (GenericFibre I) hp (disjoint_denominators I)
  rw [Ideal.under_def] at hu
  rw [fibre_comp, ← Ideal.map_map, ← Ideal.comap_comap, hu,
    Ideal.comap_map_of_surjective _ (reduce_surjective I), ← RingHom.ker_eq_comap_bot, reduce_kernel,
    sup_eq_left.mpr (image_le I)]
private theorem image_ne_bot (I : Ideal Ambient) (hI : Active I) (hd : ¬ dual I) :
    jetImageIdeal I ≠ ⊥ := by
  have : I.IsPrime := hI.prime
  intro hJ
  let S := Seeds⁰.map (MvPolynomial.C (σ := Fin 2))
  let e := seedPresentation.toRingHom
  have hdisj : Disjoint (S : Set (MvPolynomial (Fin 2) Seeds)) (I.map e : Set _) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ h
    rw [← show e (jetInclude s) = MvPolynomial.C s from RingHom.congr_fun presentation_jetInclude s] at h
    change jetInclude s ∈ (I.map e).comap e at h
    rw [Ideal.comap_map_of_bijective e seedPresentation.bijective] at h
    have hj : jetInclude s ∈ jetImageIdeal I := by
      rw [jetImageIdeal, imageIdeal_eq]
      exact Ideal.mem_map_of_mem jetInclude h
    have hz : jetInclude s = 0 := Ideal.mem_bot.mp (hJ ▸ hj)
    have hinj : Function.Injective jetInclude := MvPolynomial.rename_injective _ (Fin.natAdd_injective 2 2)
    exact nonZeroDivisors.ne_zero hs (hinj (hz.trans (map_zero jetInclude).symm))
  have he : mapGenericJets = (algebraMap (MvPolynomial (Fin 2) Seeds) FibreRing).comp e := by
    rw [mapGenericJets_eq]
    rfl
  have hp : (I.map e).IsPrime := by
    exact Ideal.map_isPrime_of_surjective (f := e) seedPresentation.surjective (by
      rw [(RingHom.injective_iff_ker_eq_bot e).mp seedPresentation.injective]
      exact bot_le)
  have hprime : (I.map mapGenericJets).IsPrime := by
    rw [he, ← Ideal.map_map]
    exact IsLocalization.isPrime_of_isPrime_disjoint S FibreRing _ hp hdisj
  have : Nontrivial (OverJets I) := Ideal.Quotient.nontrivial_iff.mpr hprime.ne_top
  have := hI.jet_finite
  exact hd Module.finrank_pos
private theorem fibre_height_le_one (I : Ideal Ambient) (hI : Active I) (hd : ¬ dual I) :
    (I.map (imageFibreMap I)).height ≤ 1 := by
  have : I.IsPrime := hI.prime
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  let F := imageFibreMap I
  let J := I.map F
  have hprime : J.IsPrime := fibre_prime I
  let E : Ideal (GenericFibre I) ↪o Ideal Ambient :=
    (IsLocalization.orderEmbedding (fibreDenominators I) (GenericFibre I)).comp
      (Ideal.orderEmbeddingOfSurjective (reduceJets I) (reduce_surjective I))
  have hE (P : Ideal (GenericFibre I)) : E P = P.comap F := by
    change (P.comap (algebraMap (Reduction I) (GenericFibre I))).comap (reduceJets I) =
      P.comap (imageFibreMap I)
    rw [Ideal.comap_comap, fibre_comp]
  rw [show (I.map (imageFibreMap I)).height = Order.height (⟨J, hprime⟩ : PrimeSpectrum _) from
    PrimeSpectrum.height_eq_orderHeight ⟨J, hprime⟩]
  by_contra! hh
  obtain ⟨P, Q, hQP, hPJ⟩ := Order.one_lt_height_iff.mp hh
  have : (E Q.asIdeal).IsPrime := (hE Q.asIdeal).symm ▸ Ideal.comap_isPrime F Q.asIdeal
  have : (E P.asIdeal).IsPrime := (hE P.asIdeal).symm ▸ Ideal.comap_isPrime F P.asIdeal
  have hQP' : E Q.asIdeal < E P.asIdeal := E.strictMono (show Q.asIdeal < P.asIdeal from hQP)
  have hPI : E P.asIdeal < I := by
    have h := E.strictMono (show P.asIdeal < J from hPJ)
    rwa [hE J, fibre_comap I] at h
  have hQ : (⊥ : Ideal Ambient) < E Q.asIdeal := by
    refine (bot_lt_iff_ne_bot.mpr (image_ne_bot I hI hd)).trans_le ?_
    rw [hE, show F = imageFibreMap I from rfl, fibre_comp, ← Ideal.comap_comap,
      ← reduce_kernel, RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le
  have hdim : ringKrullDim Ambient = 4 := by simp [Ambient, ringKrullDim_eq_zero_of_field]
  have hbad : (5 : WithBot ℕ∞) ≤ 4 := calc
    5 = ((ringKrullDim (CoordinateRing I) + 1) + 1) + 1 := by rw [hI.dimension]; decide
    _ ≤ (ringKrullDim (Ambient ⧸ E P.asIdeal) + 1) + 1 :=
      add_le_add (add_le_add (Ideal.ringKrullDim_quotient_succ_le_of_lt hPI) le_rfl) le_rfl
    _ ≤ ringKrullDim (Ambient ⧸ E Q.asIdeal) + 1 :=
      add_le_add (Ideal.ringKrullDim_quotient_succ_le_of_lt hQP') le_rfl
    _ ≤ ringKrullDim (Ambient ⧸ (⊥ : Ideal Ambient)) :=
      Ideal.ringKrullDim_quotient_succ_le_of_lt hQ
    _ = 4 := (RingEquiv.quotientBot Ambient).ringKrullDim.trans hdim
  exact (by decide : ¬ (5 : WithBot ℕ∞) ≤ 4) hbad
theorem fibre_principal (I : Ideal Ambient) (hI : Active I) (hd : ¬ dual I)
    (hne : I.map (imageFibreMap I) ≠ ⊥) :
    ∃ g : GenericFibre I, I.map (imageFibreMap I) = Ideal.span {g} := by
  have : I.IsPrime := hI.prime
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  have : UniqueFactorizationMonoid (JetImageField I) := PrincipalIdealRing.to_uniqueFactorizationMonoid
  have : UniqueFactorizationMonoid (GenericFibre I) := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  have := fibre_prime I
  have hlt : (⊥ : Ideal (GenericFibre I)) < I.map (imageFibreMap I) := bot_lt_iff_ne_bot.mpr hne
  have hlo : 1 ≤ (I.map (imageFibreMap I)).height := by
    simpa only [Ideal.height_bot, zero_add] using Ideal.height_add_one_le_of_lt_of_isPrime hlt
  exact (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    (le_antisymm (fibre_height_le_one I hI hd) hlo)).principal
end
end K1_14_2_2_4_3_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_4_3_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2_4_3 Polynomial
private def lastEquiv (n : ℕ) :
    Polynomial (MvPolynomial (Fin n) FX) ≃+* MvPolynomial (Fin (n + 1)) FX :=
  (MvPolynomial.optionEquivLeft FX (Fin n)).symm.toRingEquiv.trans
    (MvPolynomial.renameEquiv FX (finSuccEquivLast (n := n)).symm).toRingEquiv
private theorem lastEquiv_X (n : ℕ) :
    lastEquiv n Polynomial.X = MvPolynomial.X (Fin.last n) := by
  change MvPolynomial.rename _ ((MvPolynomial.optionEquivLeft FX (Fin n)).symm Polynomial.X) = _
  simp
private theorem lastEquiv_C (n : ℕ) (x : MvPolynomial (Fin n) FX) :
    lastEquiv n (C x) = MvPolynomial.rename Fin.castSucc x := by
  have h : (MvPolynomial.optionEquivLeft FX (Fin n)).symm (C x) =
      MvPolynomial.rename some x := by
    change (Polynomial.aevalTower (MvPolynomial.rename some) (MvPolynomial.X none)) (C x) = _
    simp
  change MvPolynomial.rename _ ((MvPolynomial.optionEquivLeft FX (Fin n)).symm (C x)) = _
  have he : (finSuccEquivLast (n := n)).symm ∘ some = Fin.castSucc := by
    funext i
    simp
  rw [h, MvPolynomial.rename_rename, he]
private theorem castLE_succ (n : ℕ) :
    (Fin.castLE (Nat.le_succ n) : Fin n → Fin (n + 1)) = Fin.castSucc := by
  funext i
  apply Fin.ext
  rfl
private def jetEquiv : Jet ≃+* Ambient :=
  (Polynomial.mapEquiv (lastEquiv 2)).trans (lastEquiv 3)
private theorem jetEquiv_toRingHom : jetEquiv.toRingHom = toJet := by
  have hroot : (lastEquiv 2).toRingHom = toRoot := by
    apply Polynomial.ringHom_ext
    · intro x
      simpa [toRoot, rootSeeds, castLE_succ] using lastEquiv_C 2 x
    · simpa [toRoot, Polynomial.coe_eval₂RingHom] using lastEquiv_X 2
  apply Polynomial.ringHom_ext
  · intro x
    change lastEquiv 3 ((C x).map (lastEquiv 2).toRingHom) = toJet (C x)
    rw [Polynomial.map_C, lastEquiv_C, hroot]
    simp [toJet, rootIncl, castLE_succ]
  · change lastEquiv 3 (Polynomial.X.map (lastEquiv 2).toRingHom) = toJet Polynomial.X
    rw [Polynomial.map_X, lastEquiv_X]
    simp [toJet]
attribute [local instance] Polynomial.algebra in
private theorem generators_of_contraction {R T : Type*} [CommRing R] [CommRing T]
    (P : Ideal (Polynomial R)) [P.IsPrime] (f : R) (hf : P.comap C = Ideal.span {f})
    (b : (Polynomial R) →+* T) (hb : ∀ x ∉ P, IsUnit (b x)) :
    ∃ t, P.map b = Ideal.span {b (C f), t} := by
  let q := P.comap C
  let Rq := Localization.AtPrime q
  let M := q.primeCompl.map (C : R →+* (Polynomial R))
  let g : (Polynomial R) →+* (Polynomial Rq) := algebraMap (Polynomial R) (Polynomial Rq)
  have : IsLocalization M (Polynomial Rq) := Polynomial.isLocalization q.primeCompl Rq
  let J := P.map g
  have hdisjoint : Disjoint (M : Set (Polynomial R)) (P : Set (Polynomial R)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  let : J.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M (Polynomial Rq) P inferInstance hdisjoint
  have hqspan : q.map (algebraMap R Rq) = Ideal.span {algebraMap R Rq f} := by
    change (P.comap C).map _ = _
    rw [hf, Ideal.map_span, Set.image_singleton]
  have hm : IsLocalRing.maximalIdeal Rq = Ideal.span {algebraMap R Rq f} :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal q Rq).symm.trans hqspan
  have hCg : g (C f) = C (algebraMap R Rq f) := by
    change (C f).map (algebraMap R Rq) = _
    rw [Polynomial.map_C]
  have hfP : C f ∈ P := by
    change f ∈ P.comap C
    rw [hf]
    exact Ideal.mem_span_singleton_self f
  have hcontract : J.comap C = IsLocalRing.maximalIdeal Rq := by
    refine le_antisymm (IsLocalRing.le_maximalIdeal_of_isPrime (J.comap C)) ?_
    rw [hm, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, ← hCg]
    exact Ideal.mem_map_of_mem g hfP
  have hbase : (J.comap C).map C = Ideal.span {g (C f)} := by
    rw [hcontract, hm, Ideal.map_span, Set.image_singleton, hCg]
  obtain ⟨v, hv⟩ : ∃ v : (Polynomial Rq), J = Ideal.span {g (C f), v} := by
    by_cases he : J = (J.comap C).map C
    · exact ⟨0, by rw [he, hbase, Ideal.span_pair_zero]⟩
    · have hmax : (J.comap C).IsMaximal :=
        hcontract.symm ▸ IsLocalRing.maximalIdeal.isMaximal Rq
      obtain ⟨v, _, hv⟩ := Polynomial.exists_monic_span_sup_map_eq Rq J hmax he
      exact ⟨v, by rw [hv, hbase, Ideal.span_insert]⟩
  have hu : ∀ y : M, IsUnit (b y) := by
    rintro ⟨_, x, hx, rfl⟩
    exact hb _ hx
  let l := IsLocalization.lift (S := (Polynomial Rq)) hu
  have hl (x : (Polynomial R)) : l (g x) = b x := IsLocalization.lift_eq hu x
  have hcomp : l.comp g = b := RingHom.ext hl
  refine ⟨l v, ?_⟩
  calc
    P.map b = J.map l := by
      change P.map b = (P.map g).map l
      rw [Ideal.map_map, hcomp]
    _ = Ideal.span {b (C f), l v} := by
      rw [hv, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, hl]
theorem proof : K1_14_2_2_4_3.c1 := by
  intro I hI f _ hirr _ _ hcon
  let : I.IsPrime := hI.prime
  let a := parentLocalMap I
  change Prime (a (ordinaryIncl f)) ∧ ∃ t, I.map a = Ideal.span {a (ordinaryIncl f), t}
  have he : jetEquiv.toRingHom.comp (C : Equation →+* Jet) = ordinaryIncl := by
    rw [jetEquiv_toRingHom, ordinaryIncl]
  have heval : jetEquiv (C f) = ordinaryIncl f := RingHom.congr_fun he f
  have hfPrime : Prime f := by
    apply (Ideal.span_singleton_prime hirr.ne_zero).mp
    rw [← hcon]
    infer_instance
  have hfAmbient : Prime (ordinaryIncl f) := by
    rw [← heval]
    exact (MulEquiv.prime_iff jetEquiv).mpr (Polynomial.prime_C_iff.mpr hfPrime)
  have hle : Ideal.span {ordinaryIncl f} ≤ I := by
    rw [Ideal.span_singleton_le_iff_mem]
    change f ∈ I.comap ordinaryIncl
    rw [hcon]
    exact Ideal.mem_span_singleton_self f
  have hprime : Prime (a (ordinaryIncl f)) := by
    have hne : a (ordinaryIncl f) ≠ 0 := by
      simpa only [a, map_zero] using
        (IsLocalization.injective (ParentLocal I) I.primeCompl_le_nonZeroDivisors).ne
          hfAmbient.ne_zero
    apply (Ideal.span_singleton_prime hne).mp
    rw [← Set.image_singleton, ← Ideal.map_span]
    have : (Ideal.span {ordinaryIncl f}).IsPrime :=
      (Ideal.span_singleton_prime hfAmbient.ne_zero).mpr hfAmbient
    exact Ideal.isPrime_map_of_isLocalizationAtPrime I hle
  refine ⟨hprime, ?_⟩
  let P := I.comap jetEquiv.toRingHom
  let b := a.comp jetEquiv.toRingHom
  have hp : P.comap C = Ideal.span {f} := by
    change (I.comap jetEquiv.toRingHom).comap C = _
    rw [Ideal.comap_comap, he, hcon]
  have hb (x : Jet) (hx : x ∉ P) : IsUnit (b x) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (ParentLocal I) I (jetEquiv x)).mpr hx
  obtain ⟨t, ht⟩ := generators_of_contraction P f hp b hb
  refine ⟨t, ?_⟩
  have hmap : P.map b = I.map a := by
    change P.map (a.comp jetEquiv.toRingHom) = _
    rw [← Ideal.map_map]
    congr 1
    exact Ideal.map_comap_of_surjective jetEquiv.toRingHom jetEquiv.surjective I
  rw [← hmap, ht]
  change Ideal.span {a (jetEquiv (C f)), t} = _
  rw [heval]
end
end K1_14_2_2_4_3_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace K1_14_2_2_4_3_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 K1_14_2_2_4_3
open MvPolynomial
open scoped Polynomial
private def seedView : Equation ≃ₐ[FX] MvPolynomial (Fin 2) (Polynomial FX) :=
  (optionEquivLeft FX (Fin 2)).symm.trans (optionEquivRight FX (Fin 2))
private theorem seedView_C (a : Seeds) : seedView (Polynomial.C a) = map Polynomial.C a := by
  have h : seedView.toRingHom.comp (Polynomial.C : Seeds →+* Equation) =
      map (Polynomial.C : FX →+* (Polynomial FX)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [seedView, optionEquivLeft_symm_C_C]
    · intro i
      simp [seedView, optionEquivLeft_symm_C_X]
  exact RingHom.congr_fun h a
private theorem seedView_X : seedView Polynomial.X = C (Polynomial.X : (Polynomial FX)) := by
  simp [seedView, optionEquivLeft_symm_X]
private theorem seedView_coeff (f : Equation) (j : ℕ) (d : Fin 2 →₀ ℕ) :
    ((seedView f).coeff d).coeff j = (f.coeff j).coeff d := by
  change ((optionEquivRight FX (Fin 2) ((optionEquivLeft FX (Fin 2)).symm f)).coeff d).coeff j = _
  rw [optionEquivRight_coeff_coeff, ← optionEquivLeft_coeff_coeff]
  simp
private theorem seedView_degree_le (f : Equation) :
    (seedView f).totalDegree ≤ K1_14_2_2_4.seedDegree f := by
  rw [totalDegree, Finset.sup_le_iff]
  intro d hd
  obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hd)
  rw [Polynomial.mem_support_iff, seedView_coeff, ← MvPolynomial.mem_support_iff] at hj
  have hle := le_totalDegree hj
  exact hle.trans (Finset.le_sup (f := fun j => (f.coeff j).totalDegree)
    (Polynomial.mem_support_iff.mpr (fun hz => MvPolynomial.mem_support_iff.mp hj (by simp [hz]))))
private def ordinateSeed : (Polynomial FX) →+* Seeds :=
  Polynomial.eval₂RingHom C (MvPolynomial.X 0)
private theorem ordinateSeed_include : jetInclude.comp ordinateSeed = ordinateIncl := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [ordinateSeed, ordinateIncl, jetInclude]
  · simp [ordinateSeed, ordinateIncl, jetInclude]
private theorem specialize_ordinary {A : Type*} [CommRing A] (q : Seeds →+* A) (f : Equation) :
    specializeJets q (ordinaryIncl f) = map (q.comp ordinateSeed) (seedView f) := by
  have hs : (specializeJets q).comp (rootIncl.comp rootSeeds) =
      MvPolynomial.map (q.comp MvPolynomial.C) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [rootIncl, rootSeeds, specializeJets]
    · intro i
      simp only [RingHom.comp_apply, rootIncl, rootSeeds, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.rename_X, MvPolynomial.map_X]
      exact specialize_seed_var q i
  have ho : (specializeJets q).comp ordinaryIncl =
      (map (q.comp ordinateSeed)).comp seedView.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, ordinaryIncl_apply, toJet, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C]
      change specializeJets q (rootIncl (toRoot (Polynomial.C a))) =
        map (q.comp ordinateSeed) (seedView (Polynomial.C a))
      rw [seedView_C, map_map]
      have hc : (q.comp ordinateSeed).comp (Polynomial.C : FX →+* (Polynomial FX)) = q.comp C := by
        ext c
        simp [ordinateSeed]
      rw [hc]
      simpa only [RingHom.comp_apply, toRoot, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] using
        RingHom.congr_fun hs a
    · simp only [RingHom.comp_apply, ordinaryIncl_apply, toJet, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C]
      change specializeJets q (rootIncl (toRoot Polynomial.X)) =
        map (q.comp ordinateSeed) (seedView Polynomial.X)
      rw [seedView_X, map_C]
      simp only [toRoot, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, rootIncl,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
        RingHom.comp_apply, ordinateSeed]
      rw [show Fin.castLE (by decide : 3 ≤ 4) (2 : Fin 3) = Fin.natAdd 2 (0 : Fin 2) from rfl]
      exact specialize_jet_var q 0
  exact RingHom.congr_fun ho f
private theorem ordinate_injective (I : Ideal Ambient) (hI : Active I) :
    Function.Injective ((jetImageMap I).comp ordinateSeed) := by
  have : I.IsPrime := hI.prime
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  refine (IsFractionRing.injective (JetImageRing I) (JetImageField I)).comp ?_
  change Function.Injective ((Ideal.Quotient.mk (I.comap jetInclude)).comp ordinateSeed)
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hm : ordinateSeed f ∈ I.comap jetInclude := Ideal.Quotient.eq_zero_iff_mem.mp hf
  change jetInclude (ordinateSeed f) ∈ I at hm
  rw [← RingHom.comp_apply, ordinateSeed_include] at hm
  exact (injective_iff_map_eq_zero _).mp hI.ordinate_dominant f
    (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
theorem separant (I : Ideal Ambient) (hI : Active I) (f : Equation) (hf : f ≠ 0)
    (hdeg : K1_14_2_2_4.seedDegree f < p) (hcontract : I.comap ordinaryIncl = Ideal.span {f}) :
    ∃ i : Fin 2, pderiv i (imageFibreMap I (ordinaryIncl f)) ∉ I.map (imageFibreMap I) := by
  have : I.IsPrime := hI.prime
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  let F := imageFibreMap I
  let P := I.map F
  have hP : P.IsPrime := fibre_prime I
  let v := seedView f
  let e := (jetImageMap I).comp ordinateSeed
  have hv : v ≠ 0 := map_ne_zero_iff seedView seedView.injective |>.mpr hf
  have hfe (a : Equation) : F (ordinaryIncl a) = map e (seedView a) :=
    specialize_ordinary (jetImageMap I) a
  have hfI : ordinaryIncl f ∈ I := by
    change f ∈ I.comap ordinaryIncl
    rw [hcontract]
    exact Ideal.mem_span_singleton_self f
  have hvars : v.vars.Nonempty := by
    by_contra! h
    have hc := vars_eq_empty_iff_eq_C.mp h
    have hn : v.coeff 0 ≠ 0 := fun hz => hv (by rw [hc, hz, map_zero])
    have hu : IsUnit (F (ordinaryIncl f)) := by
      rw [hfe f, ← show v = seedView f from rfl, hc, map_C]
      exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e (ordinate_injective I hI)).mpr hn)).map C
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem F hfI) hu)
  obtain ⟨i, hi⟩ := hvars
  have hi' : 0 < v.degreeOf i := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)
  have hlt : v.degreeOf i < p :=
    ((degreeOf_le_totalDegree v i).trans (seedView_degree_le f)).trans_lt hdeg
  let : CharP FX p := charP_of_injective_ringHom seedEmbedding.injective p
  let : CharP (Polynomial FX) p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := FX)) p
  have hcast : (v.degreeOf i : (Polynomial FX)) ≠ 0 := by
    intro h
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hi' ((CharP.cast_eq_zero_iff _ _ _).mp h))
  have hn := pderiv_ne_zero_of_natCast_ne_zero i v hcast
  have hb := degreeOf_pderiv_le_sub_one i v
  let g := seedView.symm (pderiv i v)
  have hg : seedView g = pderiv i v := seedView.apply_symm_apply _
  refine ⟨i, ?_⟩
  intro hm
  change pderiv i (F (ordinaryIncl f)) ∈ P at hm
  rw [hfe, show seedView f = v from rfl, pderiv_map, ← hg, ← hfe] at hm
  change ordinaryIncl g ∈ P.comap F at hm
  rw [fibre_comap I] at hm
  change g ∈ I.comap ordinaryIncl at hm
  rw [hcontract, Ideal.mem_span_singleton] at hm
  obtain ⟨k, hk⟩ := hm
  have heq : pderiv i v = v * seedView k := by simpa only [hk, map_mul] using hg.symm
  have hkn : seedView k ≠ 0 := fun hz => hn (by rw [heq, hz, mul_zero])
  rw [heq, degreeOf_mul_eq hv hkn] at hb
  omega
end
end K1_14_2_2_4_3_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace K1_14_2_2_4_3_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 K1_14_2_2_4_3
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem proof : K1_14_2_2_4_3.c2 := by
  intro I hI f hd hf _ hdeg hcontract
  let : I.IsPrime := hI.prime
  let : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  dsimp only
  let a := parentLocalMap I
  letI : CommRing (JetQuotient I) := Ideal.Quotient.commRing ((jetImageIdeal I).map a)
  let q := jetQuotientMap I
  let φ := q.comp a
  let F := imageFibreMap I
  let P := I.map F
  have hF : F = (algebraMap (Reduction I) (GenericFibre I)).comp (reduceJets I) :=
    fibre_comp I
  have hfi : ordinaryIncl f ∈ I := by
    change f ∈ I.comap ordinaryIncl
    rw [hcontract]
    exact Ideal.mem_span_singleton_self f
  have hfe : F (ordinaryIncl f) ∈ P := Ideal.mem_map_of_mem F hfi
  obtain ⟨i, hi⟩ := separant I hI f hf.ne_zero hdeg hcontract
  have hnonzero : F (ordinaryIncl f) ≠ 0 := by
    intro hz
    apply hi
    rw [hz, map_zero]
    exact P.zero_mem
  have hP : P ≠ ⊥ := fun he => hnonzero (Ideal.mem_bot.mp (he ▸ hfe))
  obtain ⟨g, hg⟩ := fibre_principal I hI hd hP
  change P = Ideal.span {g} at hg
  obtain ⟨b, hb⟩ : g ∣ F (ordinaryIncl f) := Ideal.mem_span_singleton.mp (hg ▸ hfe)
  have hbP : b ∉ P := by
    intro h
    apply hi
    change MvPolynomial.pderiv i (F (ordinaryIncl f)) ∈ P
    rw [hb, MvPolynomial.pderiv_mul]
    have hgP : g ∈ P := hg.symm ▸ Ideal.mem_span_singleton_self g
    exact P.add_mem (P.mul_mem_left _ h) (P.mul_mem_right _ hgP)
  have : (jetImageIdeal I).IsPrime := by
    rw [← reduce_kernel]
    exact RingHom.ker_isPrime _
  have : ((jetImageIdeal I).map a).IsPrime :=
    Ideal.isPrime_map_of_isLocalizationAtPrime (S := ParentLocal I) I (image_le I)
  have : IsDomain (JetQuotient I) := Ideal.Quotient.isDomain _
  have hker : RingHom.ker φ = jetImageIdeal I := by
    change RingHom.ker ((Ideal.Quotient.mk ((jetImageIdeal I).map a)).comp a) = _
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact Ideal.under_map_of_isLocalizationAtPrime (S := ParentLocal I) I (image_le I)
  have hf' : φ (ordinaryIncl f) ≠ 0 := by
    intro hzero
    have hm := RingHom.mem_ker.mpr hzero
    rw [hker, ← reduce_kernel] at hm
    exact hnonzero (by rw [hF, RingHom.comp_apply, RingHom.mem_ker.mp hm, map_zero])
  change Function.Injective (fun x : JetQuotient I => φ (ordinaryIncl f) * x) ∧
    (I.map a).map q = Ideal.span {φ (ordinaryIncl f)}
  refine ⟨fun _ _ h => mul_left_cancel₀ hf' h, ?_⟩
  have hunit (x : Ambient) (hx : x ∉ I) : IsUnit (φ x) :=
    ((IsLocalization.AtPrime.isUnit_to_map_iff (ParentLocal I) I x).mpr hx).map q
  let φ₀ : Reduction I →+* JetQuotient I :=
    (reduceJets I).liftOfSurjective (reduce_surjective I) ⟨φ, by rw [hker, reduce_kernel]⟩
  have hφ₀ (x : Ambient) : φ₀ (reduceJets I x) = φ x :=
    RingHom.liftOfSurjective_comp_apply _ _ _ _
  have hu (s : fibreDenominators I) : IsUnit (φ₀ s) := by
    obtain ⟨d, hd, hds⟩ := s.property
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.comap jetInclude) d
    have hs : (s : Reduction I) = reduceJets I (jetInclude y) := by
      rw [← hds, reduceJets, specialize_jetInclude]
    rw [hs, hφ₀]
    exact hunit _ (fun hy => nonZeroDivisors.ne_zero hd (Ideal.Quotient.eq_zero_iff_mem.mpr hy))
  let l := IsLocalization.lift (S := GenericFibre I) (P := JetQuotient I) hu
  have hl (y : Ambient) : l (F y) = φ y := by
    rw [hF, RingHom.comp_apply]
    exact (IsLocalization.lift_eq (S := GenericFibre I) (P := JetQuotient I) hu _).trans (hφ₀ y)
  have hbunit : IsUnit (l b) := by
    obtain ⟨n, s, hs⟩ := IsLocalization.exists_mk'_eq (fibreDenominators I) b
    obtain ⟨x, rfl⟩ := reduce_surjective I n
    have hx : x ∉ I := by
      intro h
      apply hbP
      rw [← hs, IsLocalization.mk'_mem_iff]
      have hfx := Ideal.mem_map_of_mem F h
      change F x ∈ P at hfx
      rwa [hF, RingHom.comp_apply] at hfx
    have heq : l b * l (algebraMap (Reduction I) (GenericFibre I) s) = φ x := by
      rw [← map_mul, ← hs, IsLocalization.mk'_spec]
      exact (congrArg l (RingHom.congr_fun hF x).symm).trans (hl x)
    exact isUnit_of_mul_isUnit_left (heq.symm ▸ hunit x hx)
  have hφ : l.comp F = φ := RingHom.ext hl
  rw [Ideal.map_map, show q.comp a = l.comp F from hφ.symm, ← Ideal.map_map]
  change P.map l = _
  rw [hg, Ideal.map_span, Set.image_singleton, ← hl, hb, map_mul,
    Ideal.span_singleton_mul_right_unit hbunit]
end
end K1_14_2_2_4_3_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_4_5_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 K1_14_2_2_4_5
open scoped BigOperators
private theorem minimal_of_section {F : Type} [Field F] {φ : Ambient →+* Plane F}
    {k : Fin 4} (chart : SectionChart F φ k) {J I : Ideal Ambient}
    [Module.Finite F (PlaneSection φ J)] (hI : I.IsPrime) (hIJ : J ≤ I)
    (hsurv : I.map φ ≠ ⊤) : I ∈ J.minimalPrimes := by
  refine ⟨⟨hI, hIJ⟩, ?_⟩
  intro H hH hHI
  have hmap : H.map φ ≤ I.map φ := Ideal.map_mono hHI
  have hHsurv : H.map φ ≠ ⊤ := ne_top_of_le_ne_top hsurv hmap
  obtain ⟨hHprime, hHcomap⟩ := chart.prime_over H hH.1 hHsurv
  have hIcomap := (chart.prime_over I hI hsurv).2
  have hle : J.map φ ≤ H.map φ := Ideal.map_mono hH.2
  let : Module.Finite F (PlaneSection φ H) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ F hle).toLinearMap
      (Ideal.Quotient.factor_surjective hle)
  let : (H.map φ).IsPrime := hHprime
  let : IsArtinianRing (PlaneSection φ H) := IsArtinianRing.of_finite F _
  have hmax : (H.map φ).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  have heq : H.map φ = I.map φ := hmax.eq_of_le hsurv hmap
  exact ((hIcomap.symm.trans (congrArg (Ideal.comap φ) heq.symm)).trans hHcomap).le
theorem proof : K1_14_2_2_4_5.c1 := by
  classical
  intro F _ φ k chart P Q S d hfin hd hlocal
  let : Algebra Ambient (Plane F) := φ.toAlgebra
  let : Module.Flat Ambient (Plane F) := chart.flat
  let J := RowIdeal P Q
  let : Module.Finite F (PlaneSection φ J) := hfin
  let T := S.filter fun I => sectionDegree I k ≠ 0
  have active (I : T) : Active (I : Ideal Ambient) :=
    (hlocal I (Finset.mem_filter.mp I.property).1).choose
  let point : T ↪ PrimeSpectrum Ambient :=
    ⟨fun I => ⟨I, (active I).prime⟩, fun _ _ h => Subtype.ext (congrArg PrimeSpectrum.asIdeal h)⟩
  have rank_eq (I : T) : Module.finrank F (PlaneSection φ I) = sectionDegree I k :=
    (chart.finite_rank I (active I)).2
  have length_ge (I : T) : (d : ℕ∞) ≤ K1_14_3_4_4.localColength (point I) J := by
    exact (hlocal I (Finset.mem_filter.mp I.property).1).choose_spec
      (Finset.mem_filter.mp I.property).2
  have survives (I : T) : (I : Ideal Ambient).map φ ≠ ⊤ := by
    intro htop
    let : Subsingleton (PlaneSection φ I) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact (Finset.mem_filter.mp I.property).2
      ((rank_eq I).symm.trans (Module.finrank_eq_zero_of_subsingleton F _))
  have minimal (I : T) : (point I).asIdeal ∈ J.minimalPrimes := by
    have hle : J ≤ (point I).asIdeal := by
      by_contra hn
      have h := length_ge I
      rw [K1_14_3_4_4.localColength_eq_zero_of_not_le hn] at h
      exact hd.not_ge (ENat.natCast_le_natCast.mp (show (d : ℕ∞) ≤ (0 : ℕ) from h))
    exact minimal_of_section chart (active I).prime hle (survives I)
  let qs := T.attach.map point
  have hmin (q : PrimeSpectrum Ambient) (hq : q ∈ qs) : q.asIdeal ∈ J.minimalPrimes := by
    obtain ⟨I, _, rfl⟩ := Finset.mem_map.mp hq
    exact minimal I
  have hweighted := K1_14_3_4_4.weighted_lengths
    (S := Plane F) (k := F) J qs hmin J le_rfl
  change (∑ q ∈ qs, K1_14_3_4_4.localColength q J *
    Module.length F (PlaneSection φ q.asIdeal)) ≤ Module.length F (PlaneSection φ J)
    at hweighted
  rw [Module.length_eq_finrank F (PlaneSection φ J),
    show qs = T.attach.map point from rfl, Finset.sum_map] at hweighted
  have hsum : (∑ I ∈ T.attach, (d : ℕ∞) * (sectionDegree (I : Ideal Ambient) k : ℕ∞)) ≤
      (Module.finrank F (PlaneSection φ J) : ℕ∞) := by
    refine (Finset.sum_le_sum fun I _ => ?_).trans hweighted
    change _ ≤ K1_14_3_4_4.localColength (point I) J * Module.length F (PlaneSection φ I)
    let : Module.Finite F (PlaneSection φ I) := (chart.finite_rank I (active I)).1
    rw [Module.length_eq_finrank, rank_eq I]
    exact mul_le_mul_left (length_ge I) _
  rw [Finset.sum_attach T (fun I => (d : ℕ∞) * (sectionDegree I k : ℕ∞)),
    ← Finset.mul_sum] at hsum
  have hmass : (∑ I ∈ T, sectionDegree I k) = mass S k := Finset.sum_filter_ne_zero _
  rw [← Nat.cast_sum, hmass, ← Nat.cast_mul] at hsum
  exact ENat.natCast_le_natCast.mp hsum
end
end K1_14_2_2_4_5_1
end
end Merged_Fast074
end
end UnitLegacyPart154

section UnitLegacyPart155
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_PortHighBase
section Merged_PortHighBase
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
namespace P0_10_1
noncomputable section
open P0 (K p)
open K1_14 (L liftPoly)
open K1_14_1 Polynomial
open scoped Polynomial
open K1_14_1_1 (blockContribution)
set_option maxHeartbeats 800000 in
theorem crt_lift {h : ℕ} (D : PoleData h) : Nonempty (CRTLift D) := by
  choose d N hN using blockContribution D
  exact ⟨⟨d, N, fun i => (hN i).1, fun i => (hN i).2.1, fun i => (hN i).2.2.1,
    fun i => (hN i).2.2.2.1, fun i => (hN i).2.2.2.2⟩⟩
end
end P0_10_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace P0_10_1
noncomputable section
open K1 (I K node)
open K1_14 (L Shape Jet liftPoly jetAt shapeSum)
open K1_14_1 K1_14_1_5 Polynomial
open K1_14_1_2 (span_vanish composed composed_degree specialized_poles composed_contact)
open scoped Polynomial BigOperators
open K1_14_1_5 (finrank_ambient trueWidth trueWidth_eq_add)
private theorem zero_of_poles_and_hits {h A : ℕ} {D : PoleData h}
    (hnode : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    {s : Shape} {W : ℕ} {Q : (Polynomial L)}
    (hdeg : Q.natDegree ≤ W+(s.B+s.J)*(2*h))
    (hpole : poleProduct D ^ (s.B+s.J) ∣ Q)
    (hits : Finset I) (hcard : A ≤ hits.card)
    (hcontact : ∀ k ∈ hits, (Polynomial.X-C (nodeL k)) ^ s.m ∣ Q)
    (hW : W < s.m*A) : Q = 0 := by
  by_contra hne
  obtain ⟨T, hT⟩ := hpole
  have hTne : T ≠ 0 := by intro he; simp [hT, he] at hne
  have hmonic : (poleProduct D).Monic := (D.monic 0).mul (D.monic 1)
  have hDdeg : (poleProduct D).natDegree = 2*h := by
    rw [poleProduct, natDegree_mul (D.monic 0).ne_zero (D.monic 1).ne_zero, D.degree, D.degree]
    omega
  have hTdeg : T.natDegree ≤ W := by
    rw [hT, natDegree_mul (pow_ne_zero _ hmonic.ne_zero) hTne, natDegree_pow, hDdeg] at hdeg
    omega
  have hroot (k : I) : IsCoprime (Polynomial.X-C (nodeL k)) (poleProduct D) := by
    refine (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
    rw [dvd_iff_isRoot]
    simpa [IsRoot, poleProduct] using mul_ne_zero (hnode 0 k) (hnode 1 k)
  have hcontacts (k : I) (hk : k ∈ hits) : (Polynomial.X-C (nodeL k)) ^ s.m ∣ T :=
    ((hroot k).pow.dvd_of_dvd_mul_left (hT ▸ hcontact k hk))
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  have hh := K1_11.eq_zero_of_many_contacts hits nodeL hinj s.m T hcontacts
    (hTdeg.trans_lt (hW.trans_le (Nat.mul_le_mul_left _ hcard)))
  exact hTne hh
theorem contact_vanish {h A : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (hnode : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    (z : K) (S : (Polynomial K)) (hres : MarkResidues D z S)
    (hdeg : (liftPoly S).natDegree ≤ 131071+h)
    (hits : Finset I) (hcard : A ≤ hits.card)
    (hhits : ∀ k ∈ hits, (liftPoly S).eval (nodeL k) = word k)
    (s : Shape) (W : ℕ) (hW : W < s.m*A) (P : Jet)
    (hP : P ∈ evaluated Crt word s W) : jetAt P z S = 0 := by
  apply span_vanish z S _ hP
  intro Q hQ
  obtain ⟨⟨ha, hc⟩, hp⟩ := hQ
  exact zero_of_poles_and_hits hnode (composed_degree ha _ _ hdeg)
    (specialized_poles Crt hres hp) hits hcard
    (fun k hk => composed_contact hc _ _ k (hhits k hk)) hW
theorem ambient_bound {h : ℕ} (hhi : h ≤ 131071) (s : Shape) (W : ℕ)
    (hw : rawWidthCond h s W) :
    rawVolumeAt h s W + poleCredit h s ≤ Module.finrank L (ambient h s W) := by
  rw [finrank_ambient]
  have hsum : shapeSum s (trueWidth h s W) =
      shapeSum s (fun q j => W + 1 + j - q * (131071 - h)) +
        2 * h * shapeSum s (fun q _ => s.B + s.J - q) := by
    unfold shapeSum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro j hj
    exact trueWidth_eq_add hhi hw (by simpa using hq) (by simpa using hj)
  simp only [hsum, rawVolumeAt, poleCredit, Nat.mul_add, Nat.mul_assoc, Nat.le_refl]
end
end P0_10_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace P0_10_1
noncomputable section
open K1 (I)
open K1_14 (L Shape Jet)
open K1_14_1 Polynomial
open K1_14_1_4 (Bounded forward_apply rawBlock_degree quotient_positions rawOrdinate rawVelocity substitute_C substitute_X)
open scoped Polynomial BigOperators
open K1_14_1_4 (bounded_mono bounded_add bounded_sum bounded_mul bounded_jetConstant bounded_y bounded_v bounded_pow crt_degree ambient_degree)
open K1_14_1_4 (rawPosition specialized_center specialized_leading specialized doubleMap)
private theorem forward_bounded {h} (hpos : 0 < h) (hh : h ≤ 131070) {D : PoleData h} (Crt : CRTLift D)
    {s W P} (hp : P ∈ ambient h s W) :
    Bounded (131071-h) (131071-h-1) (W+(s.B+s.J)*(2*h)) (forward Crt P) := by
  let u := 131071-h
  let v := u-1
  have huv : v+1 = u := by dsimp [u, v]; omega
  have hd : 131071+h = 2*h+u := by dsimp [u]; omega
  have hy : Bounded u v (2*h+u) (rawOrdinate D Crt) :=
    bounded_add (bounded_mul (bounded_jetConstant (rawBlock_degree D).le) (bounded_y u v))
      (bounded_jetConstant ((crt_degree D Crt).trans (by omega)))
  have hv : Bounded u v (2*h+v) (rawVelocity D Crt) := by
    have hh' : (rawBlock D).derivative.natDegree ≤ 2*h-1 :=
      (natDegree_derivative_le _).trans (by rw [rawBlock_degree])
    refine bounded_add (bounded_add
      (bounded_mul (bounded_jetConstant (rawBlock_degree D).le) (bounded_v u v)) ?_) ?_
    · exact bounded_mono (bounded_mul (bounded_jetConstant hh') (bounded_y u v)) (by omega)
    · exact bounded_jetConstant (((natDegree_derivative_le _).trans
        (Nat.sub_le_sub_right (crt_degree D Crt) 1)).trans (by omega))
  change Bounded u v _ (forward Crt P)
  rw [forward_apply, P.as_sum_support_C_mul_X_pow, map_sum]
  apply bounded_sum
  intro j hj
  rw [map_mul, map_pow, (P.coeff j).as_sum_support_C_mul_X_pow]
  simp only [substitute_C, substitute_X]
  simp only [map_sum, map_mul, map_pow, Finset.sum_mul]
  simp only [coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.comp_apply]
  apply bounded_sum
  intro i hi
  have hdeg := ambient_degree hp (mem_support_iff.mp hi)
  have hw : ((P.coeff j).coeff i).natDegree + (2*h+u)*i + (2*h+v)*j ≤
      W+(s.B+s.J)*(2*h) := by
    have hjmul : j*(2*h+u) = (2*h+v)*j+j := by
      rw [show 2*h+u = (2*h+v)+1 by omega, Nat.mul_add, Nat.mul_one, Nat.mul_comm j (2*h+v)]
    rw [hd, Nat.add_mul, hjmul, Nat.mul_comm i (2*h+u)] at hdeg
    omega
  apply bounded_mono (bounded_mul (bounded_mul ?_ (bounded_pow hy i)) (bounded_pow hv j)) hw
  exact bounded_jetConstant natDegree_map_le
theorem rawPosition_zero {h} (hpos : 0 < h) (hh : h ≤ 131070) {D : PoleData h} (Crt : CRTLift D)
    (word : I → L) {s W P} (hP : P ∈ evaluated Crt word s W) (j i : ℕ)
    (hw : W < (131071-h)*i+(131071-h-1)*j) : rawPosition Crt j i P = 0 := by
  have hsub : evaluated Crt word s W ≤ LinearMap.ker (rawPosition Crt j i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A, hA, rfl⟩
    apply LinearMap.mem_ker.mpr
    rcases hA.2 with ⟨Q, hQ⟩
    have hz := quotient_positions s W (forward_bounded hpos hh Crt hA.1.1) hQ j i hw
    change ((specialized Crt (centerEval A)).coeff j).coeff i = 0
    rw [specialized_center, hQ]
    simp only [map_mul, doubleMap, coe_mapRingHom, Polynomial.map_C, jetConstant,
      RingHom.comp_apply, coeff_C_mul, coeff_map, hz, map_zero, mul_zero]
  exact LinearMap.mem_ker.mp (hsub hP)
theorem leading_bound {h : ℕ} (hl : 0 < h) (hh : h ≤ 131070)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (s : Shape) (W : ℕ)
    (P : Jet) (hP : P ∈ evaluated Crt word s W) (hn : P ≠ 0) :
    (P.leadingCoeff.natDegree + P.natDegree)*(131071-h) ≤ W+P.natDegree := by
  let j := P.natDegree
  let i := P.leadingCoeff.natDegree
  change (i+j)*(131071-h) ≤ W+j
  have huv : 131071-h = (131071-h-1)+1 := by omega
  have he : (i+j)*(131071-h) = (131071-h)*i+(131071-h-1)*j+j := by
    have hj : j*(131071-h) = (131071-h-1)*j+j := by
      calc
        j*(131071-h) = j*((131071-h-1)+1) := congrArg (j*·) huv
        _ = (131071-h-1)*j+j := by ring
    rw [Nat.add_mul, hj, Nat.mul_comm i]
    omega
  rw [he]
  by_contra! hw
  have hz := rawPosition_zero hl hh Crt word hP j i (by omega)
  obtain ⟨hj, hi, hn'⟩ := specialized_leading Crt hn
  change ((specialized Crt P).coeff j).coeff i = 0 at hz
  have hj' : (specialized Crt P).natDegree = j := hj
  have hi' : (specialized Crt P).leadingCoeff.natDegree = i := hi
  rw [← hj', coeff_natDegree, ← hi', coeff_natDegree] at hz
  exact (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn')) hz
end
end P0_10_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace P0_10_1
noncomputable section
open K1 (I)
open K1_14 (L FX Shape Jet shapeSum triangle seedHasse)
open K1_14_1 K1_14_1_3 Polynomial
open scoped Polynomial BigOperators
open K1_14_1_6 (Low localSpan generators nodeMap localSpan_finrank)
open K1_14_1_3 (evaluatedHasse evaluatedHasse_eq centerEval_clear)
theorem physical_bound (h : ℕ) (word : I → L) (s : Shape) (W : ℕ) :
    Module.finrank L (ambient h s W) ≤
      physicalDebit s + Module.finrank L (contacted h word s W) := by
  classical
  by_cases hzero : Module.finrank L (ambient h s W) = 0
  · simp [hzero]
  have : Module.Finite L (ambient h s W) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hzero)
  have : Module.Finite L (localSpan s) :=
    Module.Finite.span_of_finite L (Set.finite_range (generators s))
  let f : ambient h s W →ₗ[L] (I → localSpan s) :=
    LinearMap.pi (K1_14_1_6.nodeMap h word s W)
  let g : LinearMap.ker f →ₗ[L] contacted h word s W :=
    LinearMap.codRestrict (contacted h word s W)
      ((ambient h s W).subtype.comp (LinearMap.ker f).subtype) (by
        intro P
        refine ⟨P.val.property, ?_⟩
        intro i a b j e hab
        have hz := LinearMap.mem_ker.mp P.property
        exact congrArg (fun z : I → localSpan s => (z i).val (Low.mk j b a e hab)) hz)
  have hg : Function.Injective g := by
    intro P Q hPQ
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun R : contacted h word s W => R.val) hPQ
  have hle : contacted h word s W ≤ ambient h s W := inf_le_left
  have : Module.Finite L (contacted h word s W) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hker := LinearMap.finrank_le_finrank_of_injective hg
  have hnull := f.finrank_range_add_finrank_ker
  have htarget : Module.finrank L (I → localSpan s) ≤ physicalDebit s := by
    rw [Module.finrank_pi_fintype]
    calc
      (∑ _ : I, Module.finrank L (localSpan s)) ≤
          ∑ _ : I, (shapeSum s (fun q k => s.m + min q s.J - (q + 2*k))) * triangle s.U :=
        Finset.sum_le_sum (fun _ _ => localSpan_finrank s)
      _ = physicalDebit s := by
        rw [Finset.sum_const, Finset.card_univ, ProximityPrize.Benchmark.IRSProfile.card_index,
          smul_eq_mul, physicalDebit]
        ac_rfl
  have hrange := (LinearMap.range f).finrank_le.trans htarget
  omega
theorem evaluated_shift {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {s : Shape} {W : ℕ} {P : Jet} (hP : P ∈ evaluated Crt word s W) (i : Fin 2) (r : ℕ) :
    seedHasse i r P ∈ evaluated Crt word s (W+2*h*r) := by
  let target := evaluated Crt word s (W+2*h*r)
  have hsub : evaluated Crt word s W ≤ target.comap (evaluatedHasse i r) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨Q, hQ, rfl⟩
      change evaluatedHasse i r (centerEval Q) ∈ target
      have hmem : cleared D i r Q ∈ complete Crt word s (W+2*h*r) :=
        ⟨⟨ambient_cleared D hQ.1.1 i r, K1_14_1_3_1.proof h D word s Q hQ.1.2 i r⟩,
          K1_14_1_3_2.proof h D Crt s Q hQ.2 i r⟩
      have he : centerEval (cleared D i r Q) ∈ target :=
        Submodule.subset_span ⟨cleared D i r Q, hmem, rfl⟩
      rw [centerEval_clear] at he
      have hn : algebraMap (Polynomial L) FX (D.block i ^ (2*r)) ≠ 0 := by
        rw [← map_zero (algebraMap (Polynomial L) FX)]
        exact (IsFractionRing.injective (Polynomial L) FX).ne (pow_ne_zero (2*r) (D.monic i).ne_zero)
      exact (target.smul_mem_iff hn).mp he)
  rw [← evaluatedHasse_eq]
  exact hsub hP
end
end P0_10_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace P0_10_1_1
noncomputable section
open K1_14 K1_14_1 K1_14_1_7 K1_14_1_7_3 Polynomial
open scoped BigOperators Polynomial
open K1_14_1_7_3 (generic_den generic_centre)
theorem regular_deformation {h : ℕ} (hh : 0 < h) (hp : h < K1.p)
    (D : PoleData h) (Crt : CRTLift D) : Nonempty (RegularDeformation D Crt) := by
  let B : ∀ i, BlockLift D Crt i := blockLift hh D Crt
  let den := (B 0).den * (B 1).den
  let num := C (B 1).den * (B 0).num + C (B 0).den * (B 1).num
  have hden : specialSeed den ≠ 0 := by
    dsimp only [den]
    rw [map_mul]
    exact mul_ne_zero (B 0).specialDen (B 1).specialDen
  have hmonic : (movingProduct D).Monic :=
    (movingBlock_degree hh D 0).monic.mul (movingBlock_degree hh D 1).monic
  refine ⟨⟨movingProduct D, num, den, hmonic, ?_, hden, ?_, generic_den hden, ?_⟩⟩
  · rw [movingProduct, Polynomial.map_mul, movingBlock_spec, movingBlock_spec, poleProduct]
  · dsimp only [num, den]
    rw [liftAt_add _ _ _ _ _ (B 0).specialDen (B 1).specialDen,
      (B 0).specialLift, (B 1).specialLift, crtPolynomial, Fin.sum_univ_two]
  · apply simplePoles hh hp D _
    intro i α hr hb
    dsimp only [num, den]
    rw [liftAt_add _ _ _ _ _ (generic_den (B 0).specialDen) (generic_den (B 1).specialDen)]
    simpa only [Fin.sum_univ_two] using generic_centre B i α hr hb
end
end P0_10_1_1
end
section
namespace P0_10_5
open K1_14 (Shape slots triangle)
open Finset
open scoped BigOperators
structure Row where
  ok : Bool
  base : ℤ
  slope : ℤ
def Row.add (x y : Row) : Row := ⟨x.ok && y.ok, x.base + y.base, x.slope + y.slope⟩
def scan (f : ℕ → Row) (a : ℕ) : ℕ → Row
  | 0 => ⟨true, 0, 0⟩
  | n+1 => (scan f a n).add (f (a+n))
theorem scan_sum (f : ℕ → Row) (a n : ℕ) (slope : Bool) :
    (if slope then (scan f a n).slope else (scan f a n).base) =
      ∑ i ∈ range n, if slope then (f (a+i)).slope else (f (a+i)).base := by
  cases slope <;> induction n with
  | zero => simp [scan]
  | succ n ih => simp_all only [scan, Row.add, Bool.false_eq_true, ite_false, ite_true,
      sum_range_succ]
end P0_10_5
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 600000
namespace K1_14_2_2_2_5_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2_2_5
open K1_14_3_2 (ProperPair)
theorem properPair_height {P Q : Jet} (h : ProperPair P Q)
    (I : Ideal Jet) [I.IsPrime] (hP : P ∈ I) (hQ : Q ∈ I) : 2 ≤ I.height := by
  have hne : I ≠ ⊥ := fun e => h.left_ne (by simpa [e] using hP)
  obtain ⟨D, hD, hp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot ‹I.IsPrime› hne
  let J : Ideal Jet := Ideal.span {D}
  have : J.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hJ₀ : J ≠ ⊥ := fun e => hp.ne_zero (Ideal.span_singleton_eq_bot.mp e)
  have hJ₁ : 1 ≤ J.height :=
    Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hJ₀)
  have hJI : J < I := by
    refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem I).mpr hD) ?_
    intro e
    exact h.no_common D hp.irreducible
      (Ideal.mem_span_singleton.mp (e ▸ hP : P ∈ J))
      (Ideal.mem_span_singleton.mp (e ▸ hQ : Q ∈ J))
  calc
    2 = 1 + 1 := by decide
    _ ≤ J.height + 1 := add_le_add hJ₁ le_rfl
    _ ≤ I.height := Ideal.height_add_one_le_of_lt_of_isPrime hJI
end
end K1_14_2_2_2_5_1
end
end Merged_PortHighBase
end Merged_PortHighBase
end

section Merged_FrontBranch3
section Merged_PortLow4
set_option autoImplicit true
section
namespace P0_9_4
noncomputable section
open Polynomial K1 K1_13 FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators
set_option maxRecDepth 12000
def line (Q : Row 3) (T U : (Polynomial Geom)) : Polynomial (Polynomial Geom) :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (jet T i) + Polynomial.C (jet U i) * Polynomial.X) Q
theorem eval_line (Q : Row 3) (T U : (Polynomial Geom)) (c : Geom) :
    (line Q T U).eval (Polynomial.C c) = atJet Q (T + c • U) := by
  change (evalRingHom (Polynomial.C c))
    (MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (jet T i) + Polynomial.C (jet U i) * Polynomial.X) Q) = _
  rw [MvPolynomial.hom_eval₂]
  have hC : (evalRingHom (C c)).comp C = RingHom.id (Polynomial Geom) := RingHom.ext fun p => by simp
  rw [hC]
  change MvPolynomial.eval _ Q = MvPolynomial.eval (jet (T + c • U)) Q
  have heq : (fun i : Fin 3 => (evalRingHom (C c))
      (Polynomial.C (jet T i) + Polynomial.C (jet U i) * Polynomial.X)) =
      jet (T + c • U) := by
    funext i
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_X, jet, map_add]
    rw [(hasseDeriv i.val).map_smul, Algebra.smul_def, algebraMap_eq, mul_comm]
  rw [heq]
private theorem swapped_coeff (F : Polynomial (Polynomial Geom)) (i j : ℕ) :
    ((Bivariate.swap F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add P Q hp hq => simp [hp, hq]
  | monomial n P =>
    induction P using Polynomial.induction_on' with
    | add P Q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;> simp [Polynomial.coeff_monomial, hi, hj]
theorem coeff_contact (F : Polynomial (Polynomial Geom)) (x : Geom) (r : ℕ)
    (h : ∀ c : Geom, (Polynomial.X - C x) ^ r ∣ F.eval (C c)) (j : ℕ) :
    (Polynomial.X - C x) ^ r ∣ F.coeff j := by
  let f : (Polynomial Geom) →+* (Polynomial Geom) := (taylorAlgHom x).toRingHom
  let A := F.map f
  have heval (c : Geom) : A.eval (C c) = taylor x (F.eval (C c)) := by
    change (F.map f).eval (C c) = f (F.eval (C c))
    have hC : f (C c) = C c := taylor_C _ _
    rw [← hC, eval_map, eval₂_at_apply]
    rw [hC]
  have hzero (i : ℕ) (hi : i < r) : (Bivariate.swap A).coeff i = 0 := by
    apply eq_zero_of_infinite_isRoot
    have hz (c : Geom) : ((Bivariate.swap A).coeff i).eval c = 0 := by
      have hs : (Bivariate.swap A).map (evalRingHom c) = A.eval (C c) := by
        simpa [Polynomial.aeval_def] using (Bivariate.aveal_eq_map_swap c A).symm
      change evalRingHom c ((Bivariate.swap A).coeff i) = 0
      rw [← Polynomial.coeff_map, hs, heval]
      exact X_pow_dvd_iff.mp ((X_pow_dvd_taylor_iff_X_sub_C_pow_dvd _ _ _).mpr (h c)) i hi
    simpa [IsRoot, hz] using (Set.infinite_univ : (Set.univ : Set Geom).Infinite)
  apply (X_pow_dvd_taylor_iff_X_sub_C_pow_dvd _ _ _).mp
  apply X_pow_dvd_iff.mpr
  intro i hi
  change (f (F.coeff j)).coeff i = 0
  rw [← Polynomial.coeff_map, ← swapped_coeff, hzero i hi, Polynomial.coeff_zero]
private theorem exists_direction (L : (Polynomial Geom)) (x : Geom) (hx : L.eval x ≠ 0)
    (v : Fin 3 → Geom) :
    ∃ V : (Polynomial Geom), V.natDegree ≤ 2 ∧ ∀ i : Fin 3, (jet (L * V) i).eval x = v i := by
  classical
  let B := (Polynomial.X - C x) ^ 3
  have hB : B.Monic := (monic_X_sub_C x).pow _
  have hdeg : B.natDegree = 3 := by simp [B, natDegree_pow]
  have hcop : IsCoprime L B := by
    apply (irreducible_X_sub_C x).coprime_pow_of_not_dvd
    simpa [dvd_iff_isRoot, IsRoot] using hx
  obtain ⟨a, b, hab⟩ := hcop
  let F := taylor (-x) (ofFn 3 v)
  let V := (a * F) %ₘ B
  have hdiv : B ∣ L * V - F := by
    refine ⟨-(b * F + L * ((a * F) /ₘ B)), ?_⟩
    dsimp only [V]
    rw [modByMonic_eq_sub_mul_div]
    linear_combination F * hab
  have hjet := (X_sub_C_pow_dvd_iff_hasseDeriv_eval_eq_zero (L * V - F) x 3).mp hdiv
  refine ⟨V, ?_, fun i => ?_⟩
  · have hne : B ≠ 1 := by
      intro h
      rw [h, natDegree_one] at hdeg
      omega
    have hsmall := natDegree_modByMonic_lt (a * F) hB hne
    rw [hdeg] at hsmall
    exact Nat.le_of_lt_succ hsmall
  · have h := hjet i.val i.isLt
    rw [map_sub, eval_sub, sub_eq_zero] at h
    change (hasseDeriv i.val (L * V)).eval x = v i
    rw [h, ← taylor_coeff, show F = taylor (-x) (ofFn 3 v) from rfl, taylor_taylor,
      add_neg_cancel, taylor_zero, ofFn_coeff_eq_val_of_lt v i.isLt]
private theorem coeff_line_through_zero (P : MvPolynomial (Fin 3) Geom) (v : Fin 3 → Geom) (j : ℕ) :
    (MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X) P).coeff j =
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent j P) := by
  classical
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply]
  change _ = MvPolynomial.eval₂Hom (RingHom.id _) v _
  rw [map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval₂Hom_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow (Polynomial.C (R := Geom)),
    ← map_prod (Polynomial.C (R := Geom)), ← map_mul (Polynomial.C (R := Geom)), ← mul_assoc, Finset.prod_pow_eq_pow_sum,
    Polynomial.coeff_C_mul_X_pow, RingHom.id_apply, Finsupp.degree_apply]
  split_ifs <;> simp_all
private theorem line_at_abscissa (P : Row 3) (S U : (Polynomial Geom)) (x : Geom) :
    (line P S U).map (evalRingHom x) =
      MvPolynomial.eval₂ Polynomial.C (fun i : Fin 3 => Polynomial.C ((jet U i).eval x) *
        Polynomial.X) (MvPolynomial.map (evalRingHom x) (shiftJet P S)) := by
  let f := evalRingHom x
  let g (i : Fin 3) : (Polynomial Geom) := Polynomial.C (f (jet U i)) * Polynomial.X
  change (mapRingHom f) (MvPolynomial.eval₂ Polynomial.C
    (fun i : Fin 3 => Polynomial.C (jet S i) + Polynomial.C (jet U i) * Polynomial.X) P) =
    MvPolynomial.eval₂Hom Polynomial.C g
      (MvPolynomial.map f (MvPolynomial.eval₂ MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (jet S i)) P))
  rw [MvPolynomial.hom_eval₂, MvPolynomial.eval₂Hom_map_hom]
  change _ = MvPolynomial.eval₂Hom (Polynomial.C.comp f) g
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.X i + MvPolynomial.C (jet S i)) P)
  rw [MvPolynomial.map_eval₂Hom]
  have hl : (mapRingHom f).comp Polynomial.C = Polynomial.C.comp f := RingHom.ext fun p => by simp
  have hr : (MvPolynomial.eval₂Hom (Polynomial.C.comp f) g).comp MvPolynomial.C =
      Polynomial.C.comp f := RingHom.ext fun p => by simp
  rw [hl, hr]
  congr 1
  funext i
  simp [g, add_comm]
theorem order_of_locator_lines (P : Row 3) (S L : (Polynomial Geom)) (hL : L ≠ 0) (d : ℕ)
    (h : ∀ (V : (Polynomial Geom)), V.natDegree ≤ 2 → ∀ j < d, (line P S (L * V)).coeff j = 0) :
    OrderAt P S d := by
  intro m hm
  change d ≤ m.degree
  by_contra! hlt
  have hz (x : Geom) (hx : L.eval x ≠ 0) : ((shiftJet P S).coeff m).eval x = 0 := by
    let A := MvPolynomial.map (evalRingHom x) (shiftJet P S)
    let Q := MvPolynomial.homogeneousComponent m.degree A
    have hQ : Q = 0 := by
      apply (MvPolynomial.homogeneousComponent_isHomogeneous _ _).eq_zero_of_forall_eval_eq_zero
      intro v
      obtain ⟨V, hV, hv⟩ := exists_direction L x hx v
      have heval := congrArg (evalRingHom x) (h V hV m.degree hlt)
      rw [map_zero, ← Polynomial.coeff_map, line_at_abscissa] at heval
      let along (u : Fin 3 → Geom) :=
        (MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (u i) * Polynomial.X) A).coeff
          m.degree
      have hdir := congrArg along (funext hv)
      have hvanish : along v = 0 := hdir.symm.trans heval
      simpa only [along, coeff_line_through_zero] using hvanish
    have hcoeff := congrArg (fun F : MvPolynomial (Fin 3) Geom => F.coeff m) hQ
    simpa [Q, MvPolynomial.coeff_homogeneousComponent, A, MvPolynomial.coeff_map]
      using hcoeff
  have hzero : (shiftJet P S).coeff m = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (finite_setOfPred_isRoot hL).infinite_compl.mono ?_
    intro x hx
    exact hz x hx
  exact MvPolynomial.mem_support_iff.mp hm hzero
end
end P0_9_4
end
end Merged_PortLow4
end Merged_FrontBranch3
end UnitLegacyPart155

section UnitLegacyPart157
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_Fast073
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_3R_3_1_3_5
noncomputable section
open K1_13_6_3_5_3 (CurvePlace)
open K1_14_3R_3_1 (pencilAlgebra)
open K1_14_3R_3_1_3 (GaussAt PlaceResidue placeConstants pencilAlgebra_polynomial)
open Polynomial
open scoped Polynomial WithZero
variable {k F : Type} [Field k] [Field F] [Algebra k F]
private theorem normalize (w : Valuation F ℤᵐ⁰) (hw : w.IsNontrivial)
    (hk : w.IsTrivialOn k) :
    ∃ p : CurvePlace k F, p.value.IsEquiv w ∧ (Function.Surjective w → p.value = w) := by
  let : w.IsNontrivial := hw
  let : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' w
  let e := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt w
  let f := e.toMonoidWithZeroHom
  have hmono : StrictMono f :=
    Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_strictMono w
  let f' : _ →*₀o WithZero (Multiplicative ℤ) := ⟨f, hmono.monotone⟩
  let v := w.restrict.map f'
  have he : v.IsEquiv w :=
    (Valuation.isEquiv_map_self_of_strictMono f' hmono.injective).trans w.isEquiv_restrict.symm
  let p : CurvePlace k F :=
    { value := v
      normalized := e.surjective.comp (MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _)
      on_constants := (he.symm.isTrivialOn hk).eq_one }
  refine ⟨p, he, fun hs => Valuation.ext fun x => ?_⟩
  exact Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective hs x
section Extension
local instance : Algebra (RatFunc k) (RatFunc F) := pencilAlgebra k (F := F)
private theorem pencil_C (a : k) :
    algebraMap (RatFunc k) (RatFunc F) (RatFunc.C a) = RatFunc.C (algebraMap k F a) := by
  simpa only [Polynomial.map_C, RatFunc.algebraMap_C] using
    (pencilAlgebra_polynomial (F := F) (Polynomial.C a))
private theorem pencil_X :
    algebraMap (RatFunc k) (RatFunc F) RatFunc.X = RatFunc.X := by
  simpa only [Polynomial.map_X, RatFunc.algebraMap_X] using
    (pencilAlgebra_polynomial (F := F) (Polynomial.X : (Polynomial k)))
private theorem residue_zero_iff {L : Type} [Field L] (w : Valuation L ℤᵐ⁰)
    (z : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring z = 0 ↔ w (z : L) < 1 :=
  (IsLocalRing.residue_eq_zero_iff z).trans w.mem_maximalIdeal_iff
private theorem gauss_restriction (p : CurvePlace k F)
    (q : CurvePlace (RatFunc k) (RatFunc F))
    (he : p.value.IsEquiv (q.value.comap RatFunc.C))
    [FiniteDimensional k (PlaceResidue p)] (P : (Polynomial F)) :
    q.value (algebraMap (Polynomial F) (RatFunc F) P) =
      P.support.sup (fun i => q.value (RatFunc.C (P.coeff i))) := by
  classical
  let A := p.value.valuationSubring
  let B := q.value.valuationSubring
  let ι : A →+* B := (RatFunc.C.comp A.subtype).codRestrict B.toSubring
    (fun z => he.le_one_iff_le_one.mp z.2)
  let : IsLocalHom ι := ⟨fun z hz => by
    apply ((Valuation.valuationSubring.integers p.value).isUnit_iff_valuation_eq_one).mpr
    exact he.eq_one_iff_eq_one.mpr
      (((Valuation.valuationSubring.integers q.value).isUnit_iff_valuation_eq_one).mp hz)⟩
  let e : PlaceResidue p →+* PlaceResidue q := IsLocalRing.ResidueField.map ι
  let : Algebra (PlaceResidue p) (PlaceResidue q) := e.toAlgebra
  let : Algebra k (PlaceResidue q) := (e.comp (algebraMap k (PlaceResidue p))).toAlgebra
  let : IsScalarTower k (PlaceResidue p) (PlaceResidue q) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let r : RatFunc k →+* PlaceResidue q := (IsLocalRing.residue B).comp (placeConstants q)
  have hr : (algebraMap k (PlaceResidue q)).comp (RingHom.id k) =
      r.comp (algebraMap k (RatFunc k)) := by
    ext a
    change e (IsLocalRing.residue A (placeConstants p a)) =
      IsLocalRing.residue B (placeConstants q (algebraMap k (RatFunc k) a))
    dsimp only [e]
    rw [IsLocalRing.ResidueField.map_residue]
    apply congrArg (IsLocalRing.residue B)
    apply Subtype.ext
    change RatFunc.C (algebraMap k F a) =
      algebraMap (RatFunc k) (RatFunc F) (algebraMap k (RatFunc k) a)
    rw [RatFunc.algebraMap_eq_C, pencil_C]
  let x : B := placeConstants q (RatFunc.X : RatFunc k)
  have hx : (x : RatFunc F) = RatFunc.X := pencil_X
  have ht : Transcendental k (IsLocalRing.residue B x) :=
    RatFunc.transcendental_X.ringHom_of_comp_eq (f := RingHom.id k) (g := r)
      (fun a => ⟨a, rfl⟩) r.injective hr
  let : Algebra.IsAlgebraic k (PlaceResidue p) := Algebra.IsAlgebraic.of_finite _ _
  have ht' : Transcendental (PlaceResidue p) (IsLocalRing.residue B x) :=
    (Algebra.IsAlgebraic.transcendental_iff k (PlaceResidue p)).mp ht
  obtain rfl | hP := eq_or_ne P 0
  · simp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.mpr hP) (fun i => q.value (RatFunc.C (P.coeff i)))
  let b := P.coeff m
  have hb : b ≠ 0 := mem_support_iff.mp hm
  have hvb : 0 < q.value (RatFunc.C b) := q.value.pos_iff.mpr ((_root_.map_ne_zero RatFunc.C).2 hb)
  have hd (i : ℕ) : p.value (P.coeff i / b) ≤ 1 := by
    apply he.le_one_iff_le_one.mpr
    change q.value (RatFunc.C (P.coeff i / b)) ≤ 1
    rw [map_div₀, q.value.map_div, div_le_one₀ hvb]
    by_cases hi : i ∈ P.support
    · exact (Finset.le_sup (f := fun j => q.value (RatFunc.C (P.coeff j))) hi).trans_eq hmax
    · simp [notMem_support_iff.mp hi]
  let d (i : ℕ) : A := ⟨P.coeff i / b, hd i⟩
  let S : (Polynomial A) := ∑ i ∈ P.support, monomial i (d i)
  have hcoeff : S.coeff m = d m := by
    simp [S, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, hm]
  have hdm : d m = 1 := Subtype.ext (div_self hb)
  let T := S.map (IsLocalRing.residue A)
  have hT : T ≠ 0 := by
    intro h
    have hh : T.coeff m = 1 := by simp [T, hcoeff, hdm]
    simp [h] at hh
  let z : B := S.eval₂ ι x
  have hz : IsLocalRing.residue B z = aeval (IsLocalRing.residue B x) T := by
    dsimp only [z, T]
    rw [Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
  have hzval : q.value (z : RatFunc F) = 1 := by
    refine le_antisymm z.2 (le_of_not_gt fun hlt => hT ?_)
    have hzero := (residue_zero_iff q.value z).mpr hlt
    rw [hz] at hzero
    exact (transcendental_iff_injective.mp ht') (by simpa using hzero)
  have hscale : algebraMap (Polynomial F) (RatFunc F) P = RatFunc.C b * (z : RatFunc F) := by
    have hpoly : algebraMap (Polynomial F) (RatFunc F) P = P.eval₂ RatFunc.C RatFunc.X := by
      rw [← RatFunc.aeval_X_left_eq_algebraMap, Polynomial.aeval_def, RatFunc.algebraMap_eq_C]
    rw [hpoly, eval₂_eq_sum, sum_def]
    change _ = RatFunc.C b * B.subtype (S.eval₂ ι x)
    rw [Polynomial.hom_eval₂]
    change _ = RatFunc.C b * S.eval₂ (RatFunc.C.comp A.subtype) (x : RatFunc F)
    rw [hx]
    simp only [S, eval₂_finsetSum, eval₂_monomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = RatFunc.C b * (RatFunc.C (P.coeff i / b) * RatFunc.X ^ i)
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hb]
  rw [hscale, map_mul, hzval, mul_one]
  exact hmax.symm
private theorem restriction_surjective (q : CurvePlace (RatFunc k) (RatFunc F))
    (h : ∀ P : (Polynomial F), q.value (algebraMap (Polynomial F) (RatFunc F) P) =
      P.support.sup (fun i => q.value (RatFunc.C (P.coeff i)))) :
    Function.Surjective (q.value.comap RatFunc.C) := by
  classical
  have hpoly (P : (Polynomial F)) :
      ∃ a : F, q.value (RatFunc.C a) = q.value (algebraMap (Polynomial F) (RatFunc F) P) := by
    obtain rfl | hp := eq_or_ne P 0
    · exact ⟨0, by simp⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup P.support
      (Polynomial.support_nonempty.mpr hp) (fun i => q.value (RatFunc.C (P.coeff i)))
    exact ⟨P.coeff i, hi.symm.trans (h P).symm⟩
  intro γ
  obtain ⟨y, rfl⟩ := q.normalized γ
  induction y using RatFunc.induction_on with
  | _ P Q _ =>
    obtain ⟨a, ha⟩ := hpoly P
    obtain ⟨b, hb⟩ := hpoly Q
    refine ⟨a / b, ?_⟩
    change q.value (RatFunc.C (a / b)) = _
    rw [map_div₀, q.value.map_div, q.value.map_div, ha, hb]
end Extension
theorem proof : K1_14_3R_3_1_3.c5 := by
  intro k F _ _ _ hres q
  let : Algebra (RatFunc k) (RatFunc F) := pencilAlgebra k (F := F)
  by_cases h : ∀ x : F, q.value (RatFunc.C x) ≤ 1
  · exact Or.inl h
  right
  obtain ⟨x, hx⟩ := not_forall.mp h
  have hx' := lt_of_not_ge hx
  let w := q.value.comap RatFunc.C
  have hw : w.IsNontrivial := ⟨⟨x, (zero_lt_one.trans hx').ne', hx'.ne'⟩⟩
  have hk : w.IsTrivialOn k := ⟨fun a ha => by
    change q.value (RatFunc.C (algebraMap k F a)) = 1
    rw [← pencil_C]
    exact q.on_constants _ ((_root_.map_ne_zero RatFunc.C).2 ha)⟩
  obtain ⟨p, he, hp⟩ := normalize w hw hk
  let : FiniteDimensional k (PlaceResidue p) := hres p
  have hG := gauss_restriction p q he
  have hw' := hp (restriction_surjective q hG)
  have hcoeff (a : F) : p.value a = q.value (RatFunc.C a) :=
    DFunLike.congr_fun hw' a
  refine ⟨p, fun P => ?_⟩
  simpa only [hcoeff] using hG P
end
end K1_14_3R_3_1_3_5
end
section
namespace K1_14_3_6_2
noncomputable section
open K1 K1_13_5 K1_13_5_3 K1_14_3_6 Polynomial PolynomialDifferential
open K1_13 (Geom Row atJet embed extend jet)
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem eval_at_center (S : (Polynomial Geom)) : (S.map constants).eval center = toCenter S := by
  rw [Polynomial.eval_map]
  change eval₂RingHom constants center S = toCenter S
  congr 1
  apply Polynomial.ringHom_ext
  · intro a
    simp [constants]
  · simp [center]
theorem specialization_flatten (f : Row 2) (S : (Polynomial Geom)) :
    differentialSpecialization (flatten f) S = atJet f S := by
  let x : Option (Fin 2) → (Polynomial Geom) := fun
    | none => Polynomial.X
    | some i => jet S i
  have h := MvPolynomial.aeval_optionEquivRight_symm (R := Geom) x f
  have hx : x none = Polynomial.X := rfl
  have hj : (fun i => x (some i)) = jet S := rfl
  rw [hx, hj, Polynomial.aeval_X_left] at h
  rw [show (AlgHom.id Geom (Polynomial Geom)).toRingHom = RingHom.id ((Polynomial Geom)) from rfl,
    MvPolynomial.map_id, MvPolynomial.aeval_eq_eval] at h
  unfold flatten at *
  unfold atJet differentialSpecialization
  refine (AlgHom.congr_fun ?_ _).trans h
  apply MvPolynomial.algHom_ext
  intro v
  rw [differentialSpecializationHom, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  cases v <;> rfl
end
end K1_14_3_6_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_3R_3_1_3_3
noncomputable section
open K1_14_3R_3_1 (SeparatingParameter pencilAlgebra)
open K1_14_3R_3_1_3 (pencilAlgebra_polynomial)
open scoped Polynomial nonZeroDivisors RatFunc
variable {k F : Type} [Field k] [Field F] [Algebra k F]
attribute [local instance] Polynomial.algebra
private theorem transcendental_C {t : F} (ht : Transcendental k t) :
    let := pencilAlgebra k (F := F)
    Transcendental (RatFunc k) (RatFunc.C t) := by
  let := pencilAlgebra k (F := F)
  let j := algebraMap (Polynomial (Polynomial k)) (Polynomial (RatFunc k))
  let f := (Polynomial.aeval (R := RatFunc k) (RatFunc.C t)).toRingHom
  let g := (algebraMap (Polynomial F) (RatFunc F)).comp
    ((Polynomial.mapRingHom (Polynomial.aeval (R := k) t).toRingHom).comp
      (Polynomial.Bivariate.swap (R := k)).toRingHom)
  have hfg : f.comp j = g := by
    apply Polynomial.ringHom_ext
    · intro q
      simp only [RingHom.comp_apply, f, g, j, Polynomial.algebraMap_def,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      change Polynomial.aeval (R := RatFunc k) (RatFunc.C t)
        (Polynomial.C (algebraMap (Polynomial k) (RatFunc k) q)) =
        algebraMap (Polynomial F) (RatFunc F)
          ((Polynomial.Bivariate.swap (Polynomial.C q)).map
            (Polynomial.aeval (R := k) t).toRingHom)
      rw [Polynomial.aeval_C, pencilAlgebra_polynomial, Polynomial.Bivariate.swap_C,
        Polynomial.map_map]
      have hmap : (Polynomial.aeval (R := k) t).toRingHom.comp Polynomial.C =
          algebraMap k F := by
        apply RingHom.ext
        intro a
        exact Polynomial.aeval_C t a
      rw [hmap]
    · simp only [RingHom.comp_apply, f, g, j, Polynomial.algebraMap_def,
        Polynomial.coe_mapRingHom, Polynomial.map_X]
      change Polynomial.aeval (R := RatFunc k) (RatFunc.C t) Polynomial.X =
        algebraMap (Polynomial F) (RatFunc F)
          ((Polynomial.Bivariate.swap (Polynomial.X : (Polynomial (Polynomial k)))).map
            (Polynomial.aeval (R := k) t).toRingHom)
      rw [Polynomial.Bivariate.swap_Y, Polynomial.map_C]
      simp
  have hg : Function.Injective g :=
    (RatFunc.algebraMap_injective F).comp
      ((Polynomial.map_injective _ (transcendental_iff_injective.mp ht)).comp
        (Polynomial.Bivariate.swap (R := k)).injective)
  let M := ((Polynomial k)⁰).map (Polynomial.C : (Polynomial k) →+* (Polynomial (Polynomial k))).toMonoidHom
  let : IsLocalization M (Polynomial (RatFunc k)) := Polynomial.isLocalization _ _
  apply transcendental_iff.mpr
  intro p hp
  obtain ⟨⟨q, d⟩, hd⟩ := IsLocalization.surj M p
  change p * j (d : (Polynomial (Polynomial k))) = j q at hd
  have hz : g q = 0 := by
    rw [← hfg]
    change f (j q) = 0
    change f p = 0 at hp
    rw [← hd, map_mul, hp, zero_mul]
  have hq : q = 0 := hg (hz.trans (map_zero g).symm)
  rw [hq, map_zero] at hd
  exact (mul_eq_zero.mp hd).resolve_right (IsLocalization.map_units (Polynomial (RatFunc k)) d).ne_zero
private def constantsComap {L : Type} [Field L] [Algebra L F]
    (S : Subfield (RatFunc F)) (h : ∀ a : L, RatFunc.C (algebraMap L F a) ∈ S) :
    IntermediateField L F :=
  (S.comap (RatFunc.C : F →+* RatFunc F)).toIntermediateField
    (fun a => Subfield.mem_comap.mpr (h a))
private theorem ratFunc_mem (S : Subfield (RatFunc F))
    (hC : ∀ a : F, RatFunc.C a ∈ S) (hX : RatFunc.X ∈ S) (z : RatFunc F) :
    z ∈ S := by
  have hpoly (p : (Polynomial F)) : algebraMap (Polynomial F) (RatFunc F) p ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact map_add (algebraMap (Polynomial F) (RatFunc F)) p q ▸ S.add_mem hp hq
    | monomial n a =>
      rw [RatFunc.algebraMap_monomial]
      exact S.mul_mem (hC a) (S.pow_mem hX _)
  induction z using RatFunc.induction_on with
  | f p q _ => exact S.div_mem (hpoly p) (hpoly q)
theorem proof : K1_14_3R_3_1_3.c3 := by
  intro k F _ _ _ t ht
  let := pencilAlgebra k (F := F)
  let E := IntermediateField.adjoin k ({t} : Set F)
  let D := IntermediateField.adjoin (RatFunc k) ({RatFunc.C t} : Set (RatFunc F))
  let : FiniteDimensional E F := ht.2.1
  let : Algebra.IsSeparable E F := ht.2.2
  have hconst (a : k) : RatFunc.C (algebraMap k F a) ∈ D := by
    have h := D.algebraMap_mem (RatFunc.C a)
    rw [← RatFunc.algebraMap_C, pencilAlgebra_polynomial, Polynomial.map_C,
      RatFunc.algebraMap_C] at h
    exact h
  have hX : RatFunc.X ∈ D := by
    have h := D.algebraMap_mem (RatFunc.X : RatFunc k)
    rw [← RatFunc.algebraMap_X, pencilAlgebra_polynomial, Polynomial.map_X,
      RatFunc.algebraMap_X] at h
    exact h
  have hE (a : E) : RatFunc.C (a : F) ∈ D := by
    let S := constantsComap D.toSubfield hconst
    have hle : E ≤ S := IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
    exact hle a.property
  let i : E →+* D := (RatFunc.C.comp (algebraMap E F)).codRestrict D.toSubring hE
  obtain ⟨a, ha⟩ := Field.exists_primitive_element E F
  let B := IntermediateField.adjoin D ({RatFunc.C a} : Set (RatFunc F))
  have hgen : B = ⊤ := by
    apply top_unique
    intro z _
    have hB (b : E) : RatFunc.C (algebraMap E F b) ∈ B :=
      B.algebraMap_mem (⟨_, hE b⟩ : D)
    let S := constantsComap B.toSubfield hB
    have hle : IntermediateField.adjoin E ({a} : Set F) ≤ S :=
      IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
    have hC (b : F) : RatFunc.C b ∈ B := by
      apply hle
      rw [ha]
      exact IntermediateField.mem_top
    exact ratFunc_mem B.toSubfield hC (B.algebraMap_mem (⟨_, hX⟩ : D)) z
  have hsep : IsSeparable D (RatFunc.C a) := by
    have ha_sep : (minpoly E a).Separable := Algebra.IsSeparable.isSeparable E a
    refine ha_sep.map.of_dvd (minpoly.dvd D (RatFunc.C a) (p := (minpoly E a).map i) ?_)
    have hmap : (algebraMap D (RatFunc F)).comp i = RatFunc.C.comp (algebraMap E F) := rfl
    have heval := Polynomial.map_aeval_eq_aeval_map hmap (minpoly E a) a
    rw [minpoly.aeval, map_zero] at heval
    exact heval.symm
  let equiv : B ≃ₐ[D] RatFunc F :=
    (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  refine ⟨transcendental_C ht.1, ?_, ?_⟩
  · let : FiniteDimensional D B := IntermediateField.adjoin.finiteDimensional hsep.isIntegral
    exact equiv.toLinearEquiv.finiteDimensional
  · let : Algebra.IsSeparable D B := by
      apply (IntermediateField.isSeparable_adjoin_iff_isSeparable D (RatFunc F)).mpr
      simpa using hsep
    exact AlgEquiv.Algebra.isSeparable equiv
end
end K1_14_3R_3_1_3_3
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1
noncomputable section
open MvPolynomial
def previous (i : Fin 5) : Form →+* Form :=
  eval₂Hom C (fun j => MvPolynomial.X j + C (if j = i then -1 else 0))
def backwardDiff (i : Fin 5) : Form →+ Form :=
  AddMonoidHom.id Form - (previous i).toAddMonoidHom
theorem backwardDiff_apply (i : Fin 5) (p : Form) :
    backwardDiff i p = p - previous i p := rfl
theorem previous_eval (i : Fin 5) (p : Form) (t : Grade) :
    eval (fun j => ((t + unitGrade i) j : ℚ)) (previous i p) =
      eval (fun j => (t j : ℚ)) p := by
  let R := eval (fun j => (t j : ℚ))
  let L := (eval (fun j => ((t + unitGrade i) j : ℚ))).comp (previous i)
  have h : L = R := by
    ext j
    · simp [L, R, previous]
    · by_cases hij : i = j
      · subst j
        simp [L, R, previous, unitGrade]
      · simp [L, R, previous, unitGrade, Finsupp.single_apply, hij, Ne.symm hij]
  exact DFunLike.congr_fun h p
theorem eq_sub_previous (i : Fin 5) {f g h : Grade → ℕ} {p q r : Form}
    (hp : Represents p (fun t => f t)) (hq : Represents q (fun t => g t))
    (hr : Represents r (fun t => h t))
    (hex : ∀ t, f (t + unitGrade i) + h t = g (t + unitGrade i)) :
    p = q - previous i r := by
  obtain ⟨N, hN⟩ := hp
  obtain ⟨M, hM⟩ := hq
  obtain ⟨L, hL⟩ := hr
  refine eq_of_grid (N := max (max N M) L + 1) fun u hu => ?_
  have he (j : Fin 5) : unitGrade i j ≤ 1 := by
    simp only [unitGrade, Finsupp.single_apply]
    split <;> omega
  let t : Grade := Finsupp.equivFunOnFinite.symm fun j => u j - unitGrade i j
  have hut : t + unitGrade i = u := by
    ext j
    have h := hu j
    have h' := he j
    change u j - unitGrade i j + unitGrade i j = u j
    omega
  have hprev : eval (fun j => (u j : ℚ)) (previous i r) = eval (fun j => (t j : ℚ)) r := by
    rw [← hut, previous_eval]
  have hNu : ∀ j, N ≤ u j := fun j => by have := hu j; omega
  have hMu : ∀ j, M ≤ u j := fun j => by have := hu j; omega
  have hLt (j : Fin 5) : L ≤ t j := by
    have h := hu j
    have h' := he j
    change L ≤ u j - unitGrade i j
    omega
  rw [map_sub, hprev, hN _ hNu, hM _ hMu, hL _ hLt, eq_sub_iff_add_eq]
  change (f u : ℚ) + (h t : ℚ) = (g u : ℚ)
  exact_mod_cast (hut ▸ hex t)
private theorem previous_erase (i : Fin 5) (a : Grade) (r : ℚ) :
    previous i (monomial (a.erase i) r) = monomial (a.erase i) r := by
  rw [previous, eval₂Hom_monomial, monomial_eq]
  congr 1
  apply Finsupp.prod_congr
  intro j hj
  have hij : j ≠ i := fun h => (Finsupp.mem_support_iff.mp hj) (by simp [h])
  simp [hij]
private theorem shiftedPower (i : Fin 5) (a : Grade) (r : ℚ) :
    previous i (monomial a r) =
      ∑ k ∈ Finset.range (a i + 1),
        monomial (a.erase i + Finsupp.single i k)
          (r * ((-1 : ℚ) ^ (a i - k) * ((a i).choose k : ℚ))) := by
  have hm : monomial a r = MvPolynomial.X i ^ a i * monomial (a.erase i) r := by
    conv_lhs => rw [← Finsupp.erase_add_single i a, add_comm]
    exact monomial_single_add
  rw [hm, map_mul, map_pow, previous_erase]
  have hx : previous i (MvPolynomial.X i) = MvPolynomial.X i + C (-1) := by simp [previous]
  rw [hx, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow, ← map_natCast (MvPolynomial.C : ℚ →+* Form) ((a i).choose k)]
  calc
    _ = (C ((-1 : ℚ) ^ (a i - k)) * C ((a i).choose k : ℚ)) *
        (MvPolynomial.X i ^ k * monomial (a.erase i) r) := by ring
    _ = _ := by
      rw [← map_mul, ← monomial_single_add, C_mul_monomial,
        add_comm (Finsupp.single i k) (a.erase i), mul_comm _ r]
private theorem backward_monomial (i : Fin 5) (a : Grade) (r : ℚ) :
    backwardDiff i (monomial a r) =
      ∑ k ∈ Finset.range (a i),
        monomial (a.erase i + Finsupp.single i k)
          (-(r * ((-1 : ℚ) ^ (a i - k) * ((a i).choose k : ℚ)))) := by
  rw [backwardDiff_apply, shiftedPower, Finset.sum_range_succ]
  simp [Finsupp.erase_add_single, ← Finset.sum_neg_distrib]
private theorem erase_degree (i : Fin 5) (a : Grade) :
    (a.erase i).degree + a i = a.degree := by
  simpa using congrArg Finsupp.degree (Finsupp.erase_add_single i a)
theorem backwardDiff_coeff_eq_zero (i : Fin 5) {p : Form} (a : Grade)
    (h : p.totalDegree ≤ a.degree) : (backwardDiff i p).coeff a = 0 := by
  classical
  rw [← p.support_sum_monomial_coeff, map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hb' : b.degree ≤ a.degree := (le_totalDegree hb).trans h
  rw [backward_monomial, coeff_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  apply coeff_eq_zero_of_totalDegree_lt
  have hd := erase_degree i b
  have hk' := Finset.mem_range.mp hk
  have hb'' : (b.erase i + Finsupp.single i k).degree < a.degree := by
    rw [map_add, Finsupp.degree_single]
    omega
  exact (totalDegree_monomial_le _ _).trans_lt hb''
theorem backwardDiff_degree_le (i : Fin 5) {p : Form} {d : ℕ}
    (h : p.totalDegree ≤ d + 1) : (backwardDiff i p).totalDegree ≤ d := by
  refine Finset.sup_le fun a ha => ?_
  by_contra! hda
  exact (mem_support_iff.mp ha) (backwardDiff_coeff_eq_zero i a (h.trans hda))
theorem previous_coeff (i : Fin 5) {p : Form} (a : Grade)
    (h : p.totalDegree ≤ a.degree) : (previous i p).coeff a = p.coeff a := by
  have hz := backwardDiff_coeff_eq_zero i a h
  rw [backwardDiff_apply, coeff_sub] at hz
  exact (sub_eq_zero.mp hz).symm
theorem previous_degree_le (i : Fin 5) {p : Form} {d : ℕ}
    (h : p.totalDegree ≤ d) : (previous i p).totalDegree ≤ d := by
  refine Finset.sup_le fun a ha => ?_
  by_contra! hda
  have h' := h.trans hda.le
  exact (mem_support_iff.mp ha)
    ((previous_coeff i a h').trans (coeff_eq_zero_of_totalDegree_lt (h.trans_lt hda)))
private theorem backward_monomial_coeff (i : Fin 5) {a b : Grade}
    (ha : a i = 0) (hb : b.degree ≤ a.degree + 1) (r : ℚ) :
    (backwardDiff i (monomial b r)).coeff a = (monomial b r).coeff (a + unitGrade i) := by
  classical
  rw [backward_monomial, coeff_sum]
  by_cases he : b = a + unitGrade i
  · subst b
    have hv : (a + unitGrade i) i = 1 := by simp [unitGrade, ha]
    have herr : (a + unitGrade i).erase i + Finsupp.single i 0 = a := by
      ext j
      by_cases hj : j = i <;> simp [unitGrade, hj, ha]
    rw [hv, Finset.sum_range_one, herr]
    norm_num
  · rw [coeff_monomial, ite_eq_right he]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [coeff_monomial, ite_eq_right]
    intro heq
    have hk0 : k = 0 := by
      have hp := congrArg (fun t : Grade => t i) heq
      simpa [ha] using hp
    subst k
    have heq' : a = b.erase i := by simpa using heq.symm
    have hd := erase_degree i b
    have hk' := Finset.mem_range.mp hk
    rw [← heq'] at hd
    have hb' : b i = 1 := by omega
    exact he (by rw [heq', unitGrade, ← hb', Finsupp.erase_add_single])
theorem backwardDiff_coeff_squarefree (i : Fin 5) {I : Finset (Fin 5)} (hi : i ∉ I)
    {p : Form} (h : p.totalDegree ≤ I.card + 1) :
    (backwardDiff i p).coeff (squarefree I) = p.coeff (squarefree (insert i I)) := by
  have ha : squarefree I i = 0 := by simp [squarefree_apply, hi]
  rw [squarefree_insert hi, ← p.support_sum_monomial_coeff, map_sum, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  exact backward_monomial_coeff i ha
    (by rw [squarefree_degree]; exact (le_totalDegree hb).trans h) (p.coeff b)
end
end K1_13_6_2_4_1
end
section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
namespace K1_14_2_2_7_3_3_2
noncomputable section
open K1_14_2 K1_14_3R_3_1
open Polynomial
open scoped nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
private theorem eval_finrank {K E : Type} [Field K] [Field E] [Algebra K E] (z : E) :
    letI : Algebra (Polynomial K) E := (aeval z : (Polynomial K) →ₐ[K] E).toRingHom.toAlgebra
    Module.finrank (Polynomial K) E = functionDegree K z := by
  classical
  let : Algebra (Polynomial K) E := (aeval z : (Polynomial K) →ₐ[K] E).toRingHom.toAlgebra
  unfold functionDegree
  split_ifs with hz
  · apply Module.finrank_eq_zero_of_not_faithfulSMul
    exact fun hf => (isAlgebraic_iff_not_injective.mp hz)
      ((faithfulSMul_iff_algebraMap_injective (Polynomial K) E).mp hf)
  · let B := IntermediateField.adjoin K ({z} : Set E)
    let U := Algebra.adjoin K ({z} : Set E)
    have ht : Transcendental K z := hz
    let e := Polynomial.algEquivOfTranscendental K z ht
    let : Algebra (Polynomial K) B := ((algebraMap U B).comp e.toRingHom).toAlgebra
    let : IsFractionRing (Polynomial K) B := IsFractionRing.of_ringEquiv_left e.toRingEquiv fun _ => rfl
    let : IsScalarTower (Polynomial K) B E := IsScalarTower.of_algebraMap_eq fun p => by
      change aeval z p = (Polynomial.algEquivOfTranscendental K z ht p : E)
      rw [Polynomial.algEquivOfTranscendental_apply, aeval_subalgebra_coe]
    exact (IsFractionRing.finrank_right_eq (Polynomial K) B E).symm
private def polyToRat (A F : Type) [CommRing A] [Field F] [Algebra A F] :
    (Polynomial A) →+* RatFunc F :=
  (algebraMap (Polynomial F) (RatFunc F)).comp (Polynomial.mapRingHom (algebraMap A F))
@[simp] private theorem polyToRat_C {A F : Type} [CommRing A] [Field F] [Algebra A F] (a : A) :
    polyToRat A F (C a) = RatFunc.C (algebraMap A F a) := by simp [polyToRat]
@[simp] private theorem polyToRat_X (A F : Type) [CommRing A] [Field F] [Algebra A F] :
    polyToRat A F Polynomial.X = RatFunc.X := by simp [polyToRat]
private theorem polyToRat_isFractionRing (A F : Type) [CommRing A] [IsDomain A]
    [Field F] [Algebra A F] [IsFractionRing A F] :
    letI : Algebra (Polynomial A) (RatFunc F) := (polyToRat A F).toAlgebra
    IsFractionRing (Polynomial A) (RatFunc F) := by
  let : Algebra (Polynomial A) (RatFunc F) := (polyToRat A F).toAlgebra
  let : FaithfulSMul (Polynomial A) (RatFunc F) := (faithfulSMul_iff_algebraMap_injective ..).mpr <|
    (IsFractionRing.injective (Polynomial F) (RatFunc F)).comp
      (Polynomial.map_injective _ (IsFractionRing.injective A F))
  apply IsFractionRing.of_field
  let M : Submonoid (Polynomial A) := A⁰.map Polynomial.C
  let : Algebra (Polynomial A) (Polynomial F) := Polynomial.algebra A F
  let : IsLocalization M (Polynomial F) := Polynomial.isLocalization A⁰ F
  let j := algebraMap (Polynomial F) (RatFunc F)
  intro z
  obtain ⟨r, s, -, hz⟩ := IsFractionRing.div_surjective (Polynomial F) z
  obtain ⟨a, b, d, ha, hb⟩ := IsLocalization.surj₂ M (Polynomial F) r s
  let t := algebraMap (Polynomial A) (Polynomial F) (d : (Polynomial A))
  have ht : j t ≠ 0 := ((IsLocalization.map_units (Polynomial F) d).map j).ne_zero
  have ha' : j r * j t = polyToRat A F a := by
    rw [← map_mul]
    exact congrArg j ha
  have hb' : j s * j t = polyToRat A F b := by
    rw [← map_mul]
    exact congrArg j hb
  change ∃ a b, z = polyToRat A F a / polyToRat A F b
  exact ⟨a, b, by rw [← ha', ← hb', mul_div_mul_right _ _ ht, hz]⟩
private def nested (k : Type) [Field k] : Parameters k ≃+* Polynomial (Polynomial k) :=
  (MvPolynomial.finSuccEquiv k 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv)
@[simp] private theorem nested_C {k : Type} [Field k] (c : k) :
    nested k (MvPolynomial.C c) = C (C c) := by
  simp [nested, MvPolynomial.finSuccEquiv_apply, MvPolynomial.uniqueAlgEquiv_apply]
@[simp] private theorem nested_X0 {k : Type} [Field k] :
    nested k (MvPolynomial.X 0) = Polynomial.X (R := Polynomial k) := by
  change Polynomial.map _ (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
@[simp] private theorem nested_X1 {k : Type} [Field k] :
    nested k (MvPolynomial.X 1) = C (Polynomial.X (R := k)) := by
  let e := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  change Polynomial.map e.toRingHom
    (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  apply congrArg C
  change MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X) (MvPolynomial.X 0) = _
  rw [MvPolynomial.eval₂_X]
private def interceptOuter (k : Type) [Field k] : Parameters k ≃+* Polynomial (Polynomial k) :=
  (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.trans (nested k)
@[simp] private theorem interceptOuter_C {k : Type} [Field k] (c : k) :
    interceptOuter k (MvPolynomial.C c) = C (C c) := by simp [interceptOuter]
@[simp] private theorem interceptOuter_X0 {k : Type} [Field k] :
    interceptOuter k (MvPolynomial.X 0) = C (Polynomial.X (R := k)) := by simp [interceptOuter]
@[simp] private theorem interceptOuter_X1 {k : Type} [Field k] :
    interceptOuter k (MvPolynomial.X 1) = Polynomial.X (R := Polynomial k) := by simp [interceptOuter]
private theorem pencilAlgebra_polynomial {k F : Type} [Field k] [Field F] [Algebra k F]
    (p : (Polynomial k)) :
    letI := pencilAlgebra k (F := F)
    algebraMap (RatFunc k) (RatFunc F) (algebraMap (Polynomial k) (RatFunc k) p) =
      polyToRat k F p := by
  let : Algebra (RatFunc k) (RatFunc F) := pencilAlgebra k
  change RatFunc.mapRingHom _ _ (algebraMap (Polynomial k) (RatFunc k) p) = _
  simp only [polyToRat, RingHom.comp_apply, RatFunc.coe_mapRingHom_eq_coe_map]
  simpa using RatFunc.map_apply_div (Polynomial.mapRingHom (algebraMap k F))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap k F).injective)) p 1
variable {k : Type} [Field k] (H : Ideal (Ambient k)) [H.IsPrime]
theorem pencil_finrank (g h : Ambient k) :
    parameterRank H g h =
      jetPencilDegree k (toFunction (Ideal.Quotient.mk H g))
        (toFunction (Ideal.Quotient.mk H h)) := by
  let A := CoordinateRing H
  let F := FractionRing A
  let L := RatFunc F
  let R := Parameters k
  let T := Polynomial (Polynomial k)
  let S := (Polynomial (RatFunc k))
  let D := (Polynomial A)
  let J := polyToRat A F
  let aRD : Algebra R D := (parameterEval H g h).toAlgebra
  let : Module R D := aRD.toModule
  let : SMul R D := aRD.toSMul
  let aDL : Algebra D L := J.toAlgebra
  let : SMul D L := aDL.toSMul
  let : IsFractionRing D L := polyToRat_isFractionRing A F
  let aRL : Algebra R L := (J.comp (parameterEval H g h)).toAlgebra
  let : SMul R L := aRL.toSMul
  let : Module R L := aRL.toModule
  let : IsScalarTower R D L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change Module.finrank R D = _
  rw [IsFractionRing.finrank_left_eq (S := D) R L]
  let : Algebra (RatFunc k) L := pencilAlgebra k
  let z := J (intercept H g h)
  have hz : z = algebraMap F L (toFunction (Ideal.Quotient.mk H g)) +
      RatFunc.X * algebraMap F L (toFunction (Ideal.Quotient.mk H h)) := by
    change J (intercept H g h) = RatFunc.C (algebraMap A F (Ideal.Quotient.mk H g)) +
      RatFunc.X * RatFunc.C (algebraMap A F (Ideal.Quotient.mk H h))
    simp only [J, intercept, map_add, map_mul, polyToRat_C, polyToRat_X]
  rw [jetPencilDegree, ← hz, ← eval_finrank z]
  let aSL : Algebra S L := (aeval z : S →ₐ[RatFunc k] L).toRingHom.toAlgebra
  let : SMul S L := aSL.toSMul
  let aTS : Algebra T S := Polynomial.algebra (Polynomial k) (RatFunc k)
  let : SMul T S := aTS.toSMul
  let aTL : Algebra T L := ((algebraMap S L).comp (algebraMap T S)).toAlgebra
  let : SMul T L := aTL.toSMul
  let : IsScalarTower T S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M : Submonoid T := (Polynomial k)⁰.map Polynomial.C
  let : IsLocalization M S := Polynomial.isLocalization (Polynomial k)⁰ (RatFunc k)
  have hm : M ≤ T⁰ := map_le_nonZeroDivisors_of_injective Polynomial.C Polynomial.C_injective le_rfl
  rw [IsLocalization.finrank_eq S M hm]
  apply Algebra.finrank_eq_of_equiv_equiv (interceptOuter k) (RingEquiv.refl L)
  apply MvPolynomial.ringHom_ext
  · intro c
    change aeval z ((interceptOuter k (MvPolynomial.C c)).map (algebraMap (Polynomial k) (RatFunc k))) =
      J (parameterEval H g h (MvPolynomial.C c))
    simp only [interceptOuter_C, map_C, aeval_C, pencilAlgebra_polynomial,
      parameterEval_C, J, polyToRat_C]
    exact congrArg (RatFunc.C (K := F)) (IsScalarTower.algebraMap_apply k A F c)
  · intro i
    fin_cases i
    · change aeval z ((interceptOuter k (MvPolynomial.X 0)).map
          (algebraMap (Polynomial k) (RatFunc k))) = J (parameterEval H g h (MvPolynomial.X 0))
      simp only [interceptOuter_X0, map_C, aeval_C, pencilAlgebra_polynomial,
        parameterEval_X0, J, polyToRat_X]
    · change aeval z ((interceptOuter k (MvPolynomial.X 1)).map
          (algebraMap (Polynomial k) (RatFunc k))) = J (parameterEval H g h (MvPolynomial.X 1))
      simp [z]
theorem vertical_finrank (g : Ambient k) :
    parameterRank H g 0 =
      functionDegree k (toFunction (Ideal.Quotient.mk H g)) := by
  let A := CoordinateRing H
  let F := FractionRing A
  let L := RatFunc F
  let R := Parameters k
  let T := Polynomial (Polynomial k)
  let D := (Polynomial A)
  let P := (Polynomial F)
  let J := polyToRat A F
  let aRD : Algebra R D := (parameterEval H g 0).toAlgebra
  let : Module R D := aRD.toModule
  let : SMul R D := aRD.toSMul
  let aDL : Algebra D L := J.toAlgebra
  let : SMul D L := aDL.toSMul
  let : IsFractionRing D L := polyToRat_isFractionRing A F
  let aRL : Algebra R L := (J.comp (parameterEval H g 0)).toAlgebra
  let : SMul R L := aRL.toSMul
  let : Module R L := aRL.toModule
  let : IsScalarTower R D L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let v := toFunction (Ideal.Quotient.mk H g)
  let : Algebra (Polynomial k) F := (aeval v : (Polynomial k) →ₐ[k] F).toRingHom.toAlgebra
  let aTP : Algebra T P := Polynomial.algebra (Polynomial k) F
  let : Module T P := aTP.toModule
  let : SMul T P := aTP.toSMul
  let aTL : Algebra T L := ((algebraMap P L).comp (algebraMap T P)).toAlgebra
  let : SMul T L := aTL.toSMul
  let : IsScalarTower T P L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change Module.finrank R D = _
  rw [IsFractionRing.finrank_left_eq (S := D) R L, ← eval_finrank v]
  calc
    Module.finrank R L = Module.finrank T L := by
      apply Algebra.finrank_eq_of_equiv_equiv (nested k) (RingEquiv.refl L)
      apply MvPolynomial.ringHom_ext
      · intro c
        change algebraMap P L ((nested k (MvPolynomial.C c)).map (algebraMap (Polynomial k) F)) =
          J (parameterEval H g 0 (MvPolynomial.C c))
        simp [RingHom.algebraMap_toAlgebra, J, polyToRat]
        exact congrArg (RatFunc.C (K := F)) (IsScalarTower.algebraMap_apply k A F c)
      · intro i
        fin_cases i
        · change algebraMap P L ((nested k (MvPolynomial.X 0)).map (algebraMap (Polynomial k) F)) =
            J (parameterEval H g 0 (MvPolynomial.X 0))
          simp [J, polyToRat]
          rfl
        · change algebraMap P L ((nested k (MvPolynomial.X 1)).map (algebraMap (Polynomial k) F)) =
            J (parameterEval H g 0 (MvPolynomial.X 1))
          simp [RingHom.algebraMap_toAlgebra, J, polyToRat, intercept, v, toFunction]
          rfl
    _ = Module.finrank T P := (IsFractionRing.finrank_left_eq (S := P) T L).symm
    _ = Module.finrank (Polynomial k) F := congrArg Cardinal.toNat (rank_polynomial_polynomial (Polynomial k) F)
end
end K1_14_2_2_7_3_3_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_7_3_3_2
noncomputable section
open K1_14_2_2_7_3 K1_14_2_2_7_3_3
theorem proof : K1_14_2_2_7_3_3.c2 := by
  intro k _ H _ _ _ _
  constructor
  · have hi : fibreIdeal H (MvPolynomial.X 0) (MvPolynomial.X 1) =
        H.map (genericBase k) ⊔ Ideal.span
          {MvPolynomial.X 0 + MvPolynomial.C (planeScalar k 0) * MvPolynomial.X 1 -
            MvPolynomial.C (planeScalar k 1)} := by
      simp only [fibreIdeal, fibreEquation, MvPolynomial.map_X]
    have h := (fibre_finrank H (MvPolynomial.X 0) (MvPolynomial.X 1)).trans
      (pencil_finrank H (MvPolynomial.X 0) (MvPolynomial.X 1))
    rw [hi] at h
    exact h
  · have hi : fibreIdeal H (MvPolynomial.X 3) 0 =
        H.map (genericBase k) ⊔ Ideal.span
          {MvPolynomial.X 3 - MvPolynomial.C (planeScalar k 1)} := by
      simp only [fibreIdeal, fibreEquation, MvPolynomial.map_X, map_zero, mul_zero, add_zero]
    have h := (fibre_finrank H (MvPolynomial.X 3) 0).trans (vertical_finrank H (MvPolynomial.X 3))
    rw [hi] at h
    exact h
end
end K1_14_2_2_7_3_3_2
end
section
namespace K1_14_2_5
noncomputable section
open K1 K1_13 K1_14 K1_14_2 Polynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private def odeView : MvPolynomial (Fin 2) FX ≃ₐ[FX] ODE :=
  (firstView FX).trans (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv FX (Fin 1)))
private theorem odeView_coeff (q : MvPolynomial (Fin 2) FX) (m : Fin 2 →₀ ℕ) :
    (((odeView q).coeff (m 1)).coeff (m 0)) = q.coeff m := by
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom
    (firstView FX q)).coeff (m 1)).coeff (m 0) = _
  rw [Polynomial.coeff_map]
  change (MvPolynomial.uniqueAlgEquiv FX (Fin 1) ((firstView FX q).coeff (m 1))).coeff
    (m 0) = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, firstView,
    AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.optionEquivLeft_coeff_coeff]
  have hm : (Finsupp.single (default : Fin 1) (m 0)).optionElim (m 1) =
      m.mapDomain finSuccEquivLast := by
    ext o
    cases o with
    | none =>
      rw [Finsupp.optionElim_apply_none,
        ← show finSuccEquivLast (1 : Fin 2) = none from finSuccEquivLast_last,
        Finsupp.mapDomain_apply_of_injective finSuccEquivLast.injective]
    | some i =>
      have hi : i = default := Subsingleton.elim _ _
      subst i
      rw [Finsupp.optionElim_apply_some, Finsupp.single_eq_same,
        ← finSuccEquivLast_castSucc (default : Fin 1),
        Finsupp.mapDomain_apply_of_injective finSuccEquivLast.injective]
      rfl
  rw [hm, MvPolynomial.coeff_rename_mapDomain _ finSuccEquivLast.injective]
private theorem odeView_eval (q : MvPolynomial (Fin 2) FX) (S : (Polynomial K)) :
    fixedAt (odeView q) S = MvPolynomial.eval ![atX S, atX S.derivative] q := by
  have h := MvPolynomial.optionEquivLeft_elim_eval FX (Fin 1) (fun _ : Fin 1 => atX S) (atX S.derivative)
    (MvPolynomial.rename finSuccEquivLast q)
  rw [MvPolynomial.eval_rename] at h
  have hvec : (fun o : Option (Fin 1) => o.elim (atX S.derivative) (fun _ => atX S)) ∘
      finSuccEquivLast = ![atX S, atX S.derivative] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at h
  rw [fixedAt, Polynomial.eval₂_eq_eval_map]
  change ((Polynomial.map (evalRingHom (atX S))
    (Polynomial.map (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom (firstView FX q))).eval
      (atX S.derivative)) = _
  have hcomp : (evalRingHom (atX S)).comp
      (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom =
      MvPolynomial.eval (fun _ : Fin 1 => atX S) := by
    apply RingHom.ext
    intro f
    change (MvPolynomial.uniqueAlgEquiv FX (Fin 1) f).eval (atX S) =
      MvPolynomial.eval (fun _ : Fin 1 => atX S) f
    simpa only [Polynomial.eval₂_id, MvPolynomial.eval₂_id] using
      (MvPolynomial.eval₂_const_uniqueAlgEquiv (f := f) (φ := RingHom.id FX) (a := atX S))
  rw [Polynomial.map_map, hcomp]
  exact h.symm
private theorem eval_lift (q : Row 2) (S : (Polynomial K)) :
    MvPolynomial.eval ![atX S, atX S.derivative] (MvPolynomial.map
      (algebraMap (Polynomial Geom) FX) q) = algebraMap (Polynomial Geom) FX (atJet q (extend S)) := by
  have h : ![atX S, atX S.derivative] = algebraMap (Polynomial Geom) FX ∘ jet (extend S) := by
    funext i
    fin_cases i
    · simp [atX, liftPoly, jet]
    · simp [atX, liftPoly, jet, Polynomial.derivative_map]
  rw [h, atJet, MvPolynomial.map_eval]
theorem clear_equation (G : ODE) {B J : ℕ} (hG : G ≠ 0) (hJ : G.natDegree ≤ J)
    (hB : ∀ j i, (G.coeff j).coeff i ≠ 0 → i+j ≤ B) :
    ∃ q : Row 2, q ≠ 0 ∧ q.totalDegree ≤ B ∧ q.degreeOf 1 ≤ J ∧
      ∀ S : (Polynomial K), fixedAt G S = 0 → atJet q (extend S) = 0 := by
  classical
  let f := odeView.symm G
  let D := ((Polynomial Geom)⁰).map (MvPolynomial.C (σ := Fin 2))
  obtain ⟨⟨q, d⟩, he⟩ := IsLocalization.surj D f
  obtain ⟨a, ha, hd⟩ := d.property
  have hmap : f * MvPolynomial.C (algebraMap (Polynomial Geom) FX a) =
      MvPolynomial.map (algebraMap (Polynomial Geom) FX) q := by
    change f * MvPolynomial.map (algebraMap (Polynomial Geom) FX) (d : Row 2) =
      MvPolynomial.map (algebraMap (Polynomial Geom) FX) q at he
    rwa [← hd, MvPolynomial.map_C] at he
  have hinj : Function.Injective (algebraMap (Polynomial Geom) FX) := IsFractionRing.injective _ _
  have hne : f ≠ 0 := (map_ne_zero_iff _ odeView.symm.injective).mpr hG
  have haq : algebraMap (Polynomial Geom) FX a ≠ 0 := (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero ha)
  have hq : q ≠ 0 := by
    intro hz
    exact mul_ne_zero hne ((map_ne_zero_iff _ (MvPolynomial.C_injective (Fin 2) FX)).mpr haq)
      (by simpa only [hz, map_zero] using hmap)
  have hc (m : Fin 2 →₀ ℕ) (hm : m ∈ q.support) : (G.coeff (m 1)).coeff (m 0) ≠ 0 := by
    have hh := congrArg (fun z : MvPolynomial (Fin 2) FX => z.coeff m) hmap
    rw [mul_comm f, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, ← odeView_coeff,
      show odeView f = G from odeView.apply_symm_apply G] at hh
    intro hz
    exact (map_ne_zero_iff _ hinj).mpr (MvPolynomial.mem_support_iff.mp hm)
      (by simpa only [hz, mul_zero] using hh.symm)
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro m hm
    change m.sum (fun _ n => n) ≤ B
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    exact hB _ _ (hc m hm)
  · rw [MvPolynomial.degreeOf_eq_sup]
    apply Finset.sup_le
    intro m hm
    refine le_trans ?_ hJ
    by_contra! hgt
    exact hc m hm (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_zero])
  · intro S hS
    have h := congrArg (MvPolynomial.eval ![atX S, atX S.derivative]) hmap
    rw [eval_lift, map_mul, ← odeView_eval, show odeView f = G from odeView.apply_symm_apply G,
      hS, zero_mul] at h
    exact hinj (h.symm.trans (map_zero _).symm)
end
end K1_14_2_5
end
section
namespace K1_14_2_1_2
noncomputable section
open K1_14 K1_14_2_1 Polynomial Finset
open scoped BigOperators
theorem seed_finrank (U : ℕ) :
    Module.finrank FX (MvPolynomial.restrictTotalDegree (Fin 2) FX U) = triangle U := by
  rw [MvPolynomial.restrictTotalDegree,
    Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport FX _),
    Nat.card_coe_set_eq]
  change {e : Fin 2 →₀ ℕ | e.degree ≤ U}.ncard = triangle U
  rw [Finsupp.ncard_setOf_degree_le]
  simp [triangle, Nat.choose_two_right, Nat.mul_comm (U + 2)]
end
end K1_14_2_1_2
end
end Merged_Fast073
section Merged_Fast075
set_option autoImplicit true
section
namespace K1_14_2_2_7_3_3_1_4
theorem proof : K1_14_2_2_7_3_3_1.c4 :=
  K1_14_3R_3_1_3_5.proof
end K1_14_2_2_7_3_3_1_4
end
section
namespace K1_14_2_2_7_2_3
theorem proof : K1_14_2_2_7_2.c3 :=
  of_place_laws K1_14_3R_3_1_3_1.proof K1_14_3R_3_1_3_2.proof
    K1_14_3R_3_1_3_3.proof K1_14_3R_3_1_3_4.proof K1_14_3R_3_1_3_5.proof
end K1_14_2_2_7_2_3
end
end Merged_Fast075
end

/- The Hilbert function of the section is independent of the pole count. -/
section
set_option autoImplicit false
namespace K1_13_6_2_4_1
noncomputable section
open K1_13_6 MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
theorem standard_piece_rank {σ : Type} (s : σ → Fin 5) (m : MonomialOrder σ)
    (J : Ideal (MvPolynomial σ GeoField)) (hJ : J.IsHomogeneous (piece s)) (t : Grade) :
    gradedHilbert s J t =
      {a ∈ m.standardExponents J | Finsupp.weight (slotWeight s) a = t}.ncard := by
  let A := {a ∈ m.standardExponents J | Finsupp.weight (slotWeight s) a = t}
  let S := restrictSupport GeoField A
  let T := (piece s t).map (Ideal.Quotient.mkₐ GeoField J).toLinearMap
  let L : S →ₗ[GeoField] T :=
    ((Ideal.Quotient.mkₐ GeoField J).toLinearMap.domRestrict S).codRestrict T fun z =>
      ⟨z.val, fun _ he => (z.property (mem_support_iff.mpr he)).2, rfl⟩
  have hinj : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    apply m.eq_of_mem_standardSpace_of_sub_mem
    · exact fun _ ha => (x.property ha).1
    · exact fun _ ha => (y.property ha).1
    · exact Ideal.Quotient.eq.mp (congrArg Subtype.val h)
  have hsurj : Function.Surjective L := by
    intro y
    obtain ⟨b, hb, hby⟩ := y.property
    obtain ⟨q, hq, hbq, _⟩ := m.exists_mem_standardSpace_sub_mem J b
    let r := weightedHomogeneousComponent (slotWeight s) t q
    have hr : r ∈ S := by
      intro a ha
      have hw : r.IsWeightedHomogeneous (slotWeight s) t :=
        weightedHomogeneousComponent_isWeightedHomogeneous t q
      refine ⟨hq ?_, hw (mem_support_iff.mp ha)⟩
      change a ∈ (weightedHomogeneousComponent (slotWeight s) t q).support at ha
      rw [support_weightedHomogeneousComponent] at ha
      exact (Finset.mem_filter.mp ha).1
    have hbr : b - r ∈ J := by
      have hc := weightedHomogeneousComponent_mem_of_mem _ _ hJ hbq t
      rwa [map_sub, weightedHomogeneousComponent_eq_self (show
        b.IsWeightedHomogeneous (slotWeight s) t from hb)] at hc
    exact ⟨⟨r, hr⟩, Subtype.ext ((Ideal.Quotient.eq.mpr hbr).symm.trans hby)⟩
  let e := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  change Module.finrank GeoField T = A.ncard
  rw [← e.finrank_eq, Module.finrank_eq_nat_card_basis (basisRestrictSupport GeoField A),
    Nat.card_coe_set_eq]
theorem forms_of_counts
    (hc : ∀ (σ : Type) [Finite σ] (s : σ → Fin 5) (A C : Finset (σ →₀ ℕ)),
      outside C ⊆ outside A → ∃ p q : Form,
        Represents p (fun t => sliceCount s A t) ∧
        Represents q (fun t => sliceCount s C t) ∧ TopNonnegative (p - q))
    (σ : Type) [Finite σ] (s : σ → Fin 5) (J K : Ideal (MvPolynomial σ GeoField))
    (hJ : J.IsHomogeneous (piece s)) (hK : K.IsHomogeneous (piece s)) (hJK : J ≤ K) :
    ∃ p q : Form, Represents p (fun t => gradedHilbert s J t) ∧
      Represents q (fun t => gradedHilbert s K t) ∧ TopNonnegative (p - q) := by
  let _ := Fintype.ofFinite σ
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let m : MonomialOrder σ := MonomialOrder.degLex
  obtain ⟨A, hA⟩ := m.exists_finset_standardExponents_iff J
  obtain ⟨C, hC⟩ := m.exists_finset_standardExponents_iff K
  have hJA : m.standardExponents J = outside A := Set.ext hA
  have hKC : m.standardExponents K = outside C := Set.ext hC
  have hsub : outside C ⊆ outside A := by
    rw [← hJA, ← hKC]
    intro a ha p hp
    exact ha p (hJK hp)
  obtain ⟨p, q, hp, hq, hpq⟩ := hc σ s A C hsub
  have hilbertJ (t : Grade) : gradedHilbert s J t = sliceCount s A t := by
    rw [standard_piece_rank s m J hJ t, hJA]
    rfl
  have hilbertK (t : Grade) : gradedHilbert s K t = sliceCount s C t := by
    rw [standard_piece_rank s m K hK t, hKC]
    rfl
  exact ⟨p, q, by simpa only [hilbertJ] using hp, by simpa only [hilbertK] using hq, hpq⟩
end
end K1_13_6_2_4_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1_1
open K1_13_6_2_4_1 MvPolynomial
open scoped BigOperators
private theorem degree_add_eq_max {p q : Form} (hp : TopNonnegative p)
    (hq : TopNonnegative q) : (p + q).totalDegree = max p.totalDegree q.totalDegree := by
  classical
  rcases lt_trichotomy p.totalDegree q.totalDegree with h | h | h
  · rw [totalDegree_add_eq_right_of_totalDegree_lt h, max_eq_right h.le]
  · rw [← h, max_self]
    refine le_antisymm ((totalDegree_add p q).trans_eq (by rw [← h, max_self])) ?_
    by_cases he : p = 0
    · simp [he]
    obtain ⟨a, ha, hd⟩ := p.support.exists_mem_eq_sup (by simpa using he)
      (fun m : Grade => m.degree)
    change p.totalDegree = a.degree at hd
    have hpa : 0 < p.coeff a :=
      lt_of_le_of_ne (hp a hd.le) (Ne.symm (mem_support_iff.mp ha))
    have hqa := hq a (h.symm.trans_le hd.le)
    have hsum : a ∈ (p + q).support := mem_support_iff.mpr (by
      change p.coeff a + q.coeff a ≠ 0
      exact (add_pos_of_pos_of_nonneg hpa hqa).ne')
    exact hd.le.trans (le_totalDegree hsum)
  · rw [totalDegree_add_eq_left_of_totalDegree_lt h, max_eq_left h.le]
private theorem top_add {p q : Form} (hp : TopNonnegative p) (hq : TopNonnegative q) :
    TopNonnegative (p + q) := by
  intro a ha
  rw [degree_add_eq_max hp hq] at ha
  change 0 ≤ p.coeff a + q.coeff a
  exact add_nonneg (hp a ((le_max_left _ _).trans ha)) (hq a ((le_max_right _ _).trans ha))
theorem top_sum {ι : Type} (S : Finset ι) (f : ι → Form)
    (h : ∀ i ∈ S, TopNonnegative (f i)) : TopNonnegative (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [TopNonnegative]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact top_add (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
private theorem top_mul {p q : Form} (hp : TopNonnegative p) (hq : TopNonnegative q) :
    TopNonnegative (p * q) := by
  classical
  by_cases hpn : p = 0
  · simp [hpn, TopNonnegative]
  by_cases hqn : q = 0
  · simp [hqn, TopNonnegative]
  intro a ha
  rw [totalDegree_mul_of_isDomain hpn hqn] at ha
  rw [coeff_mul]
  apply Finset.sum_nonneg
  intro bc hbc
  have hd := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp hbc)
  rw [map_add] at hd
  by_cases hb : p.totalDegree < bc.1.degree
  · rw [coeff_eq_zero_of_totalDegree_lt hb, zero_mul]
  by_cases hc : q.totalDegree < bc.2.degree
  · rw [coeff_eq_zero_of_totalDegree_lt hc, mul_zero]
  exact mul_nonneg (hp _ (by omega)) (hq _ (by omega))
private theorem top_C {r : ℚ} (hr : 0 ≤ r) : TopNonnegative (C r : Form) := by
  intro a _
  rw [coeff_C]
  split <;> simp_all
private theorem top_prod {ι : Type} (S : Finset ι) (f : ι → Form)
    (h : ∀ i ∈ S, TopNonnegative (f i)) : TopNonnegative (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (top_C (r := 1) zero_le_one)
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact top_mul (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
private theorem top_linear (j : Fin 5) (r : ℚ) : TopNonnegative (MvPolynomial.X j + C r : Form) := by
  classical
  intro a ha
  rw [totalDegree_add_eq_left_of_totalDegree_lt (by simp), totalDegree_X] at ha
  have hr : (C r : Form).totalDegree < a.degree := by
    simpa only [totalDegree_C] using Nat.lt_of_succ_le ha
  change 0 ≤ (MvPolynomial.X j : Form).coeff a + (C r : Form).coeff a
  rw [coeff_eq_zero_of_totalDegree_lt hr, add_zero, coeff_X]
  split <;> simp
noncomputable def slotForm (j : Fin 5) (d k : ℕ) : Form :=
  C ((d.factorial : ℚ)⁻¹) *
    ∏ r ∈ Finset.range d, (MvPolynomial.X j + C ((r : ℚ) + 1 - (k : ℚ)))
theorem slotForm_top (j : Fin 5) (d k : ℕ) : TopNonnegative (slotForm j d k) := by
  exact top_mul (top_C (by positivity))
    (top_prod _ _ fun r _ => top_linear j _)
private theorem asc_eval (d : ℕ) (z : ℚ) :
    (ascPochhammer ℚ d).eval z = ∏ r ∈ Finset.range d, (z + (r : ℚ)) := by
  induction d with
  | zero => simp [ascPochhammer_zero]
  | succ d ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]
theorem slotForm_eval (j : Fin 5) (d k : ℕ) (t : Grade) (h : k ≤ t j + d) :
    eval (fun i => (t i : ℚ)) (slotForm j d k) = ((t j + d - k).choose d : ℚ) := by
  rw [← Polynomial.preHilbertPoly_eq_choose_add_sub ℚ d h]
  simp only [slotForm, map_mul, eval_C, map_prod, map_add, eval_X, Polynomial.preHilbertPoly,
    Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, asc_eval]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => by ring
theorem top_product (f : Fin 5 → Form) (h : ∀ i, TopNonnegative (f i)) :
    TopNonnegative (∏ i, f i) :=
  top_prod _ _ fun i _ => h i
end K1_13_6_2_4_1_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1_1
open K1_13_6_2_4_1
open scoped BigOperators
abbrev Cell {σ : Type} (b : σ →₀ ℕ) := (x : σ) → Fin (b x + 1)
def clip {σ : Type} (b a : σ →₀ ℕ) : Cell b :=
  fun x => ⟨min (a x) (b x), Nat.lt_succ_of_le (min_le_right _ _)⟩
noncomputable def base {σ : Type} [Finite σ] {b : σ →₀ ℕ} (u : Cell b) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => (u x).val
@[simp] theorem base_apply {σ : Type} [Finite σ] {b : σ →₀ ℕ} (u : Cell b) (x : σ) :
    base u x = (u x).val := rfl
private theorem outside_clip {σ : Type} [Finite σ] {b : σ →₀ ℕ}
    {A : Finset (σ →₀ ℕ)} (hA : ∀ d ∈ A, d ≤ b) (a : σ →₀ ℕ) :
    base (clip b a) ∈ outside A ↔ a ∈ outside A := by
  change (∀ d ∈ A, ¬ d ≤ base (clip b a)) ↔ (∀ d ∈ A, ¬ d ≤ a)
  have hd (d : σ →₀ ℕ) (hm : d ∈ A) : d ≤ base (clip b a) ↔ d ≤ a := by
    constructor
    · intro h x
      exact (h x).trans (min_le_left _ _)
    · intro h x
      exact le_min (h x) (hA d hm x)
  exact ⟨fun h d hm hle => h d hm ((hd d hm).mpr hle),
    fun h d hm hle => h d hm ((hd d hm).mp hle)⟩
theorem weight_apply_slot {σ : Type} [Fintype σ] (s : σ → Fin 5) (a : σ →₀ ℕ)
    (j : Fin 5) : Finsupp.weight (slotWeight s) a j =
      ∑ x ∈ Finset.univ.filter (fun x => s x = j), a x := by
  rw [Finsupp.weight_eq_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : s x = j
  · simp [slotWeight, unitGrade, h]
  · simp [slotWeight, unitGrade, h, Ne.symm h]
private theorem finite_weight_fiber {σ : Type} [Fintype σ] (s : σ → Fin 5) (t : Grade) :
    {a : σ →₀ ℕ | Finsupp.weight (slotWeight s) a = t}.Finite := by
  classical
  apply (Finsupp.finite_of_degree_le (σ := σ) (∑ x : σ, t (s x))).subset
  intro a ha
  change Finsupp.weight (slotWeight s) a = t at ha
  rw [Set.mem_ofPred_eq, Finsupp.degree_eq_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← ha, weight_apply_slot]
  exact Finset.single_le_sum (f := fun v => a v) (fun _ _ => Nat.zero_le _)
    (by simp)
def cellSlice {σ : Type} (s : σ → Fin 5) {b : σ →₀ ℕ} (u : Cell b)
    (t : Grade) : Set (σ →₀ ℕ) :=
  {a | clip b a = u ∧ Finsupp.weight (slotWeight s) a = t}
noncomputable def cells {σ : Type} [Fintype σ] {b : σ →₀ ℕ}
    (A : Finset (σ →₀ ℕ)) : Finset (Cell b) := by
  classical
  exact Finset.univ.filter fun u => base u ∈ outside A
theorem cells_mono {σ : Type} [Fintype σ] {b : σ →₀ ℕ} {A C : Finset (σ →₀ ℕ)}
    (h : outside C ⊆ outside A) : cells (b := b) C ⊆ cells A := by
  classical
  intro u hu
  simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact h hu
theorem sliceCount_eq_sum {σ : Type} [Fintype σ] (s : σ → Fin 5)
    (b : σ →₀ ℕ) (A : Finset (σ →₀ ℕ)) (hA : ∀ d ∈ A, d ≤ b) (t : Grade) :
    sliceCount s A t = ∑ u ∈ cells (b := b) A, (cellSlice s u t).ncard := by
  classical
  let S := cells (b := b) A
  have heq : {a ∈ outside A | Finsupp.weight (slotWeight s) a = t} =
      ⋃ u ∈ (S : Set (Cell b)), cellSlice s u t := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, cellSlice]
    constructor
    · rintro ⟨ha, ht⟩
      exact ⟨clip b a, by simpa [S, cells] using (outside_clip hA a).mpr ha, rfl, ht⟩
    · rintro ⟨u, hu, rfl, ht⟩
      exact ⟨(outside_clip hA a).mp (by simpa [S, cells] using hu), ht⟩
  have hf (u : Cell b) : (cellSlice s u t).Finite :=
    (finite_weight_fiber s t).subset fun _ ha => ha.2
  have hd : (S : Set (Cell b)).PairwiseDisjoint (fun u => cellSlice s u t) := by
    intro u _ v _ huv
    exact Set.disjoint_left.mpr fun _ ha hb => huv (ha.1.symm.trans hb.1)
  rw [sliceCount, heq,
    (Finset.finite_toSet S).ncard_biUnion (fun u _ => hf u) hd,
    finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet S)]
  have hS : (Finset.finite_toSet S).toFinset = S := by
    ext u
    rw [Set.Finite.mem_toFinset, Finset.mem_coe]
  rw [hS]
end K1_13_6_2_4_1_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1_1
open K1_13_6_2_4_1 MvPolynomial
open scoped BigOperators
section
variable {σ : Type} [Fintype σ] {b : σ →₀ ℕ}
private theorem clip_eq_iff (u : Cell b) (a : σ →₀ ℕ) :
    clip b a = u ↔ base u ≤ a ∧ ∀ x, (u x).val < b x → a x = base u x := by
  constructor
  · intro h
    have hx (x : σ) : min (a x) (b x) = (u x).val :=
      congrArg (fun v : Cell b => (v x).val) h
    refine ⟨fun x => (hx x).symm.le.trans (min_le_left _ _), fun x hlt => ?_⟩
    have hm := hx x
    change a x = (u x).val
    rw [min_def] at hm
    split at hm <;> omega
  · rintro ⟨hle, hfix⟩
    funext x
    apply Fin.ext
    change min (a x) (b x) = (u x).val
    have hcap := Nat.le_of_lt_succ (u x).isLt
    by_cases hlt : (u x).val < b x
    · have hfixx : a x = (u x).val := hfix x hlt
      rw [hfixx, min_eq_left hcap]
    · have he : (u x).val = b x := by omega
      have hlex : (u x).val ≤ a x := hle x
      rw [he, min_eq_right (he ▸ hlex)]
private def free (s : σ → Fin 5) (u : Cell b) (j : Fin 5) : Finset σ :=
  Finset.univ.filter fun x => s x = j ∧ (u x).val = b x
private theorem mem_free {s : σ → Fin 5} {u : Cell b} {j : Fin 5} {x : σ} :
    x ∈ free s u j ↔ s x = j ∧ (u x).val = b x := by
  simp [free]
private noncomputable def offset (s : σ → Fin 5) (u : Cell b) : Grade :=
  Finsupp.weight (slotWeight s) (base u)
omit [Fintype σ] in
private theorem zero_off {S : Finset σ} {r : σ →₀ ℕ} (hs : r.support ⊆ S)
    {x : σ} (hx : x ∉ S) : r x = 0 :=
  Finsupp.notMem_support_iff.mp (fun hm => hx (hs hm))
private abbrev Choices [DecidableEq σ] (s : σ → Fin 5) (u : Cell b) (t : Grade) :=
  ∀ j : Fin 5, (free s u j).finsuppAntidiag (t j - offset s u j)
private noncomputable def toChoices [DecidableEq σ] (s : σ → Fin 5) (u : Cell b)
    (t : Grade) (a : cellSlice s u t) : Choices s u t := by
  let r := a.val - base u
  have hc := (clip_eq_iff u a.val).mp a.prop.1
  have hrt : r + base u = a.val := tsub_add_cancel_of_le hc.1
  have hw := congrArg (fun e : σ →₀ ℕ => Finsupp.weight (slotWeight s) e) hrt
  rw [map_add, a.prop.2] at hw
  intro j
  refine ⟨r.filter (fun x => s x = j), Finset.mem_finsuppAntidiag.mpr ⟨?_, ?_⟩⟩
  · have h := congrArg (fun g : Grade => g j) hw
    change Finsupp.weight (slotWeight s) r j + offset s u j = t j at h
    have hrj : Finsupp.weight (slotWeight s) r j = t j - offset s u j := by omega
    rw [← hrj, weight_apply_slot]
    calc
      _ = ∑ x ∈ free s u j, r x := by
        exact Finset.sum_congr rfl fun x hx =>
          Finsupp.filter_apply_pos _ _ (mem_free.mp hx).1
      _ = _ := Finset.sum_subset
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_free.mp hx).1⟩)
        (fun x hx hn => by
          have he : (u x).val ≠ b x := fun he =>
            hn (mem_free.mpr ⟨(Finset.mem_filter.mp hx).2, he⟩)
          have hlt : (u x).val < b x :=
            lt_of_le_of_ne (Nat.le_of_lt_succ (u x).isLt) he
          change (a.val - base u) x = 0
          rw [Finsupp.tsub_apply, hc.2 x hlt, tsub_self])
  · intro x hx
    rw [Finsupp.support_filter, Finset.mem_filter] at hx
    refine mem_free.mpr ⟨hx.2, ?_⟩
    by_contra he
    have hlt : (u x).val < b x := lt_of_le_of_ne (Nat.le_of_lt_succ (u x).isLt) he
    exact (Finsupp.mem_support_iff.mp hx.1) (by
      change (a.val - base u) x = 0
      rw [Finsupp.tsub_apply, hc.2 x hlt, tsub_self])
private noncomputable def fromChoices [DecidableEq σ] (s : σ → Fin 5) (u : Cell b)
    (t : Grade) (ht : ∀ j, offset s u j ≤ t j) (v : Choices s u t) : cellSlice s u t := by
  let r : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun x => (v (s x)).val x)
  have hv (j : Fin 5) := Finset.mem_finsuppAntidiag.mp (v j).prop
  refine ⟨base u + r, (clip_eq_iff u _).mpr ⟨le_add_right le_rfl, ?_⟩, ?_⟩
  · intro x hx
    have hr : r x = 0 := zero_off (hv (s x)).2 (fun h => hx.ne (mem_free.mp h).2)
    simp [hr]
  · rw [map_add]
    ext j
    change offset s u j + Finsupp.weight (slotWeight s) r j = t j
    rw [weight_apply_slot]
    have hs : (∑ x ∈ Finset.univ.filter (fun x => s x = j), r x) =
        ∑ x ∈ free s u j, (v j).val x := by
      calc
        _ = ∑ x ∈ Finset.univ.filter (fun x => s x = j), (v j).val x := by
          apply Finset.sum_congr rfl
          intro x hx
          change (v (s x)).val x = (v j).val x
          rw [(Finset.mem_filter.mp hx).2]
        _ = _ := (Finset.sum_subset
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_free.mp hx).1⟩)
          (fun _ _ h => zero_off (hv j).2 h)).symm
    rw [hs, (hv j).1]
    exact Nat.add_sub_of_le (ht j)
private noncomputable def cellEquiv [DecidableEq σ] (s : σ → Fin 5) (u : Cell b)
    (t : Grade) (ht : ∀ j, offset s u j ≤ t j) : cellSlice s u t ≃ Choices s u t where
  toFun := toChoices s u t
  invFun := fromChoices s u t ht
  left_inv a := by
    apply Subtype.ext
    ext x
    change base u x + (toChoices s u t a (s x)).val x = a.val x
    change base u x + ((a.val - base u).filter fun y => s y = s x) x = a.val x
    rw [Finsupp.filter_apply, ite_eq_left (rfl : s x = s x), Finsupp.tsub_apply]
    exact Nat.add_sub_of_le ((clip_eq_iff u a.val).mp a.prop.1 |>.1 x)
  right_inv v := by
    funext j
    apply Subtype.ext
    ext x
    let r : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun y => (v (s y)).val y)
    change ((base u + r - base u).filter fun y => s y = j) x = (v j).val x
    rw [add_comm (base u) r, add_tsub_cancel_right, Finsupp.filter_apply]
    split
    · rename_i hx
      change (v (s x)).val x = (v j).val x
      rw [hx]
    · rename_i hx
      exact (zero_off (Finset.mem_finsuppAntidiag.mp (v j).prop).2
        (fun h => hx (mem_free.mp h).1)).symm
private theorem cellSlice_ncard (s : σ → Fin 5) (u : Cell b) (t : Grade)
    (ht : ∀ j, offset s u j ≤ t j) :
    (cellSlice s u t).ncard = ∏ j, (free s u j).card.multichoose (t j - offset s u j) := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (cellEquiv s u t ht),
    Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_multichoose]
noncomputable def cellForm (s : σ → Fin 5) (u : Cell b) : Form :=
  ∏ j : Fin 5, if (free s u j).card = 0 then 0
    else slotForm j ((free s u j).card - 1) (offset s u j)
theorem cellForm_top (s : σ → Fin 5) (u : Cell b) : TopNonnegative (cellForm s u) := by
  apply top_product
  intro j
  split
  · simp [TopNonnegative]
  · exact slotForm_top _ _ _
private theorem offset_le (s : σ → Fin 5) (u : Cell b) (j : Fin 5) :
    offset s u j ≤ b.degree := by
  rw [offset, weight_apply_slot, Finsupp.degree_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_ |>.trans ?_
  · exact fun _ _ _ => Nat.zero_le _
  · exact Finset.sum_le_sum fun x _ => Nat.le_of_lt_succ (u x).isLt
theorem cellForm_eval (s : σ → Fin 5) (u : Cell b) (t : Grade)
    (ht : ∀ j, b.degree < t j) :
    eval (fun j => (t j : ℚ)) (cellForm s u) = ((cellSlice s u t).ncard : ℚ) := by
  have ho (j : Fin 5) : offset s u j < t j := (offset_le s u j).trans_lt (ht j)
  rw [cellSlice_ncard s u t (fun j => (ho j).le), Nat.cast_prod, cellForm, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hk : (free s u j).card with
  | zero =>
    have hh : t j - offset s u j = (t j - offset s u j - 1) + 1 := by
      have := ho j
      omega
    rw [ite_eq_left rfl, map_zero, hh, Nat.multichoose_zero_succ, Nat.cast_zero]
  | succ d =>
    have hh := ho j
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, slotForm_eval _ _ _ _ (by omega),
      Nat.multichoose_eq]
    congr 1
    rw [show d.succ + (t j - offset s u j) - 1 = t j + d - offset s u j by omega]
    exact Nat.choose_symm_of_eq_add (by omega : t j + d - offset s u j =
      d + (t j - offset s u j))
end
end K1_13_6_2_4_1_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1
noncomputable section
open K1_13_6 K1_13_6_2 K1_13_6_2_4 MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
def c1 : Prop :=
  ∀ (σ : Type) [Finite σ] (s : σ → Fin 5) (A C : Finset (σ →₀ ℕ)),
    outside C ⊆ outside A → ∃ p q : Form,
      Represents p (fun t => sliceCount s A t) ∧
      Represents q (fun t => sliceCount s C t) ∧ TopNonnegative (p - q)
end
end K1_13_6_2_4_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1_2
noncomputable section
open K1_13_6 K1_13_6_2 K1_13_6_2_4 K1_13_6_2_4_1 MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.weightedGradedAlgebra
private theorem monomial_preimage {S : Set Exponent} {n : ℕ} {m : Exponent} (hm : m ∈ n • S) :
    ∃ a : MvPolynomial S GeoField, a.totalDegree ≤ n ∧
      monomialMap GeoField S a = monomial m 1 := by
  induction n generalizing m with
  | zero =>
      rw [zero_smul, Set.mem_zero] at hm
      subst m
      exact ⟨1, by simp, by simp⟩
  | succ n ih =>
      rw [succ_nsmul] at hm
      obtain ⟨b, hb, c, hc, rfl⟩ := hm
      obtain ⟨a, ha, hφ⟩ := ih hb
      refine ⟨a * MvPolynomial.X ⟨c, hc⟩, (totalDegree_mul _ _).trans ?_, ?_⟩
      · simpa only [totalDegree_X] using Nat.add_le_add_right ha 1
      · rw [map_mul, hφ, monomialMap_X, monomial_mul_monomial, one_mul]
theorem affine_image (S : Set Exponent) (h0 : 0 ∈ S) (n : ℕ) :
    (restrictTotalDegree S GeoField n).map (monomialMap GeoField S).toLinearMap =
      restrictSupport GeoField (n • S) := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact monomialMap_mem_restrictSupport_nsmul h0 ((mem_restrictTotalDegree S n a).mp ha)
  · rw [restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨a, ha, hφ⟩ := monomial_preimage hm
    exact ⟨a, (mem_restrictTotalDegree S n a).mpr ha, hφ⟩
theorem quotient_image_finrank {A : Type*} [CommRing A] [Algebra GeoField A]
    (V : Submodule GeoField A) (I : Ideal A) (P : Ideal GeoJets5) (φ : A →ₐ[GeoField] GeoJets5)
    (hle : I ≤ P.comap φ) (hker : ∀ a ∈ V, φ a ∈ P → a ∈ I) :
    Module.finrank GeoField (V.map (Ideal.Quotient.mkₐ GeoField I).toLinearMap) =
      Module.finrank GeoField ((V.map φ.toLinearMap).map
        (Ideal.Quotient.mkₐ GeoField P).toLinearMap) := by
  let W := V.map (Ideal.Quotient.mkₐ GeoField I).toLinearMap
  let f := Ideal.quotientMapₐ P φ hle
  have hinj : Function.Injective (f.toLinearMap.domRestrict W) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x, hx⟩ hx0
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
    change Ideal.Quotient.mk P (φ a) = 0 at hx0
    apply Subtype.ext
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker a ha (Ideal.Quotient.eq_zero_iff_mem.mp hx0))
  have hmap : W.map f.toLinearMap =
      (V.map φ.toLinearMap).map (Ideal.Quotient.mkₐ GeoField P).toLinearMap := by
    simp only [W, ← Submodule.map_comp, ← AlgHom.comp_toLinearMap, f,
      Ideal.quotient_map_comp_mkₐ]
  rw [← hmap, ← LinearMap.range_domRestrict W f.toLinearMap]
  exact (LinearEquiv.ofInjective _ hinj).finrank_eq
end
end K1_13_6_2_4_1_2
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1_1
open K1_13_6_2_4_1 MvPolynomial
open scoped BigOperators
private theorem represents_cell_sum {σ : Type} [Fintype σ] (s : σ → Fin 5)
    (b : σ →₀ ℕ) (A : Finset (σ →₀ ℕ)) (hA : ∀ a ∈ A, a ≤ b) :
    Represents (∑ u ∈ cells (b := b) A, cellForm s u) (fun t => sliceCount s A t) := by
  refine ⟨b.degree + 1, fun t ht => ?_⟩
  change eval (fun j => (t j : ℚ)) (∑ u ∈ cells (b := b) A, cellForm s u) =
    (sliceCount s A t : ℚ)
  rw [map_sum, sliceCount_eq_sum s b A hA, Nat.cast_sum]
  exact Finset.sum_congr rfl fun u _ => cellForm_eval s u t (fun j => Nat.lt_of_succ_le (ht j))
theorem proof : K1_13_6_2_4_1.c1 := by
  classical
  intro σ _ s A C h
  let _ := Fintype.ofFinite σ
  let b := (A ∪ C).sup id
  let U := cells (b := b) A
  let V := cells (b := b) C
  refine ⟨∑ u ∈ U, cellForm s u, ∑ u ∈ V, cellForm s u, ?_, ?_, ?_⟩
  · exact represents_cell_sum s b A (fun _ ha => Finset.le_sup (f := id) (Finset.mem_union_left C ha))
  · exact represents_cell_sum s b C (fun _ hc => Finset.le_sup (f := id) (Finset.mem_union_right A hc))
  · rw [← Finset.sum_sdiff (cells_mono (b := b) h) (f := cellForm s), add_sub_cancel_right]
    exact top_sum _ _ (fun u _ => cellForm_top s u)
end K1_13_6_2_4_1_1
end
end UnitLegacyPart157
