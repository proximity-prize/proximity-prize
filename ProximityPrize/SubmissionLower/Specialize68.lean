import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Radical68
set_option Elab.async false
section
namespace K1_13_7_2_1_2
noncomputable section
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial
private theorem monic_dvd_derivative_mul_of_dvd_pow {A : Type*} [CommRing A] [IsReduced A]
    {F g : (Polynomial A)} (hF : F.Monic) {n : ℕ} (h : F ∣ g ^ n) :
    F ∣ F.derivative * g := by
  classical
  apply (modByMonic_eq_zero_iff_dvd hF).mp
  ext i
  rw [coeff_zero]
  apply (nilpotent_iff_mem_prime.mpr ?_).eq_zero
  intro P hP
  let : P.IsPrime := hP
  let L := FractionRing (A ⧸ P)
  let ρ : A →+* L := (algebraMap (A ⧸ P) L).comp (Ideal.Quotient.mk P)
  have hFL : (F.map ρ).Monic := hF.map ρ
  have hd : F.map ρ ∣ (g.map ρ) ^ n := by
    simpa only [map_pow, coe_mapRingHom] using map_dvd (Polynomial.mapRingHom ρ) h
  have hr : radical (F.map ρ) ∣ g.map ρ :=
    (exists_dvd_pow_iff_radical_dvd hFL.ne_zero).mp ⟨n, hd⟩
  have hL : F.map ρ ∣ (F.map ρ).derivative * g.map ρ := by
    calc
      F.map ρ = EuclideanDomain.divRadical (F.map ρ) * radical (F.map ρ) :=
        EuclideanDomain.divRadical_mul_radical.symm
      _ ∣ (F.map ρ).derivative * g.map ρ := mul_dvd_mul (divRadical_dvd_derivative _) hr
  have hm : ((F.derivative * g) %ₘ F).map ρ = 0 := by
    rw [map_modByMonic ρ hF, Polynomial.map_mul, ← derivative_map]
    exact (modByMonic_eq_zero_iff_dvd hFL).mpr hL
  have hc := congrArg (fun p : (Polynomial L) => p.coeff i) hm
  rw [coeff_map, coeff_zero] at hc
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (IsFractionRing.injective (A ⧸ P) L (by simpa [ρ] using hc))
attribute [local instance] Polynomial.algebra
theorem clear_monic_cut {A : Type*} [CommRing A] (F g : (Polynomial A)) {q : A}
    (hq : (Ideal.span ({q} : Set A)).IsRadical) {n : ℕ}
    (hn : g ^ n ∈ Ideal.span {F, Polynomial.C q}) :
    ∃ k : ℕ, Polynomial.C F.leadingCoeff ^ k * (F.derivative * g) ∈
      Ideal.span {F, Polynomial.C q} := by
  let I : Ideal A := Ideal.span {q}
  let J : Ideal (Polynomial A) := Ideal.span {F, Polynomial.C q}
  let B := A ⧸ I
  let a : B := Ideal.Quotient.mk I F.leadingCoeff
  let D := Localization.Away a
  let π : (Polynomial A) →+* (Polynomial B) := Polynomial.mapRingHom (Ideal.Quotient.mk I)
  let j : (Polynomial B) →+* (Polynomial D) := algebraMap (Polynomial B) (Polynomial D)
  let φ : A →+* D := (algebraMap B D).comp (Ideal.Quotient.mk I)
  let : IsLocalization ((Submonoid.powers a).map (Polynomial.C : B →+* (Polynomial B))) (Polynomial D) :=
    Polynomial.isLocalization (Submonoid.powers a) D
  have : IsReduced D := by
    have hB : (⊥ : Ideal B).radical = ⊥ :=
      nilradical_eq_bot_iff.mpr ((Ideal.isRadical_iff_quotient_reduced I).mp hq)
    have hD := IsLocalization.map_radical (Submonoid.powers a) D (⊥ : Ideal B)
    rw [hB, Ideal.map_bot] at hD
    exact nilradical_eq_bot_iff.mp hD.symm
  have hπ : Function.Surjective π :=
    Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π = Ideal.span {Polynomial.C q} := by
    change RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk I)) = _
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
    simp [I, Ideal.map_span]
  have hπq : π (Polynomial.C q) = 0 := by
    change (Polynomial.C q).map (Ideal.Quotient.mk I) = 0
    rw [Polynomial.map_C, Ideal.Quotient.mk_singleton_self, Polynomial.C_0]
  have hJπ : J.map π = Ideal.span {π F} := by
    change (Ideal.span {F, Polynomial.C q}).map π = _
    rw [Ideal.span_insert, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton, hπq, Ideal.span_singleton_zero, sup_bot_eq]
  have hj (x : (Polynomial A)) : j (π x) = x.map φ := by
    change (x.map (Ideal.Quotient.mk I)).map (algebraMap B D) = _
    rw [Polynomial.map_map]
  have hu : IsUnit (φ F.leadingCoeff) :=
    IsLocalization.Away.algebraMap_isUnit a
  have hlead : (F.map φ).leadingCoeff = φ F.leadingCoeff := by
    rcases subsingleton_or_nontrivial D with hD | hD
    · exact Subsingleton.elim _ _
    · exact leadingCoeff_map_of_leadingCoeff_ne_zero _ hu.ne_zero
  have hinv : φ F.leadingCoeff * (↑(hu.unit⁻¹) : D) = 1 := by
    calc
      _ = (↑hu.unit : D) * (↑(hu.unit⁻¹) : D) :=
        congrArg (fun c : D => c * (↑(hu.unit⁻¹) : D)) hu.unit_spec.symm
      _ = 1 := Units.mul_inv _
  let G : (Polynomial D) := F.map φ * Polynomial.C (↑(hu.unit⁻¹) : D)
  have hG : G.Monic := by
    apply monic_mul_C_of_leadingCoeff_mul_eq_one
    exact hlead.symm ▸ hinv
  have hscale : G * Polynomial.C (φ F.leadingCoeff) = F.map φ := by
    dsimp only [G]
    rw [mul_assoc, ← map_mul, mul_comm (↑(hu.unit⁻¹) : D), hinv, map_one, mul_one]
  have hnπ : π F ∣ (π g) ^ n := by
    have h := Ideal.mem_map_of_mem π (show g ^ n ∈ J from hn)
    rwa [hJπ, Ideal.mem_span_singleton, map_pow] at h
  have hnD : F.map φ ∣ (g.map φ) ^ n := by
    have h := map_dvd j hnπ
    rwa [map_pow, hj, hj] at h
  have hd := monic_dvd_derivative_mul_of_dvd_pow hG
    ((show G ∣ F.map φ from ⟨_, hscale.symm⟩).trans hnD)
  have hderiv : G.derivative * Polynomial.C (φ F.leadingCoeff) =
      (F.map φ).derivative := by
    simpa only [derivative_mul, derivative_C, mul_zero, add_zero]
      using congrArg derivative hscale
  have hdD : F.map φ ∣ (F.derivative * g).map φ := by
    obtain ⟨d, hd⟩ := hd
    refine ⟨d, ?_⟩
    rw [Polynomial.map_mul, ← derivative_map, ← hderiv, mul_right_comm, hd, mul_right_comm, hscale]
  have hmem : j (π (F.derivative * g)) ∈ (Ideal.span {π F}).map j := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, hj, hj]
    exact hdD
  obtain ⟨m, hm, hmJ⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((Submonoid.powers a).map (Polynomial.C : B →+* (Polynomial B))) (Polynomial D) _ _).mp hmem
  obtain ⟨b, hb, rfl⟩ := hm
  obtain ⟨k, rfl⟩ := hb
  refine ⟨k, ?_⟩
  have hkerle : RingHom.ker π ≤ J := by
    rw [hker, Ideal.span_singleton_le_iff_mem]
    apply Ideal.subset_span
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hcomap : (J.map π).comap π = J := by
    rw [Ideal.comap_map_of_surjective π hπ, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hkerle]
  rw [← show J = Ideal.span {F, Polynomial.C q} from rfl, ← hcomap, Ideal.mem_comap, hJπ]
  simpa only [map_mul, map_pow, π, coe_mapRingHom, Polynomial.map_C, a] using hmJ
end
end K1_13_7_2_1_2
end
