import ProximityPrize.SubmissionLower.PolyLoc68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
section
namespace K1_13_6_1_4_2_1_1_2
noncomputable section
open MvPolynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private theorem linear_cancel {R β : Type*} [CommRing R] (s : Finset β)
    (w : β → R) (b : β) (hb : b ∈ s) (hu : IsUnit (w b)) (p : MvPolynomial β R)
    (hp : p * (∑ j ∈ s, C (w j) * MvPolynomial.X j) = 0) : p = 0 := by
  classical
  let e := (renameEquiv R (Equiv.optionSubtypeNe b).symm).trans
    (optionEquivLeft R {j // j ≠ b})
  have hc (r : R) : e (C r) = Polynomial.C (C r) := by
    simp [e, renameEquiv_apply, optionEquivLeft_C]
  have hx (j : β) : (e (MvPolynomial.X j)).coeff 1 = if j = b then 1 else 0 := by
    by_cases hj : j = b
    · subst j
      simp [e, renameEquiv_apply, optionEquivLeft_X_none]
    · simp [e, renameEquiv_apply, Equiv.optionSubtypeNe_symm_of_ne hj,
        optionEquivLeft_X_some, hj]
  have hcoef : (e (∑ j ∈ s, C (w j) * MvPolynomial.X j)).coeff 1 = C (w b) := by
    simp only [map_sum, map_mul, Polynomial.finsetSum_coeff, hc, Polynomial.coeff_C_mul, hx]
    rw [Finset.sum_eq_single_of_mem b hb]
    · simp
    · intro j _ hj
      simp [hj]
  have hregular : e (∑ j ∈ s, C (w j) * MvPolynomial.X j) ∈
      (Polynomial (MvPolynomial {j // j ≠ b} R))⁰ :=
    Polynomial.mem_nonzeroDivisors_of_coeff_mem 1
      (hcoef ▸ (hu.map (C (σ := {j // j ≠ b}))).mem_nonZeroDivisors)
  apply e.injective
  rw [map_zero, ← mul_right_mem_nonZeroDivisors_eq_zero_iff hregular, ← map_mul, hp, map_zero]
private theorem cancel_over_unit {R α β : Type*} [CommRing R] (l : MvPolynomial α R)
    (s : Finset β) (w : β → R) (b : β) (hb : b ∈ s) (hu : IsUnit (w b))
    (p : MvPolynomial β (MvPolynomial α R))
    (hp : p * (∑ j ∈ s, C (C (w j)) * MvPolynomial.X j) ∈ Ideal.span {C l}) :
    p ∈ Ideal.span {C l} := by
  let I : Ideal (MvPolynomial α R) := Ideal.span {l}
  let q := Ideal.Quotient.mk I
  have hk : RingHom.ker (MvPolynomial.map (σ := β) q) = Ideal.span {C l} := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton]
  have hmul := RingHom.mem_ker.mp (hk.symm ▸ hp)
  rw [map_mul, map_sum] at hmul
  simp only [map_mul, MvPolynomial.map_C, MvPolynomial.map_X] at hmul
  rw [← hk, RingHom.mem_ker]
  exact linear_cancel s (fun j => q (C (w j))) b hb ((hu.map C).map q) _ hmul
theorem cancel_chart {R α β : Type*} [CommRing R] (l : MvPolynomial α R)
    (s : Finset β) (w : β → R) (b : β) (hb : b ∈ s) (a : R)
    (p : MvPolynomial β (MvPolynomial α R))
    (hp : p * (∑ j ∈ s, C (C (w j)) * MvPolynomial.X j) ∈ Ideal.span {C l}) :
    ∃ n : ℕ, (C (C (a * w b))) ^ n * p ∈ Ideal.span {C l} := by
  let z := a * w b
  let T := Localization.Away z
  let q := algebraMap R T
  let B := MvPolynomial β (MvPolynomial α T)
  let M := ((Submonoid.powers z).map (C (σ := α))).map (C (σ := β))
  let g := algebraMap (MvPolynomial β (MvPolynomial α R)) B
  have hloc : IsLocalization M B := MvPolynomial.isLocalization _ _
  have hu : IsUnit (q (w b)) := by
    have hz : IsUnit (q z) := IsLocalization.map_units T ⟨z, Submonoid.mem_powers _⟩
    change IsUnit (q (a * w b)) at hz
    rw [map_mul] at hz
    exact isUnit_of_mul_isUnit_right hz
  have hmap : (Ideal.span {C l}).map g = Ideal.span {C (MvPolynomial.map q l)} := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {MvPolynomial.map (MvPolynomial.map q) (C l)} = _
    rw [MvPolynomial.map_C]
  have hmem := Ideal.mem_map_of_mem g hp
  rw [hmap, map_mul] at hmem
  change g p * MvPolynomial.map (MvPolynomial.map q) (∑ j ∈ s, C (C (w j)) * MvPolynomial.X j) ∈ _ at hmem
  simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X] at hmem
  have h := cancel_over_unit (MvPolynomial.map q l) s (q ∘ w) b hb hu (g p) hmem
  rw [← hmap] at h
  obtain ⟨d, hd, hdp⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M B
    (Ideal.span {C l}) p).mp h
  obtain ⟨e, he, rfl⟩ := Submonoid.mem_map.mp hd
  obtain ⟨f, hf, rfl⟩ := Submonoid.mem_map.mp he
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hf
  exact ⟨n, by simpa only [map_pow] using hdp⟩
theorem cancel_localization {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (I : Ideal A) (z r : A)
    (h : ∀ p : A, p * r ∈ I → ∃ n : ℕ, z ^ n * p ∈ I)
    (q : B) (hq : q * algebraMap A B r ∈ I.map (algebraMap A B)) :
    ∃ n : ℕ, (algebraMap A B z) ^ n * q ∈ I.map (algebraMap A B) := by
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj M q
  have hp : algebraMap A B (p * r) ∈ I.map (algebraMap A B) := by
    rw [map_mul, ← hs]
    have hmul : algebraMap A B s * (q * algebraMap A B r) ∈ I.map (algebraMap A B) :=
      Ideal.mul_mem_left _ _ hq
    convert hmul using 1
    ac_rfl
  obtain ⟨d, hd, hdp⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M B I _).mp hp
  rw [← mul_assoc] at hdp
  obtain ⟨n, hn⟩ := h (d * p) hdp
  refine ⟨n, ?_⟩
  have he := Ideal.mem_map_of_mem (algebraMap A B) hn
  rw [map_mul, map_pow, map_mul, ← hs] at he
  have hu := (IsLocalization.map_units B ⟨d, hd⟩).mul (IsLocalization.map_units B s)
  have he' : (algebraMap A B d * algebraMap A B s) * ((algebraMap A B z) ^ n * q) ∈
      I.map (algebraMap A B) := by
    convert he using 1
    ac_rfl
  exact (Ideal.unit_mul_mem_iff_mem _ hu).mp he'
end
end K1_13_6_1_4_2_1_1_2
end
