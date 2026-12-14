import ProximityPrize.SubmissionLower.SmoothBasic68
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Jets68
set_option Elab.async false
section
namespace K1_13_7_4_2_2
noncomputable section
open IsLocalRing KaehlerDifferential MvPolynomial
open scoped TensorProduct
variable {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
private theorem firstOrder [Algebra.FormallySmooth k R]
    [Algebra.FormallySmooth k (ResidueField R)] {n : ℕ}
    (b : Module.Basis (Fin n) (ResidueField R) (CotangentSpace R)) :
    ∃ (f : R →ₐ[k] Jets (ResidueField R) n 2),
      (∀ r, constant (ResidueField R) n 2 (by decide) (f r) = residue R r) ∧
      ∀ i, ∃ x ∈ maximalIdeal R, f x = jet (ResidueField R) n 2 (MvPolynomial.X i) := by
  let K := ResidueField R
  let S := Jets K n 2
  let J := aug K n 2
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k)
    (P := R) (A := K) residue_surjective).mp inferInstance
  have hk : RingHom.ker (algebraMap R K) = maximalIdeal R := by
    rw [ResidueField.algebraMap_eq, ker_residue]
  let e : (RingHom.ker (algebraMap R K)).Cotangent ≃ₗ[R] CotangentSpace R :=
    Ideal.Cotangent.equivOfEq _ _ hk
  let τ : Ω[R⁄k] →ₗ[R] K ⊗[R] Ω[R⁄k] := TensorProduct.mk R K _ 1
  let D₀ : Derivation k R (CotangentSpace R) :=
    (e.toLinearMap.comp (l.comp τ)).compDer (D k R)
  let v (i : Fin n) : J := ⟨jet K n 2 (MvPolynomial.X i), X_mem_aug K n 2 i⟩
  let L : CotangentSpace R →ₗ[K] J := b.constr K v
  let δ : Derivation k R J := (L.restrictScalars R).compDer D₀
  let f := liftOfDerivationToSquareZero J (aug_pow_self K n 2) δ
  refine ⟨f, ?_, ?_⟩
  · intro r
    rw [liftOfDerivationToSquareZero_apply, map_add]
    have hδ : (δ r : S) ∈ RingHom.ker (constant K n 2 (by decide)) := by
      rw [ker_constant]
      exact (δ r).2
    rw [RingHom.mem_ker.mp hδ, zero_add]
    exact constant_algebraMap K n 2 (by decide) (residue R r)
  · intro i
    obtain ⟨x, hx⟩ := (maximalIdeal R).toCotangent_surjective (b i)
    let x' : RingHom.ker (algebraMap R K) := ⟨x, by
      rw [ResidueField.algebraMap_eq, ker_residue]
      exact x.2⟩
    have hD : D₀ (x : R) = b i := by
      change e (l (1 ⊗ₜ[R] D k R (x : R))) = b i
      rw [← kerCotangentToTensor_toCotangent k R K x']
      have h := DFunLike.congr_fun hl ((RingHom.ker (algebraMap R K)).toCotangent x')
      change l (kerCotangentToTensor k R K _) = _ at h
      rw [h, LinearMap.id_apply]
      dsimp only [e]
      rw [Ideal.Cotangent.equivOfEq_toCotangent]
      exact hx
    refine ⟨x, x.2, ?_⟩
    rw [liftOfDerivationToSquareZero_apply]
    change (L (D₀ (x : R)) : S) + algebraMap K S (residue R x) = _
    dsimp only [L]
    rw [hD, Module.Basis.constr_basis, (residue_eq_zero_iff _).mpr x.2, map_zero, add_zero]
private theorem le_of_le_sup_sq {S : Type*} [CommRing S] (J I : Ideal S) (t : ℕ)
    (hJ : J ^ t = ⊥) (h : J ≤ I ⊔ J ^ 2) : J ≤ I := by
  have step (s : ℕ) : J ^ (s + 1) ≤ I ⊔ J ^ (s + 1 + 1) := by
    calc
      J ^ (s + 1) = J * J ^ s := pow_succ' _ _
      _ ≤ (I ⊔ J ^ 2) * J ^ s := Ideal.mul_mono_left h
      _ ≤ I ⊔ J ^ (s + 1 + 1) := by
        rw [Ideal.sup_mul, ← pow_add, show 2 + s = s + 1 + 1 by omega]
        exact sup_le_sup (Ideal.mul_le_left) le_rfl
  have all (s : ℕ) : J ≤ I ⊔ J ^ s := by
    induction s with
    | zero => simp
    | succ s ih =>
      cases s with
      | zero => simpa only [Nat.zero_add, pow_one] using (le_sup_right : J ≤ I ⊔ J)
      | succ s => exact ih.trans (sup_le le_sup_left (step s))
  simpa [hJ] using all t
omit [IsLocalRing R] in
private theorem surj_of_augmentation {S K : Type*} [CommRing S] [CommRing K]
    (f : R →+* S) (a : S →+* K) (I : Ideal R) (J : Ideal S) (t : ℕ)
    (hJ : J ^ t = ⊥) (hmap : I.map f = J)
    (ha : RingHom.ker a = J) (hs : Function.Surjective (a.comp f)) :
    Function.Surjective f := by
  let : Algebra R S := f.toAlgebra
  let A : Submodule R S := LinearMap.range (Algebra.linearMap R S)
  have htop : A ⊔ I • (⊤ : Submodule R S) = ⊤ := by
    rw [Ideal.smul_top_eq_map, show algebraMap R S = f from rfl, hmap]
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨x, hx⟩ := hs (a y)
    refine Submodule.mem_sup.mpr ⟨f x, ⟨x, rfl⟩, y - f x, ?_, by ring⟩
    rw [Submodule.restrictScalars_mem, ← ha, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr hx.symm
  have hs' (s : ℕ) : A ⊔ I ^ s • (⊤ : Submodule R S) = ⊤ := by
    induction s with
    | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul, sup_top_eq]
    | succ s ih =>
      calc
        A ⊔ I ^ (s + 1) • (⊤ : Submodule R S)
            = A ⊔ I • (I ^ s • (⊤ : Submodule R S)) := by rw [pow_succ', mul_smul]
        _ = A ⊔ I • (A ⊔ I ^ s • (⊤ : Submodule R S)) := by
          rw [Submodule.smul_sup, ← sup_assoc, sup_eq_left.mpr (Submodule.smul_le_right : I • A ≤ A)]
        _ = ⊤ := by rw [ih, htop]
  have hzero : I ^ t • (⊤ : Submodule R S) = ⊥ := by
    rw [Ideal.smul_top_eq_map, show algebraMap R S = f from rfl, Ideal.map_pow, hmap, hJ]
    rfl
  have hA := hs' t
  rw [hzero, sup_bot_eq] at hA
  exact LinearMap.range_eq_top.mp hA
theorem exists_jet_surjection [Algebra.FormallySmooth k R]
    [Algebra.FormallySmooth k (ResidueField R)] {n t : ℕ} (ht : 2 ≤ t)
    (b : Module.Basis (Fin n) (ResidueField R) (CotangentSpace R)) :
    ∃ f : (R ⧸ maximalIdeal R ^ t) →+* Jets (ResidueField R) n t,
      Function.Surjective f := by
  let K := ResidueField R
  let S := Jets K n t
  let J := aug K n t
  let a : S →+* K := constant K n t (by omega)
  let π : S →ₐ[k] Jets K n 2 :=
    Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right ht)
  have hπ : RingHom.ker π = J ^ 2 := by
    change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right ht :
      Vars K n ^ t ≤ Vars K n ^ 2)) = J ^ 2
    rw [Ideal.Quotient.factor_ker, Ideal.map_pow]
  have hnil : IsNilpotent (RingHom.ker π) := by
    rw [hπ]
    refine ⟨t, ?_⟩
    change (J ^ 2) ^ t = (⊥ : Ideal S)
    rw [← pow_mul, mul_comm 2 t, pow_mul, show J ^ t = ⊥ from aug_pow_self K n t]
    exact Ideal.bot_pow (by decide)
  have hs : Function.Surjective π :=
    Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right ht)
  obtain ⟨f₂, hconst, hx⟩ := firstOrder (k := k) b
  let f := Algebra.FormallySmooth.liftOfSurjective f₂ π hs hnil
  have hf (r : R) : π (f r) = f₂ r :=
    Algebra.FormallySmooth.liftOfSurjective_apply f₂ π hs hnil r
  have hconst' (r : R) : a (f r) = residue R r := by
    have ha (y : S) : a y = constant K n 2 (by decide) (π y) := by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      rfl
    rw [ha, hf, hconst]
  have hker : RingHom.ker a = J := ker_constant K n t _
  have hm : (maximalIdeal R).map f.toRingHom ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    rw [Ideal.mem_comap, ← hker, RingHom.mem_ker]
    change a (f r) = 0
    rw [hconst']
    exact (residue_eq_zero_iff _).mpr hr
  have hmap : (maximalIdeal R).map f.toRingHom = J := by
    refine le_antisymm hm (le_of_le_sup_sq J _ t (aug_pow_self K n t) ?_)
    refine ((aug_eq_span K n t).le).trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, hx₁, hx₂⟩ := hx i
    refine Submodule.mem_sup.mpr ⟨f x, Ideal.mem_map_of_mem _ hx₁, jet K n t (MvPolynomial.X i) - f x, ?_,
      by ring⟩
    change _ ∈ J ^ 2
    rw [← hπ, RingHom.mem_ker, map_sub, sub_eq_zero, hf, hx₂]
    rfl
  have hsurj := surj_of_augmentation f.toRingHom a _ J t (aug_pow_self K n t)
    hmap hker (fun c => by
      obtain ⟨r, hr⟩ := residue_surjective (R := R) c
      exact ⟨r, (hconst' r).trans hr⟩)
  have hkill : maximalIdeal R ^ t ≤ RingHom.ker f.toRingHom := by
    rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, hmap]
    exact aug_pow_self K n t
  exact ⟨Ideal.Quotient.lift _ f.toRingHom hkill,
    hsurj.of_comp (g := Ideal.Quotient.mk _)⟩
end
end K1_13_7_4_2_2
end
