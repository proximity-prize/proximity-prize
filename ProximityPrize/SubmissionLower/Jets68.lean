import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Vars68
set_option Elab.async false
section
namespace K1_13_7_4_2_2
noncomputable section
open MvPolynomial
abbrev Vars (K : Type*) [CommRing K] (n : ℕ) := idealOfVars (Fin n) K
abbrev Jets (K : Type*) [CommRing K] (n t : ℕ) :=
  MvPolynomial (Fin n) K ⧸ Vars K n ^ t
abbrev jet (K : Type*) [CommRing K] (n t : ℕ) :
    MvPolynomial (Fin n) K →+* Jets K n t := Ideal.Quotient.mk _
abbrev aug (K : Type*) [CommRing K] (n t : ℕ) : Ideal (Jets K n t) :=
  (Vars K n).map (jet K n t)
theorem aug_pow_self (K : Type*) [CommRing K] (n t : ℕ) :
    aug K n t ^ t = ⊥ := by
  rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
theorem aug_eq_span (K : Type*) [CommRing K] (n t : ℕ) :
    aug K n t = Ideal.span (Set.range fun i => jet K n t (MvPolynomial.X i)) := by
  change (Ideal.span (Set.range MvPolynomial.X)).map (jet K n t) = _
  rw [Ideal.map_span, ← Set.range_comp]
  rfl
theorem X_mem_aug (K : Type*) [CommRing K] (n t : ℕ) (i : Fin n) :
    jet K n t (MvPolynomial.X i) ∈ aug K n t :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
theorem ker_constantCoeff (K : Type*) [CommRing K] (n : ℕ) :
    RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K) = Vars K n := by
  ext p
  rw [RingHom.mem_ker, ← pow_one (Vars K n), mem_pow_idealOfVars_iff']
  change p.coeff 0 = 0 ↔ _
  constructor
  · intro h d hd
    obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    exact h
  · intro h
    exact h 0 (by simp)
abbrev constant (K : Type*) [CommRing K] (n t : ℕ) (ht : 0 < t) :
    Jets K n t →+* K :=
  Ideal.Quotient.lift _ constantCoeff <| by
    change Vars K n ^ t ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K)
    rw [ker_constantCoeff]
    exact Ideal.pow_le_self ht.ne'
@[simp] theorem constant_jet (K : Type*) [CommRing K] (n t : ℕ) (ht : 0 < t)
    (p : MvPolynomial (Fin n) K) : constant K n t ht (jet K n t p) = constantCoeff p := rfl
theorem ker_constant (K : Type*) [CommRing K] (n t : ℕ) (ht : 0 < t) :
    RingHom.ker (constant K n t ht) = aug K n t := by
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, constant_jet, ← RingHom.mem_ker, ker_constantCoeff]
  change p ∈ Vars K n ↔ p ∈ (aug K n t).comap (jet K n t)
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  change p ∈ Vars K n ↔ p ∈ Vars K n ⊔ RingHom.ker (jet K n t)
  rw [Ideal.mk_ker, sup_eq_left.mpr (Ideal.pow_le_self ht.ne')]
@[simp] theorem constant_algebraMap (K : Type*) [CommRing K] (n t : ℕ) (ht : 0 < t)
    (c : K) : constant K n t ht (algebraMap K (Jets K n t) c) = c := by
  change constant K n t ht (jet K n t (C c)) = c
  simp
theorem constant_surjective (K : Type*) [CommRing K] (n t : ℕ) (ht : 0 < t) :
    Function.Surjective (constant K n t ht) := fun c =>
  ⟨algebraMap K (Jets K n t) c, constant_algebraMap K n t ht c⟩
end
end K1_13_7_4_2_2
end
