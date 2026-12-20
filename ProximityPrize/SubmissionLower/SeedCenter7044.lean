import ProximityPrize.SubmissionLower.SeedIndex7044
import Mathlib.RingTheory.LocalRing.ResidueField.Polynomial

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Seed

open Polynomial Finset
noncomputable section


/-- A valuation centered at a given prime, in any ambient field whose
kernel is contained in that prime. -/
lemma centered {R E : Type*} [CommRing R] [Field E] (φ : R →+* E)
    {D : Ideal R} (hd : D.IsPrime) (hker : RingHom.ker φ ≤ D) :
    ∃ V : ValuationSubring E, (∀ x : R, V.valuation (φ x) ≤ 1) ∧
    (∀ x : R, V.valuation (φ x) = 1 ↔ x ∉ D) := by
  let := hd
  let A := Localization.AtPrime D
  have hu : ∀ d : D.primeCompl, IsUnit (φ d) := fun d =>
    isUnit_iff_ne_zero.mpr (fun h => d.2 (hker (RingHom.mem_ker.mpr h)))
  let ρ : A →+* E := IsLocalization.lift hu
  obtain ⟨V,hi,hl⟩ := IsLocalRing.exists_factor_valuationRing ρ
  let σ := ρ.codRestrict V.toSubring hi
  have he : ∀ r : R, ((σ (algebraMap R A r) : V) : E) = φ r :=
    fun r => IsLocalization.lift_eq hu r
  refine ⟨V,fun r => ?_,fun r => ?_⟩
  · rw [← he]; exact V.valuation_le_one _
  · rw [← he,← V.valuation_eq_one_iff]
    exact (isUnit_map_iff σ _).trans (IsLocalization.AtPrime.isUnit_to_map_iff A D r)

variable {R K E : Type*} [CommRing R] [Field K] [Field E]

def translate (η : K[X] →+* E) : K[X] →+* E[X] :=
  (taylorAlgHom (η X)).toRingHom.comp (mapRingHom (η.comp C))

lemma translate_coeff (η : K[X] →+* E) (f : K[X]) (n : ℕ) :
    (translate η f).coeff n = η (hasseDeriv n f) := by
  change (taylor (η X) (f.map (η.comp C))).coeff n = _
  rw [taylor_coeff,hasseDeriv_map,eval_map]
  rw [← eval₂_map,eval₂_at_apply,eval_map,eval₂_C_X]

lemma translate_injective {η : K[X] →+* E} (hη : Function.Injective η) :
    Function.Injective (translate η) :=
  (taylor_injective (η X)).comp (map_injective _ (hη.comp C_injective))

lemma translate_C (η : K[X] →+* E) (a : K) :
    translate η (C a) = C (η (C a)) := by
  change taylor (η X) ((C a).map (η.comp C)) = _
  rw [map_C,taylor_C]; rfl

variable {η : K[X] →+* E} {ρ : R →+* K} {V : ValuationSubring E}
    {D : Ideal R[X]}

def Centered (η : K[X] →+* E) (ρ : R →+* K) (V : ValuationSubring E)
    (D : Ideal R[X]) : Prop :=
  (∀ f : R[X], V.valuation (η (f.map ρ)) ≤ 1) ∧
  (∀ f : R[X], V.valuation (η (f.map ρ)) = 1 ↔ f ∉ D)

lemma peak_contact (hv : Centered η ρ V D) {f : R[X]} {n : ℕ}
    (hn : hasseDeriv n f ∉ D) (h : ∀ j < n, hasseDeriv j f ∈ D) :
    Peak V.valuation (translate η (f.map ρ)) n := by
  have he : ∀ j : ℕ, (translate η (f.map ρ)).coeff j = η ((hasseDeriv j f).map ρ) := by
    intro j; rw [translate_coeff,hasseDeriv_map]
  have hn' : V.valuation ((translate η (f.map ρ)).coeff n) = 1 := by
    rw [he]; exact (hv.2 _).mpr hn
  refine ⟨fun hx => ?_,fun j => ?_,fun j hj => ?_⟩
  · rw [hx,map_zero] at hn'; exact zero_ne_one hn'
  · rw [hn',he]; exact hv.1 _
  · rw [hn',he]
    exact lt_of_le_of_ne (hv.1 _) (fun hx => (hv.2 _).mp hx (h j hj))

lemma contact_of_divisor (hv : Centered η ρ V D) {P : K[X]} {n : ℕ}
    (hp : Peak V.valuation (translate η P) n) {f : R[X]} (hf : P ∣ f.map ρ) :
    ∀ j < n, hasseDeriv j f ∈ D := by
  intro j hj
  by_contra hn
  classical
  have hex : ∃ a, hasseDeriv a f ∉ D := ⟨j,hn⟩
  have ht := peak_contact hv (Nat.find_spec hex)
    (fun i hi => not_not.mp (Nat.find_min hex hi))
  exact (Nat.not_lt_of_ge (hp.le_dvd ht (map_dvd (translate η) hf)))
    (lt_of_le_of_lt (Nat.find_min' hex hn) hj)


end

end Koala7044.Seed
