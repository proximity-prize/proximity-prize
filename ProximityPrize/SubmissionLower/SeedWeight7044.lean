import ProximityPrize.SubmissionLower.SeedGeneric7044
import ProximityPrize.SubmissionLower.Slice1D7000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Seed

open Polynomial Finset
noncomputable section


variable {R K E : Type*} [CommRing R] [Field K] [Field E] {S : Ideal R}
    {ρ : R →+* K} {η : K[X] →+* E} {F : R[X]} {D : Ideal R[X]}

lemma Model.center (h : Model S ρ) (hin : Function.Injective η) (hp : D.IsPrime)
    (hd : S.map C ≤ D) : ∃ V : ValuationSubring E, Centered η ρ V D := by
  let φ := η.comp (mapRingHom ρ)
  have hk : RingHom.ker φ ≤ D := by
    intro f hf
    apply hd
    rw [← h.zero]
    apply hin
    rw [map_zero]
    exact RingHom.mem_ker.mp hf
  exact centered φ hp hk

lemma peak_sum (hin : Function.Injective η) {V : ValuationSubring E}
    (hv : Centered η ρ V D) {j : ℕ}
    (hj : hasseDeriv j F ∉ D) (hl : ∀ i < j, hasseDeriv i F ∈ D)
    {c : K} {s : Finset K[X]} {m : K[X] → ℕ} (hc : c ≠ 0)
    (hs : ∀ P ∈ s, P ≠ 0) (hf : F.map ρ = C c * ∏ P ∈ s, P ^ m P) :
    ∃ e : K[X] → ℕ, j = ∑ P ∈ s, m P * e P ∧
      ∀ P ∈ s, ∀ f ∈ liftPrime ρ P, ∀ i < e P, hasseDeriv i f ∈ D := by
  classical
  have he : ∀ P ∈ s, ∃ i, Peak V.valuation (translate η P) i :=
    fun P hp => has_peak _ ((map_ne_zero_iff _ (translate_injective hin)).mpr (hs P hp))
  choose! e he using he
  refine ⟨e,?_,fun P hp f hm => contact_of_divisor hv (he P hp) (mem_liftPrime.mp hm)⟩
  apply (peak_contact hv hj hl).unique
  rw [hf,map_mul,translate_C,map_prod]
  simp_rw [map_pow]
  have hcp : Peak V.valuation (C (η (C c))) 0 := Peak.C
    ((map_ne_zero_iff _ hin).mpr (C_ne_zero.mpr hc))
  rw [← zero_add (∑ P ∈ s, m P * e P)]
  exact hcp.mul (Peak.prod s (fun P hp => (he P hp).pow _))

private lemma sum_clip {α β : Type*} {s : Finset α} {t : Finset β} (φ : α → β)
    (hi : Set.InjOn φ ↑s) {b : α → ℕ} {c : β → ℕ} {g : ℕ}
    (hm : ∀ a ∈ s, 0 < b a → φ a ∈ t ∧ min g (b a) ≤ c (φ a)) :
    min g (∑ a ∈ s, b a) ≤ ∑ y ∈ t, c y := by
  classical
  by_cases hh : ∃ a ∈ s, g ≤ b a ∧ 0 < b a
  · obtain ⟨a,ha,ha',hb⟩ := hh
    obtain ⟨ht,hc⟩ := hm a ha hb
    rw [min_eq_left ha'] at hc
    exact (min_le_left _ _).trans (hc.trans (Finset.single_le_sum (f := c)
      (fun _ _ => Nat.zero_le _) ht))
  let u := s.filter (fun a => 0 < b a)
  have hb : ∑ a ∈ s, b a = ∑ a ∈ u, b a := by
    symm
    exact sum_subset (filter_subset _ _) fun a ha hn =>
      Nat.eq_zero_of_not_pos (fun h => hn (mem_filter.mpr ⟨ha,h⟩))
  refine (min_le_right _ _).trans ?_
  rw [hb]
  refine Finset.sum_le_sum_of_injOn φ (hi.mono (show (u : Set α) ⊆ ↑s from
    fun _ h => (mem_filter.mp h).1)) ?_ ?_ (fun _ _ _ => Nat.zero_le _)
  · apply image_subset_iff.mpr
    intro a ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    exact (hm a ha hb).1
  · intro a ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    have hlt : b a < g := lt_of_not_ge fun h => hh ⟨a,ha,h,hb⟩
    simpa only [min_eq_right hlt.le] using (hm a ha hb).2


/-- Multiplicity at a specialization can be charged to the horizontal
components through it. Weight above the threshold g can be discarded. -/
theorem specialize (hS : S.IsPrime) (hp : D.IsPrime)
    (hd : S.map C ≤ D) {j : ℕ} (hj : hasseDeriv j F ∉ D)
    (hl : ∀ i < j, hasseDeriv i F ∈ D)
    {t : Finset (Ideal R[X])} {c : Ideal R[X] → ℕ} {g : ℕ}
    (hcost : ∀ T : Ideal R[X], (S.map C ⊔ Ideal.span {F}).IsMinimalPrime T →
      T.comap C = S → T ≤ D →
      ∀ m e : ℕ, 0 < m → 0 < e → (∀ i < m, hasseDeriv i F ∈ T) →
      (∀ f ∈ T, ∀ i < e, hasseDeriv i f ∈ D) → T ∈ t ∧ min g (m * e) ≤ c T) :
    min g j ≤ ∑ T ∈ t, c T := by
  classical
  let := hS
  let K₀ := FractionRing (R ⧸ S)
  let ρ₀ := fieldMap S
  let E₀ := FractionRing K₀[X]
  let η₀ := algebraMap K₀[X] E₀
  have hm : Model S ρ₀ := model_fieldMap S
  have hin : Function.Injective η₀ := IsFractionRing.injective _ _
  obtain ⟨V,hv⟩ := hm.center hin hp hd
  have hf : F.map ρ₀ ≠ 0 := by
    intro hz
    refine hj (hd (hm.zero.mp ?_))
    rw [← hasseDeriv_map,hz,map_zero]
  obtain ⟨a,s,m,ha,hs,he,-⟩ := Koala7000.Slice1D.factor_poly_monic_irred hf
  obtain ⟨e,he',he''⟩ := peak_sum hin hv hj hl ha
    (fun P hP => (hs P hP).2.1.ne_zero) he
  have hi : Set.InjOn (liftPrime ρ₀) ↑s :=
    fun P hP Q hQ => hm.inj (hs P hP).1 (hs Q hQ).1 (hs P hP).2.1 (hs Q hQ).2.1
  rw [he']
  refine sum_clip (liftPrime ρ₀) hi ?_
  intro P hP hib
  have hme : 0 < m P := (hs P hP).2.2.2
  have hep : 0 < e P := Nat.pos_of_ne_zero (fun h => by simp [h] at hib)
  have hdiv : P ^ m P ∣ F.map ρ₀ := by
    rw [he]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hP) _
  have hp' := (hs P hP).2.1
  have hpi := hm.minimal hp' hf ((dvd_pow_self _ hme.ne').trans hdiv)
  have hpt : liftPrime ρ₀ P ≤ D := fun f h => by
    simpa only [hasseDeriv_zero,LinearMap.id_apply] using he'' P hP f h 0 hep
  refine hcost _ hpi (hm.comap_liftPrime hp') hpt (m P) (e P) hme hep ?_ (he'' P hP)
  intro i hil
  rw [mem_liftPrime,← hasseDeriv_map]
  exact hasse_dvd hdiv _ hil


end

end Koala7044.Seed
