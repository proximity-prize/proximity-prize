import ProximityPrize.SubmissionLower.StageStrip7020

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

/-!
# Extracting a coefficient that gives a proper terminal cut

We choose a nonzero coefficient of the asymmetric donor before specializing
the second seed. Its third degree is at most `q.u`. A factor with positive
third degree cannot divide all its first `q.u + 1` Hasse derivatives.
-/

namespace Koala7000.Cascade26A

open Polynomial MvPolynomial Finset
open K1 (K)
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7014.Bezout4Cap (Class4 HasCap4 hasCap4_mono leClass4 scaleClass4 scaleCap4)
open Koala7000.StaticDiff (T7000 b7000)
open Koala7000.Plucker (TriWeightedAmbient triWeightedAmbient_le_rect)
open Koala7000.FloorBeforeFrob (Poly5 hasseZ4 hasseZ4_zero hasseZ4_mul hasseZ5 coeff_hasseZ5
  sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV sourceToPoly5_caps sourceToPoly5_ne_zero
  specFrob hasCap4_hasseZ4 aeval_jetPoint_specFrob)
open Koala7000.MiddleBanks (BankRow)
open Koala7014.ReverseCheck (donor20)
open scoped Polynomial BigOperators

noncomputable section

/-- Helper: `hasseZ4 r (θ ^ m)` is divisible by `θ` for `r < m`, and equals `(hasseZ4 1 θ) ^ m` mod `θ` at `r = m`. -/
private lemma hasseZ4_pow_mod (θ : Poly4) : ∀ m : ℕ,
    (∀ r < m, θ ∣ hasseZ4 r (θ ^ m)) ∧ ∃ q : Poly4, hasseZ4 m (θ ^ m) = (hasseZ4 1 θ) ^ m + θ * q := by
  intro m
  induction m with
  | zero => exact ⟨fun _ h => by omega, 0, by simp [hasseZ4_zero]⟩
  | succ m ih =>
    obtain ⟨ih_lt, r, ihr⟩ := ih
    constructor
    · intro k hk
      rw [pow_succ', hasseZ4_mul]
      refine Finset.dvd_sum fun ab hab => ?_
      have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
      by_cases h0 : ab.1 = 0
      · rw [h0, hasseZ4_zero]; exact dvd_mul_right θ _
      · exact dvd_mul_of_dvd_right (ih_lt ab.2 (by omega)) _
    · rw [pow_succ', hasseZ4_mul]
      have h1m : (1, m) ∈ Finset.antidiagonal (m + 1) := Finset.mem_antidiagonal.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h1m]
      have hrest : θ ∣ ∑ x ∈ (Finset.antidiagonal (m + 1)).erase (1, m), hasseZ4 x.1 θ * hasseZ4 x.2 (θ ^ m) := by
        refine Finset.dvd_sum fun ab hab => ?_
        have hne : ab ≠ (1, m) := (Finset.mem_erase.mp hab).1
        have hsum : ab.1 + ab.2 = m + 1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hab).2
        by_cases h0 : ab.1 = 0
        · rw [h0, hasseZ4_zero]; exact dvd_mul_right θ _
        · have hlt : ab.2 < m := by
            by_contra hge
            exact hne (Prod.ext (by omega) (by omega))
          exact dvd_mul_of_dvd_right (ih_lt ab.2 hlt) _
      obtain ⟨q, hq⟩ := hrest
      refine ⟨hasseZ4 1 θ * r + q, ?_⟩
      rw [ihr, hq, pow_succ']; ring

/-- **Hasse Divisibility Lemma (`pow_dvd_of_forall_hasseZ4_dvd`):**
If `θ : Poly4` is irreducible with `1 ≤ θ.degreeOf 3 < p7000` and `θ ∣ hasseZ4 r F` for all `r ≤ g`,
then `θ ^ (g + 1) ∣ F`. -/
theorem pow_dvd_of_forall_hasseZ4_dvd {θ : Poly4} (hθ_irr : Irreducible θ)
    (ha_pos : 1 ≤ θ.degreeOf 3) (ha_lt : θ.degreeOf 3 < p7000) :
    ∀ (g : ℕ) (F : Poly4), (∀ r ≤ g, θ ∣ hasseZ4 r F) → θ ^ (g + 1) ∣ F := by
  have hθ_prime : Prime θ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hθ_irr
  have hndvd_der : ¬ (θ ∣ hasseZ4 1 θ) := by
    set a := θ.degreeOf 3
    have hex_m : ∃ m ∈ θ.support, m 3 = a := by
      have hne_s : θ.support.Nonempty := MvPolynomial.support_nonempty.mpr hθ_irr.ne_zero
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 4 →₀ ℕ => s 3)
      exact ⟨m, hm, by rw [show a = θ.degreeOf 3 from rfl, MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]; exact hmax.symm⟩
    obtain ⟨m, hm_supp, hm3⟩ := hex_m
    let m' : Fin 4 →₀ ℕ := m - Finsupp.single 3 1
    have hm'_add : m' + Finsupp.single (3 : Fin 4) 1 = m := by
      ext j; by_cases hj : j = 3
      · subst hj; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [m', Ne.symm hj]
    have hcoeff_ne : (hasseZ4 1 θ).coeff m' ≠ 0 := by
      rw [Koala7000.FloorBeforeFrob.coeff_hasseZ4, hm'_add]
      have hch : (m' 3 + 1).choose 1 = a := by
        have : m' 3 + 1 = a := by simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same, hm3]; omega
        rw [this, Nat.choose_one_right]
      rw [hch]
      exact mul_ne_zero (Koala7000.StaticDiff.natCast_ne_zero_baseField (by omega) ha_lt)
        (MvPolynomial.mem_support_iff.mp hm_supp)
    have hder_ne : hasseZ4 1 θ ≠ 0 := fun h0 => hcoeff_ne (by simp [h0])
    have hder_deg : (hasseZ4 1 θ).degreeOf 3 < a := by
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff (by omega : 0 < a)]
      intro s hs
      rw [MvPolynomial.mem_support_iff, Koala7000.FloorBeforeFrob.coeff_hasseZ4] at hs
      have hnz := right_ne_zero_of_mul hs
      have hle : (s + Finsupp.single (3 : Fin 4) (1 : ℕ)) 3 ≤ a := by
        rw [show a = θ.degreeOf 3 from rfl, MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) (MvPolynomial.mem_support_iff.mpr hnz)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    rintro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := fun h0 => hder_ne (by rw [hq, h0, mul_zero])
    have hmul := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hθ_irr.ne_zero hq_ne
    rw [← hq] at hmul; omega
  intro g
  induction g with
  | zero =>
    intro F hF; simpa [hasseZ4_zero] using hF 0 le_rfl
  | succ g ih =>
    intro F hF
    obtain ⟨Q, hFQ⟩ := ih F (fun r hr => hF r (by omega))
    have hdvd_g1 : θ ∣ hasseZ4 (g + 1) (θ ^ (g + 1) * Q) := hFQ ▸ hF (g + 1) le_rfl
    rw [hasseZ4_mul] at hdvd_g1
    have htop : (g + 1, 0) ∈ Finset.antidiagonal (g + 1) := Finset.mem_antidiagonal.mpr (add_zero _)
    rw [← Finset.add_sum_erase _ _ htop, hasseZ4_zero] at hdvd_g1
    obtain ⟨hlt_mod, r, hr_eq⟩ := hasseZ4_pow_mod θ (g + 1)
    have hrest : θ ∣ ∑ x ∈ (Finset.antidiagonal (g + 1)).erase (g + 1, 0),
        hasseZ4 x.1 (θ ^ (g + 1)) * hasseZ4 x.2 Q := by
      refine Finset.dvd_sum fun ab hab => ?_
      have hne : ab ≠ (g + 1, 0) := (Finset.mem_erase.mp hab).1
      have hsum : ab.1 + ab.2 = g + 1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hab).2
      have hlt : ab.1 < g + 1 := by
        by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      exact dvd_mul_of_dvd_left (hlt_mod ab.1 hlt) _
    have hmain : θ ∣ hasseZ4 (g + 1) (θ ^ (g + 1)) * Q := (dvd_add_left hrest).mp hdvd_g1
    rw [hr_eq, add_mul, mul_assoc] at hmain
    have hpow_Q : θ ∣ (hasseZ4 1 θ) ^ (g + 1) * Q := (dvd_add_left (dvd_mul_right θ _)).mp hmain
    have hQ_dvd : θ ∣ Q := by
      rcases hθ_prime.dvd_or_dvd hpow_Q with hp | hq
      · exact (hndvd_der (hθ_prime.dvd_of_dvd_pow hp)).elim
      · exact hq
    obtain ⟨Q', rfl⟩ := hQ_dvd
    exact ⟨Q', by rw [hFQ, pow_succ]; ring⟩

def AsymSource22 {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (q : BankRow) (order : ℕ) : Prop :=
  ∃ H : Poly5, H ≠ 0 ∧ H.natDegree ≤ q.A ∧ (∀ j, HasCap4 (H.coeff j) (donor20 q, 60000)) ∧
    ∀ γ ∈ Γ, ∀ r0 ≤ order, ∀ r1 ≤ q.g, MvPolynomial.eval (jetPoint M F γ)
      (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H))) = 0

theorem asym_source22 {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (q : BankRow) (order : ℕ) {k W : ℕ}
    (h : ∃ Q : Source2, Q ≠ 0 ∧ Q ∈ TriWeightedAmbient q.D q.w q.t q.u 60000 q.A k W ∧
      ∀ γ ∈ Γ, ∀ r0 ≤ order, ∀ r1 ≤ q.g,
        evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 Q)) (M.label γ) (F.scalar γ) = 0) :
    AsymSource22 M F q order := by
  obtain ⟨Q, hQ, hcap, hvan⟩ := h
  obtain ⟨hdeg, hc⟩ := sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hcap)
  refine ⟨sourceToPoly5 Q, sourceToPoly5_ne_zero hQ, hdeg, hc, ?_⟩
  intro γ hγ r0 hr0 r1 hr1
  change MvPolynomial.aeval (jetPoint M F γ) _ = 0
  rw [← sourceToPoly5_hasseZ, ← sourceToPoly5_hasseV, aeval_jetPoint_specFrob,
    hvan γ hγ r0 hr0 r1 hr1, map_zero]

def AsymSource21 {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (q : BankRow) : Prop :=
  AsymSource22 M F q q.u

theorem asym_source21 {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (q : BankRow) {k W : ℕ}
    (h : ∃ Q : Source2, Q ≠ 0 ∧ Q ∈ TriWeightedAmbient q.D q.w q.t q.u 60000 q.A k W ∧
      ∀ γ ∈ Γ, ∀ r0 ≤ q.u, ∀ r1 ≤ q.g,
        evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 Q)) (M.label γ) (F.scalar γ) = 0) :
    AsymSource21 M F q := by
  exact asym_source22 M F q q.u h

theorem asym_cut21 {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (q : BankRow) (h : AsymSource21 M F q)
    {θ : Poly4} (hirr : Irreducible θ) (hu : 1 ≤ (exactClass4 θ).1.2.2.1)
    (ha : 1 ≤ θ.degreeOf 3) (hp : θ.degreeOf 3 < p7000) :
    ∃ (H : Poly5) (j : ℕ), ¬ θ ∣ H.coeff j ∧ H ≠ 0 ∧ H.natDegree ≤ q.A ∧
      (∀ i, HasCap4 (H.coeff i) (donor20 q, 60000)) ∧
      ∀ γ ∈ Γ, ∀ r ≤ q.g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r H)) = 0 := by
  classical
  obtain ⟨H, hne, hdeg, hcap, hvan⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, H.coeff j ≠ 0 := by
    by_contra! hn
    apply hne
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    exact (hn j).trans (Polynomial.coeff_zero _).symm
  obtain ⟨r, hr, hndvd⟩ : ∃ r ≤ q.u, ¬ θ ∣ hasseZ4 r (H.coeff j) := by
    by_contra! hn
    have hd := pow_dvd_of_forall_hasseZ4_dvd hirr ha hp q.u (H.coeff j) hn
    have hl := exactClass4_le_of_dvd hj hd
    rw [exactClass4_pow hirr.ne_zero] at hl
    have hle : (q.u + 1) * (exactClass4 θ).1.2.2.1 ≤ q.u :=
      hl.1.2.2.1.trans (leClass4_exactClass4_of_hasCap4 (hcap j)).1.2.2.1
    have hpos := Nat.mul_le_mul_left (q.u + 1) hu
    omega
  rw [← coeff_hasseZ5] at hndvd
  refine ⟨hasseZ5 r H, j, hndvd, ?_, ?_, ?_, fun γ hγ => hvan γ hγ r hr⟩
  · intro hz
    exact hndvd (by rw [hz, Polynomial.coeff_zero]; exact dvd_zero _)
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_hasseZ5, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hi), map_zero]
  · intro i
    rw [coeff_hasseZ5]
    refine hasCap4_mono ?_ (hasCap4_hasseZ4 r (hcap i))
    exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, Nat.sub_le _ _⟩

/-- A common coefficient controls every prime for which the available
derivatives fail to give a proper auxiliary section. -/
theorem early_cut22 {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (q : BankRow) (order : ℕ) (h : AsymSource22 M F q order) :
    ∃ P : Poly4, P ≠ 0 ∧ HasCap4 P (donor20 q, 60000) ∧
    ∀ θ : Poly4, Irreducible θ → 1 ≤ θ.degreeOf 3 → θ.degreeOf 3 < p7000 →
      ¬ θ ^ (order + 1) ∣ P →
      ∃ (H : Poly5) (j : ℕ), ¬ θ ∣ H.coeff j ∧ H ≠ 0 ∧ H.natDegree ≤ q.A ∧
        (∀ i, HasCap4 (H.coeff i) (donor20 q, 60000)) ∧
        ∀ γ ∈ Γ, ∀ r ≤ q.g,
          MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r H)) = 0 := by
  classical
  obtain ⟨H, hne, hdeg, hcap, hvan⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, H.coeff j ≠ 0 := by
    by_contra! hn
    apply hne
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    exact (hn j).trans (Polynomial.coeff_zero _).symm
  refine ⟨H.coeff j, hj, hcap j, ?_⟩
  intro θ hirr ha hp he
  obtain ⟨r, hr, hndvd⟩ : ∃ r ≤ order, ¬ θ ∣ hasseZ4 r (H.coeff j) := by
    by_contra! hn
    exact he (pow_dvd_of_forall_hasseZ4_dvd hirr ha hp order (H.coeff j) hn)
  rw [← coeff_hasseZ5] at hndvd
  refine ⟨hasseZ5 r H, j, hndvd, ?_, ?_, ?_, fun γ hγ => hvan γ hγ r hr⟩
  · intro hz
    exact hndvd (by rw [hz, Polynomial.coeff_zero]; exact dvd_zero _)
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_hasseZ5, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hi), map_zero]
  · intro i
    rw [coeff_hasseZ5]
    refine hasCap4_mono ?_ (hasCap4_hasseZ4 r (hcap i))
    exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, Nat.sub_le _ _⟩

end
end Koala7000.Cascade26A
