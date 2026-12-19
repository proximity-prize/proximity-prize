import ProximityPrize.SubmissionLower.FloorBeforeFrob7000
import ProximityPrize.SubmissionLower.Anchor25QLocal

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 56000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Cascade26A

open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues)
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2 coeffAt2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4
  leCap4 leClass4 leCap4_refl leCap4_trans leClass4_refl leClass4_trans
  J4 M4 M4Z cap4Z I4 J4_nonneg M4_diag M4_symm23 M4_mono_right M4Z_axis_nonneg
  cap4OfRow chamber4_cap4OfRow Support4Cap HasCap4 hasCap4_mono hasCap4_add
  hasCap4_of_sourceToPoly4_tight)
open Koala7000.Bezout3Cap (sourceToPoly4 aeval_jetPoint_sourceToPoly4)
open Koala7000.StaticDiff (T7000 n7000 b7000 Cstat csConst cpConst
  IsZFree isZFree_of_hasCap4 staticJetPoint eval_staticJetPoint_eq_jetPoint
  dX dX_C dX_eval D2 static_lower_count moving_value_count vertical_prime_count zCoeff)
open Koala7000.StaticSurface (embedL4 TrueWeightLT exactCap4 chamber4_exactCap4
  hasCap4_exactCap4 leCap4_exactCap4_of_hasCap4 exactCap4_mul zvCoeff4
  trueWeightLT_of_dvd_zvCoeff4 static_surface_irred_count static_surface_product_count)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 emb34 hasseZ4 hasseZ4_zero hasseZ4_mul
  hasseZ5 sourceToPoly5 sourceToPoly5_hasseZ specFrob zCoeff_coeff_sourceToPoly5 hasCap4_hasseZ4)
open scoped Polynomial BigOperators Pointwise

noncomputable section

/-! ### Section 1: Exact 5-Cap Algebra and Hasse Divisibility Transport -/

/-- Exact 5-coordinate class `((d, t, u, w), deg_z)` of a `Poly4` polynomial. -/
def exactClass4 (f : Poly4) : Class4 := (exactCap4 f, f.degreeOf 3)

lemma chamber4_exactClass4 (f : Poly4) : Chamber4 (exactClass4 f).1 :=
  chamber4_exactCap4 f

lemma hasCap4_exactClass4 (f : Poly4) : HasCap4 f (exactClass4 f) := by
  intro m hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [exactClass4, MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + s 2) hm
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + 2 * s 2) hm
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 0 + s 1 + s 2) hm

lemma leClass4_exactClass4_of_hasCap4 {f : Poly4} {c : Class4} (h : HasCap4 f c) :
    leClass4 (exactClass4 f) c := by
  refine ⟨⟨Finset.sup_le fun m hm => (h m hm).2.2.2.2,
    Finset.sup_le fun m hm => (h m hm).2.2.1,
    Finset.sup_le fun m hm => (h m hm).2.1,
    Finset.sup_le fun m hm => (h m hm).2.2.2.1⟩, ?_⟩
  rw [exactClass4, MvPolynomial.degreeOf_eq_sup]
  exact Finset.sup_le fun m hm => (h m hm).1

lemma leClass4_mk {c1 : Cap4} {a1 d2 t2 u2 w2 a2 : ℕ}
    (hd : c1.1 ≤ d2) (ht : c1.2.1 ≤ t2) (hu : c1.2.2.1 ≤ u2) (hw : c1.2.2.2 ≤ w2) (ha : a1 ≤ a2) :
    leClass4 (c1, a1) ((d2, t2, u2, w2), a2) :=
  ⟨⟨hd, ht, hu, hw⟩, ha⟩

lemma exactClass4_mul {f g : Poly4} (hf : f ≠ 0) (hg : g ≠ 0) :
    exactClass4 (f * g) = addClass4 (exactClass4 f) (exactClass4 g) := by
  unfold exactClass4 addClass4
  rw [exactCap4_mul hf hg, MvPolynomial.degreeOf_mul_eq hf hg]

lemma exactClass4_one : exactClass4 1 = ((0, 0, 0, 0), 0) := by
  have h0 : HasCap4 (1 : Poly4) ((0, 0, 0, 0), 0) := by
    intro m hm
    have hm0 : m = 0 := by
      rw [show (1 : Poly4) = MvPolynomial.C 1 from rfl] at hm
      exact Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
    subst hm0; simp [Support4Cap]
  have hle := leClass4_exactClass4_of_hasCap4 h0
  rcases h : exactClass4 1 with ⟨⟨d, t, u, w⟩, a⟩
  rw [h] at hle; simp only [leClass4, leCap4] at hle
  have hd : d = 0 := Nat.eq_zero_of_le_zero hle.1.1
  have ht : t = 0 := Nat.eq_zero_of_le_zero hle.1.2.1
  have hu : u = 0 := Nat.eq_zero_of_le_zero hle.1.2.2.1
  have hw : w = 0 := Nat.eq_zero_of_le_zero hle.1.2.2.2
  have ha : a = 0 := Nat.eq_zero_of_le_zero hle.2
  subst hd; subst ht; subst hu; subst hw; subst ha; rfl

lemma exactClass4_prod {ι : Type*} (s : Finset ι) (f : ι → Poly4)
    (hne : ∀ i ∈ s, f i ≠ 0) :
    exactClass4 (∏ i ∈ s, f i) =
      ((∑ i ∈ s, (exactClass4 (f i)).1.1,
        ∑ i ∈ s, (exactClass4 (f i)).1.2.1,
        ∑ i ∈ s, (exactClass4 (f i)).1.2.2.1,
        ∑ i ∈ s, (exactClass4 (f i)).1.2.2.2),
       ∑ i ∈ s, (exactClass4 (f i)).2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [exactClass4_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, exactClass4_mul (hne a (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr fun i hi => hne i (Finset.mem_insert_of_mem hi))]
    rw [ih (fun i hi => hne i (Finset.mem_insert_of_mem hi))]
    simp [addClass4, addCap4, Finset.sum_insert ha]

lemma exactClass4_pow {f : Poly4} (hf : f ≠ 0) (n : ℕ) :
    exactClass4 (f ^ n) = scaleClass4 n (exactClass4 f) := by
  induction n with
  | zero => simp [exactClass4_one, scaleClass4, scaleCap4]
  | succ n ih =>
    rw [pow_succ, exactClass4_mul (pow_ne_zero n hf) hf, ih]
    simp only [addClass4, addCap4, scaleClass4, scaleCap4, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring, by ring, by ring⟩, by ring⟩

lemma exactClass4_le_of_dvd {f g : Poly4} (hg : g ≠ 0) (hdvd : f ∣ g) :
    leClass4 (exactClass4 f) (exactClass4 g) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hf : f ≠ 0 := left_ne_zero_of_mul hg
  have hq : q ≠ 0 := right_ne_zero_of_mul hg
  rw [exactClass4_mul hf hq]
  simp only [leClass4, leCap4, addClass4, addCap4]
  exact ⟨⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
    Nat.le_add_right _ _⟩

/-- Helper: `hasseZ4 r (θ ^ m)` is divisible by `θ` for `r < m`, and equals `(hasseZ4 1 θ) ^ m` mod `θ` at `r = m`. -/
lemma hasseZ4_pow_mod (θ : Poly4) : ∀ m : ℕ,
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

theorem prime_not_dvd_hasse {θ : Poly4} (hθ_irr : Irreducible θ)
    (ha_pos : 1 ≤ θ.degreeOf 3) (ha_lt : θ.degreeOf 3 < p7000) :
    ¬ θ ∣ hasseZ4 1 θ := by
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
    · simp [m', Finsupp.single_apply, Ne.symm hj]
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

/-- **Hasse Divisibility Lemma (`pow_dvd_of_forall_hasseZ4_dvd`):**
If `θ : Poly4` is irreducible with `1 ≤ θ.degreeOf 3 < p7000` and `θ ∣ hasseZ4 r F` for all `r ≤ g`,
then `θ ^ (g + 1) ∣ F`. -/
theorem pow_dvd_of_forall_hasseZ4_dvd {θ : Poly4} (hθ_irr : Irreducible θ)
    (ha_pos : 1 ≤ θ.degreeOf 3) (ha_lt : θ.degreeOf 3 < p7000) :
    ∀ (g : ℕ) (F : Poly4), (∀ r ≤ g, θ ∣ hasseZ4 r F) → θ ^ (g + 1) ∣ F := by
  have hθ_prime : Prime θ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hθ_irr
  have hndvd_der : ¬ (θ ∣ hasseZ4 1 θ) := by
    exact prime_not_dvd_hasse hθ_irr ha_pos ha_lt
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

lemma sourceToPoly5_coeff_zero (Q : Source2) :
    (sourceToPoly5 Q).coeff 0 = sourceToPoly4 Q := by
  let lhs : Source2 →+* Poly4 := (Polynomial.evalRingHom 0).comp sourceToPoly5
  let rhs : Source2 →+* Poly4 := (MvPolynomial.map (algebraMap (Polynomial L) BaseField)).comp Koala7000.Anchor25Q.toPoly4
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext'
        · ext c
          simp [lhs, rhs, sourceToPoly5, Koala7000.FloorBeforeFrob.polySeedToPoly5,
            Koala7000.FloorBeforeFrob.seedToPoly5, Koala7000.Anchor25Q.toPoly4,
            Koala7000.Anchor25Q.seedToPoly4]
        · intro i; fin_cases i <;>
            simp [lhs, rhs, sourceToPoly5, Koala7000.FloorBeforeFrob.polySeedToPoly5,
              Koala7000.FloorBeforeFrob.seedToPoly5, Koala7000.Anchor25Q.toPoly4,
              Koala7000.Anchor25Q.seedToPoly4]
      · simp [lhs, rhs, sourceToPoly5, Koala7000.FloorBeforeFrob.polySeedToPoly5,
          Koala7000.Anchor25Q.toPoly4]
    · intro i; fin_cases i <;>
        simp [lhs, rhs, sourceToPoly5, Koala7000.Anchor25Q.toPoly4]
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact RingHom.congr_fun heq Q

lemma sourceToPoly4_sourceHasse2_zero {P : Source2} (_h1p : Koala7000.Anchor25Q.IsOnePole P) (r : ℕ) :
    sourceToPoly4 (sourceHasse2 0 r P) = hasseZ4 r (sourceToPoly4 P) := by
  have h5 := sourceToPoly5_hasseZ r P
  have hc := congrArg (fun p : Poly5 => p.coeff 0) h5
  rw [Koala7000.FloorBeforeFrob.coeff_hasseZ5, sourceToPoly5_coeff_zero, sourceToPoly5_coeff_zero] at hc
  exact hc

/-! ### Section 2: Moving Slope Fallback (`D2`) and Adaptive 3-Tier `Anchor25Q` Partners -/

/-- **Stage-2 Moving Slope Fallback (`D2_partner_of_slope_prime`):**
For an irreducible `E`-free slope prime `θ` (`1 ≤ t_θ < p7000`, `u_θ = 0`), `D2 θ` is coprime
to `θ`, vanishes on all shifts where `θ` vanishes, and has 4-cap `((d_θ, t_θ + 1, 1, w_θ + 1), a_θ)`. -/
theorem D2_partner_of_slope_prime {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {θ : Poly4} (hθ_irr : Irreducible θ)
    (ht_pos : 1 ≤ (exactClass4 θ).1.2.1) (ht_lt : (exactClass4 θ).1.2.1 < p7000)
    (hu0 : (exactClass4 θ).1.2.2.1 = 0) :
    HasCap4 (D2 θ) (((exactClass4 θ).1.1, (exactClass4 θ).1.2.1 + 1, 1, (exactClass4 θ).1.2.2.2 + 1), (exactClass4 θ).2) ∧
    ¬ (θ ∣ D2 θ) ∧
    ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) θ = 0 →
      MvPolynomial.eval (jetPoint M F γ) (D2 θ) = 0 := by
  have hE0 : ∀ m ∈ θ.support, m 2 = 0 := fun m hm =>
    Nat.eq_zero_of_le_zero ((hasCap4_exactClass4 θ m hm).2.1.trans (le_of_eq hu0))
  have hcap_D2 : HasCap4 (D2 θ)
      (((exactClass4 θ).1.1, (exactClass4 θ).1.2.1 + 1, 1, (exactClass4 θ).1.2.2.2 + 1), (exactClass4 θ).2) := by
    have hθc := hasCap4_exactClass4 θ
    unfold D2
    have hpx : HasCap4 (Koala7000.StaticDiff.pderivX θ)
        (((exactClass4 θ).1.1, (exactClass4 θ).1.2.1 + 1, 1, (exactClass4 θ).1.2.2.2 + 1), (exactClass4 θ).2) := by
      intro m hm
      obtain ⟨hA, hu, ht, hw, hd⟩ := hθc m (Koala7000.StaticDiff.support_pderivX_subset θ hm)
      dsimp only [Support4Cap] at hA hu ht hw hd ⊢
      refine ⟨hA, by omega, by omega, by omega, hd⟩
    have hp0 : HasCap4 (MvPolynomial.X 1 * MvPolynomial.pderiv 0 θ)
        (((exactClass4 θ).1.1, (exactClass4 θ).1.2.1 + 1, 1, (exactClass4 θ).1.2.2.2 + 1), (exactClass4 θ).2) := by
      intro m hm
      obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm1; subst hm1
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm2
      have hnz : θ.coeff (m2 + Finsupp.single (0 : Fin 4) (1 : ℕ)) ≠ 0 := fun h0 => hm2 (by simp [h0])
      obtain ⟨hA, hu, ht, hw, hd⟩ := hθc _ (MvPolynomial.mem_support_iff.mpr hnz)
      have h2z : m2 2 = 0 := by have := hE0 _ (MvPolynomial.mem_support_iff.mpr hnz); simpa using this
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at hA hu ht hw hd ⊢; omega)
    have hp1 : HasCap4 (2 * MvPolynomial.X 2 * MvPolynomial.pderiv 1 θ)
        (((exactClass4 θ).1.1, (exactClass4 θ).1.2.1 + 1, 1, (exactClass4 θ).1.2.2.2 + 1), (exactClass4 θ).2) := by
      intro m hm
      rw [mul_assoc] at hm
      have hm' : m ∈ (MvPolynomial.X (2 : Fin 4) * MvPolynomial.pderiv 1 θ).support := by
        rw [show (2 : Poly4) = MvPolynomial.C (2 : BaseField) from rfl, MvPolynomial.mem_support_iff,
          MvPolynomial.coeff_C_mul] at hm
        exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)
      obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm1; subst hm1
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm2
      have hnz : θ.coeff (m2 + Finsupp.single (1 : Fin 4) (1 : ℕ)) ≠ 0 := fun h0 => hm2 (by simp [h0])
      obtain ⟨hA, hu, ht, hw, hd⟩ := hθc _ (MvPolynomial.mem_support_iff.mpr hnz)
      have h2z : m2 2 = 0 := by have := hE0 _ (MvPolynomial.mem_support_iff.mpr hnz); simpa using this
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at hA hu ht hw hd ⊢; omega)
    exact hasCap4_add (hasCap4_add hpx hp0) hp1
  have hndvd : ¬ (θ ∣ D2 θ) := by
    have hdeg1_eq : θ.degreeOf 1 = (exactClass4 θ).1.2.1 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      change θ.support.sup (fun m => m 1) = θ.support.sup (fun m => m 1 + m 2)
      refine Finset.sup_congr rfl fun m hm => by rw [hE0 m hm, add_zero]
    have hp1_ne : MvPolynomial.pderiv 1 θ ≠ 0 := by
      have hne_s : θ.support.Nonempty := MvPolynomial.support_nonempty.mpr hθ_irr.ne_zero
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 4 →₀ ℕ => s 1)
      have hm1 : m 1 = θ.degreeOf 1 := by rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]; exact hmax.symm
      let m' : Fin 4 →₀ ℕ := m - Finsupp.single (1 : Fin 4) (1 : ℕ)
      have hm'a : m' + Finsupp.single (1 : Fin 4) (1 : ℕ) = m := by
        ext j; by_cases hj : j = 1
        · subst hj; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [m', Ne.symm hj]
      have hm'1 : m' 1 + 1 = (exactClass4 θ).1.2.1 := by
        simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same, hm1, hdeg1_eq]; omega
      intro h0
      have hc := congrArg (fun p : Poly4 => p.coeff m') h0
      rw [MvPolynomial.coeff_pderiv, hm'a] at hc
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      rw [← Nat.cast_one, ← Nat.cast_add, hm'1] at hc
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm)
        (Koala7000.StaticDiff.natCast_ne_zero_baseField (by omega) ht_lt) hc
    have hp1_lt : (MvPolynomial.pderiv 1 θ).degreeOf 1 < θ.degreeOf 1 := by
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff (by omega : 0 < θ.degreeOf 1)]
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hnz : θ.coeff (m + Finsupp.single (1 : Fin 4) (1 : ℕ)) ≠ 0 := fun h0 => hm (by simp [h0])
      have hle : (m + Finsupp.single (1 : Fin 4) (1 : ℕ)) 1 ≤ θ.degreeOf 1 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1) (MvPolynomial.mem_support_iff.mpr hnz)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    rintro ⟨q, hq⟩
    let coeff2_1 (f : Poly4) : Poly4 :=
      ∑ m ∈ f.support.filter (fun m => m 2 = 1), MvPolynomial.monomial (m - Finsupp.single (2 : Fin 4) (1 : ℕ)) (f.coeff m)
    have hcoeff2_1 : ∀ (f : Poly4) (u : Fin 4 →₀ ℕ),
        (coeff2_1 f).coeff u = if u 2 = 0 then f.coeff (u + Finsupp.single (2 : Fin 4) (1 : ℕ)) else 0 := fun f u => by
      dsimp only [coeff2_1]; rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases hu2 : u 2 = 0
      · rw [ite_eq_left hu2]
        let u1 : Fin 4 →₀ ℕ := u + Finsupp.single (2 : Fin 4) (1 : ℕ)
        have hu1_sub : u1 - Finsupp.single (2 : Fin 4) (1 : ℕ) = u := by
          ext j; by_cases hj : j = 2
          · subst hj; simp [u1, hu2]
          · simp [u1, Ne.symm hj]
        by_cases hm : u1 ∈ f.support
        · have hm_f : u1 ∈ f.support.filter (fun m => m 2 = 1) := Finset.mem_filter.mpr ⟨hm, by simp [u1, hu2]⟩
          rw [Finset.sum_eq_single u1]
          · rw [ite_eq_left hu1_sub]
          · intro m hm' hne; refine ite_eq_right fun heq => hne ?_
            have hm2 := (Finset.mem_filter.mp hm').2
            ext j; by_cases hj : j = 2
            · subst hj; simp [u1, hu2, hm2]
            · have := congrArg (fun s : Fin 4 →₀ ℕ => s j) heq
              simpa [u1, Ne.symm hj] using this
          · intro hnot; exact (hnot hm_f).elim
        · rw [MvPolynomial.notMem_support_iff.mp hm]
          refine Finset.sum_eq_zero fun m hm' => ite_eq_right fun heq => hm ?_
          have hm2 := (Finset.mem_filter.mp hm').2
          have : m = u1 := by
            ext j; by_cases hj : j = 2
            · subst hj; simp [u1, hu2, hm2]
            · have := congrArg (fun s : Fin 4 →₀ ℕ => s j) heq
              simpa [u1, Ne.symm hj] using this
          exact this ▸ (Finset.mem_filter.mp hm').1
      · rw [ite_eq_right hu2]
        refine Finset.sum_eq_zero fun m hm' => ite_eq_right fun heq => hu2 ?_
        have hm2 := (Finset.mem_filter.mp hm').2
        rw [← heq]; simp [hm2]
    have hD2_c : coeff2_1 (D2 θ) = 2 * MvPolynomial.pderiv 1 θ := by
      apply MvPolynomial.ext; intro u
      rw [hcoeff2_1]
      have hp1_E0 : ∀ s ∈ (MvPolynomial.pderiv 1 θ).support, s 2 = 0 := fun s hs => by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
        have hnz : θ.coeff (s + Finsupp.single (1 : Fin 4) (1 : ℕ)) ≠ 0 := fun h0 => hs (by simp [h0])
        have := hE0 _ (MvPolynomial.mem_support_iff.mpr hnz)
        simpa using this
      by_cases hu2 : u 2 = 0
      · rw [ite_eq_left hu2]; unfold D2
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]
        have hc1 : (Koala7000.StaticDiff.pderivX θ).coeff (u + Finsupp.single (2 : Fin 4) (1 : ℕ)) = 0 := by
          rw [Koala7000.StaticDiff.coeff_pderivX]
          have : θ.coeff (u + Finsupp.single (2 : Fin 4) (1 : ℕ)) = 0 := by
            by_contra hne; have := hE0 _ (MvPolynomial.mem_support_iff.mpr hne); simp at this
          rw [this, Koala7000.StaticDiff.dX_zero]
        have hc2 : (MvPolynomial.X 1 * MvPolynomial.pderiv 0 θ).coeff (u + Finsupp.single (2 : Fin 4) (1 : ℕ)) = 0 := by
          by_contra hne
          obtain ⟨m1, hm1, m2, hm2, heq⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hne))
          rw [MvPolynomial.support_X, Finset.mem_singleton] at hm1; subst hm1
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm2
          have hnz : θ.coeff (m2 + Finsupp.single (0 : Fin 4) (1 : ℕ)) ≠ 0 := fun h0 => hm2 (by simp [h0])
          have h2z := hE0 _ (MvPolynomial.mem_support_iff.mpr hnz)
          have h2e := congrArg (fun s : Fin 4 →₀ ℕ => s 2) heq
          simp at h2z h2e; omega
        rw [hc1, hc2, zero_add, zero_add, mul_assoc,
          show (2 : Poly4) = MvPolynomial.C (2 : BaseField) from rfl, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_C_mul, add_comm u (Finsupp.single (2 : Fin 4) (1 : ℕ)), MvPolynomial.coeff_X_mul]
      · rw [ite_eq_right hu2]; symm
        rw [show (2 : Poly4) = MvPolynomial.C (2 : BaseField) from rfl, MvPolynomial.coeff_C_mul]
        have : (MvPolynomial.pderiv 1 θ).coeff u = 0 := by
          by_contra hne; exact hu2 (hp1_E0 u (MvPolynomial.mem_support_iff.mpr hne))
        rw [this, mul_zero]
    have hmul_c : coeff2_1 (θ * q) = θ * coeff2_1 q := by
      apply MvPolynomial.ext; intro u
      rw [hcoeff2_1, MvPolynomial.coeff_mul]
      by_cases hu2 : u 2 = 0
      · rw [ite_eq_left hu2, MvPolynomial.coeff_mul]
        let u1 : Fin 4 →₀ ℕ := u + Finsupp.single (2 : Fin 4) (1 : ℕ)
        have hfl_L : ∑ ab ∈ Finset.antidiagonal u1, θ.coeff ab.1 * q.coeff ab.2 =
            ∑ ab ∈ (Finset.antidiagonal u1).filter (fun ab => ab.1 2 = 0),
              θ.coeff ab.1 * q.coeff ab.2 := by
          symm; refine Finset.sum_filter_of_ne fun ab _ hne => ?_
          exact hE0 _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
        have hfl_R : ∑ ab ∈ Finset.antidiagonal u, θ.coeff ab.1 * (coeff2_1 q).coeff ab.2 =
            ∑ ab ∈ (Finset.antidiagonal u).filter (fun ab => ab.1 2 = 0),
              θ.coeff ab.1 * (coeff2_1 q).coeff ab.2 := by
          symm; refine Finset.sum_filter_of_ne fun ab _ hne => ?_
          exact hE0 _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
        change (∑ ab ∈ Finset.antidiagonal u1, θ.coeff ab.1 * q.coeff ab.2) = _
        rw [hfl_L, hfl_R]
        symm
        refine Finset.sum_bij (fun ab _ => (ab.1, ab.2 + Finsupp.single (2 : Fin 4) (1 : ℕ))) ?_ ?_ ?_ ?_
        · intro ab hab
          obtain ⟨hsum, ha2⟩ := Finset.mem_filter.mp hab
          rw [Finset.mem_antidiagonal] at hsum
          exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by dsimp only [u1]; rw [← hsum, add_assoc]), ha2⟩
        · intro a _ b _ h; simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (add_right_cancel h.2)
        · intro ab hab
          obtain ⟨hsum, ha2⟩ := Finset.mem_filter.mp hab
          rw [Finset.mem_antidiagonal] at hsum
          have hb2 : ab.2 2 = 1 := by
            have := congrArg (fun s : Fin 4 →₀ ℕ => s 2) hsum
            simp [u1, ha2, hu2] at this; exact this
          refine ⟨(ab.1, ab.2 - Finsupp.single (2 : Fin 4) (1 : ℕ)), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ha2⟩, Prod.ext rfl ?_⟩
          · ext j; by_cases hj : j = 2
            · subst hj; simp [ha2, hb2, hu2]
            · have := congrArg (fun s : Fin 4 →₀ ℕ => s j) hsum
              simp [u1, Ne.symm hj] at this ⊢; exact this
          · ext j; by_cases hj : j = 2
            · subst hj; simp [hb2]
            · simp [Ne.symm hj]
        · intro ab hab
          obtain ⟨hsum, ha2⟩ := Finset.mem_filter.mp hab
          have hb2 : ab.2 2 = 0 := by
            have := congrArg (fun s : Fin 4 →₀ ℕ => s 2) (Finset.mem_antidiagonal.mp hsum)
            simp [ha2, hu2] at this; exact this
          rw [hcoeff2_1, ite_eq_left hb2]
      · rw [ite_eq_right hu2]; symm; rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        rw [hcoeff2_1]
        by_cases hb2 : ab.2 2 = 0
        · have ha2 : ab.1 2 ≠ 0 := fun h0 => hu2 (by
            have := congrArg (fun s : Fin 4 →₀ ℕ => s 2) (Finset.mem_antidiagonal.mp hab)
            simp [h0, hb2] at this; exact this.symm)
          have h0 : θ.coeff ab.1 = 0 := by by_contra hne; exact ha2 (hE0 _ (MvPolynomial.mem_support_iff.mpr hne))
          rw [h0, zero_mul]
        · rw [ite_eq_right hb2, mul_zero]
    rw [hq, hmul_c] at hD2_c
    have h2p1_ne : (2 : Poly4) * MvPolynomial.pderiv 1 θ ≠ 0 := by
      rw [show (2 : Poly4) = MvPolynomial.C (2 : BaseField) from rfl]
      exact mul_ne_zero (by simpa using Koala7000.StaticDiff.two_ne_zero_baseField) hp1_ne
    have hcq_ne : coeff2_1 q ≠ 0 := fun h0 => h2p1_ne (by rw [← hD2_c, h0, mul_zero])
    have hmul_d := MvPolynomial.degreeOf_mul_eq (n := (1 : Fin 4)) hθ_irr.ne_zero hcq_ne
    rw [hD2_c] at hmul_d
    have h2d : ((2 : Poly4) * MvPolynomial.pderiv 1 θ).degreeOf 1 ≤ (MvPolynomial.pderiv 1 θ).degreeOf 1 := by
      rw [show (2 : Poly4) = MvPolynomial.C (2 : BaseField) from rfl]
      exact (MvPolynomial.degreeOf_mul_le 1 _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add])
    omega
  refine ⟨hcap_D2, hndvd, fun γ _ hθ0 => ?_⟩
  have hd := congrArg dX hθ0
  rw [Koala7000.StaticDiff.dX_zero, dX_eval, Fin.sum_univ_four] at hd
  have hp2 : MvPolynomial.pderiv 2 θ = 0 := by
    ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
    by_cases hm : m + Finsupp.single 2 1 ∈ θ.support
    · have := hE0 _ hm; simp at this
    · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
  have hd3 : dX (jetPoint M F γ 3) = 0 := dX_C (algebraMap K L (M.label γ))
  have hd0 : dX (jetPoint M F γ 0) = jetPoint M F γ 1 :=
    Koala7000.StaticDiff.dX_algebraMap (liftPoly (F.scalar γ))
  have hd1 : dX (jetPoint M F γ 1) = 2 * jetPoint M F γ 2 := by
    have h1 := Koala7000.StaticDiff.dX_algebraMap (liftPoly (F.scalar γ)).derivative
    have h2 := congrArg (algebraMap (Polynomial L) BaseField) (Koala7000.StaticDiff.two_mul_hasse2 (liftPoly (F.scalar γ)))
    simpa [jetPoint, map_mul, map_ofNat] using h1.trans h2.symm
  rw [hp2, hd3, hd0, hd1] at hd
  simp only [map_zero, zero_mul, mul_zero, add_zero] at hd
  unfold D2
  simp only [map_add, map_mul, map_ofNat, MvPolynomial.eval_X]
  linear_combination hd

lemma cofactor_pow_bounds {k : ℕ} (hk : 2 ≤ k) {θ : Source2}
    (hθ1 : Koala7000.Anchor25Q.IsOnePole θ) (hθne : θ ≠ 0) :
    ∀ (n D w u A W : ℕ) (Q : Source2),
      Koala7000.Anchor25Q.IsOnePole Q → Q ≠ 0 →
      θ ^ n * Q ∈ Koala7000.Plucker.TriWeightedAmbient D w w u A 0 k W →
      n * (Koala7000.Anchor25Q.exactCaps k θ).1 ≤ D ∧
      n * (Koala7000.Anchor25Q.exactCaps k θ).2.1 ≤ w ∧
      n * (Koala7000.Anchor25Q.exactCaps k θ).2.2.1 ≤ u ∧
      n * (Koala7000.Anchor25Q.exactCaps k θ).2.2.2.1 ≤ A ∧
      n * (Koala7000.Anchor25Q.exactCaps k θ).2.2.2.2 < W := by
  rcases hcaps : Koala7000.Anchor25Q.exactCaps k θ with ⟨d, r, h, a, H⟩
  intro n
  induction n with
  | zero =>
    intro D w u A W Q hQ1 hQne hmem
    simp only [zero_mul, Nat.zero_le, true_and]
    rw [pow_zero, one_mul] at hmem
    by_contra hW0; have hWz : W = 0 := by omega
    apply hQne
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a0; apply MvPolynomial.ext; intro s
    change coeffAt2 Q e a0 s = 0
    exact hmem e a0 s (fun hc => by
      have hW' := hc.2.2
      rw [hWz, zero_add] at hW'
      simp only [Koala6971.Order2.grade2, Koala6971.Order2.jetOrder2, Fin.sum_univ_three] at hW'
      have h2k : (e 0 + e 1 + e 2) * 2 ≤ (e 0 + e 1 + e 2) * k := Nat.mul_le_mul_left _ hk
      omega)
  | succ n ih =>
    intro D w u A W Q hQ1 hQne hmem
    have hmul : θ * (θ ^ n * Q) ∈ Koala7000.Plucker.TriWeightedAmbient D w w u A 0 k W := by
      rwa [← mul_assoc, ← pow_succ']
    have h1p_rest : Koala7000.Anchor25Q.IsOnePole (θ ^ n * Q) := by
      have h1p_pow : ∀ m, Koala7000.Anchor25Q.IsOnePole (θ ^ m) := by
        intro m; induction m with
        | zero =>
          rw [pow_zero, show (1 : Source2) = Koala7000.Anchor25Q.ofPoly4 1 from (map_one _).symm]
          exact Koala7000.Anchor25Q.isOnePole_ofPoly4 1
        | succ m ihm => rw [pow_succ]; exact Koala7000.Anchor25Q.isOnePole_mul ihm hθ1
      exact Koala7000.Anchor25Q.isOnePole_mul (h1p_pow n) hQ1
    have hne_rest : θ ^ n * Q ≠ 0 := mul_ne_zero (pow_ne_zero n hθne) hQne
    have hstep := Koala7000.Anchor25Q.cofactor_mem_triWeightedAmbient hk hθ1 hθne h1p_rest hne_rest hmul
    rw [hcaps] at hstep
    obtain ⟨hd, hr, hh, ha, hH, hmem_rest⟩ := hstep
    obtain ⟨hdn, hrn, hhn, han, hHn⟩ := ih (D - d) (w - r) (u - h) (A - a) (W - H) Q hQ1 hQne hmem_rest
    dsimp only at hdn hrn hhn han hHn ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; omega

lemma exists_primitive_source2_of_poly4 {θ : Poly4} (hθ_ne : θ ≠ 0) :
    ∃ (θ0 : Source2) (c : BaseField),
      c ≠ 0 ∧ Koala7000.Anchor25Q.IsOnePole θ0 ∧ Koala7000.Anchor25Q.IsPrimitiveX θ0 ∧
      sourceToPoly4 θ0 = MvPolynomial.C c * θ := by
  classical
  let inc : Polynomial L →+* BaseField := algebraMap (Polynomial L) BaseField
  have hclear : ∀ S : Finset (Fin 4 →₀ ℕ),
      ∃ (d : Polynomial L) (Q0 : MvPolynomial (Fin 4) (Polynomial L)),
        d ≠ 0 ∧ ∀ m ∈ S, inc d * θ.coeff m = inc (Q0.coeff m) := by
    intro S; induction S using Finset.induction_on with
    | empty => exact ⟨1, 0, one_ne_zero, fun _ h => by simp at h⟩
    | insert m0 S hm0 ih =>
      obtain ⟨d1, Q1, hd1, h1⟩ := ih
      obtain ⟨a0, b0, hb0_mem, hq0⟩ := IsFractionRing.div_surjective (A := Polynomial L) (θ.coeff m0)
      have hb0 : b0 ≠ 0 := nonZeroDivisors.ne_zero hb0_mem
      refine ⟨d1 * b0, MvPolynomial.C b0 * Q1 + MvPolynomial.monomial m0 (d1 * a0 - b0 * Q1.coeff m0),
        mul_ne_zero hd1 hb0, fun m hm => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hmS
      · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_left rfl]
        have hba : inc b0 * θ.coeff m = inc a0 := by
          rw [← hq0, mul_div_cancel₀ _ ((map_ne_zero_iff inc (IsFractionRing.injective (Polynomial L) BaseField)).mpr hb0)]
        simp only [map_mul, map_add, map_sub]; linear_combination inc d1 * hba
      · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
          ite_eq_right (fun h : m0 = m => hm0 (h ▸ hmS)), add_zero, map_mul, map_mul]
        linear_combination inc b0 * h1 m hmS
  obtain ⟨d, Q0, hd_ne, hQ0⟩ := hclear θ.support
  let Q1 : MvPolynomial (Fin 4) (Polynomial L) := ∑ m ∈ θ.support, MvPolynomial.monomial m (Q0.coeff m)
  have hQ1_eq : MvPolynomial.map inc Q1 = MvPolynomial.C (inc d) * θ := by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    dsimp only [Q1]; rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ θ.support
    · rw [Finset.sum_eq_single m (fun _ _ h => ite_eq_right h) (fun h => (h hm).elim), ite_eq_left rfl, hQ0 m hm]
    · rw [Finset.sum_eq_zero fun m' hm' => ite_eq_right (fun h : m' = m => hm (h ▸ hm')), map_zero,
        MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  have hQ1_ne : Q1 ≠ 0 := fun h0 => mul_ne_zero
    ((map_ne_zero_iff MvPolynomial.C (MvPolynomial.C_injective (Fin 4) BaseField)).mpr
      ((map_ne_zero_iff inc (IsFractionRing.injective (Polynomial L) BaseField)).mpr hd_ne)) hθ_ne
    (by rw [← hQ1_eq, h0, map_zero])
  let g : Polynomial L := Q1.support.gcd fun m => Q1.coeff m
  have hg_ne : g ≠ 0 := by
    obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hQ1_ne
    intro h0
    have hdvd : g ∣ Q1.coeff m0 := Finset.gcd_dvd hm0
    rw [h0, zero_dvd_iff] at hdvd
    exact MvPolynomial.mem_support_iff.mp hm0 hdvd
  have hdiv_all : ∀ m ∈ Q1.support, ∃ r : Polynomial L, Q1.coeff m = g * r := fun m hm => Finset.gcd_dvd hm
  choose rOf hrOf using hdiv_all
  let Q2 : MvPolynomial (Fin 4) (Polynomial L) := ∑ m ∈ Q1.support.attach, MvPolynomial.monomial m.1 (rOf m.1 m.2)
  have hQ1_fac : Q1 = MvPolynomial.C g * Q2 := by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul]
    conv_rhs => dsimp only [Q2]; rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ Q1.support
    · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun a _ h => ite_eq_right fun heq => h (Subtype.ext heq))
        (fun h => (h (Finset.mem_attach _ _)).elim), ite_eq_left rfl, hrOf m hm]
    · rw [Finset.sum_eq_zero fun a _ => ite_eq_right fun (heq : a.1 = m) => hm (heq ▸ a.2), mul_zero,
        MvPolynomial.notMem_support_iff.mp hm]
  have hQ2_prim : ∀ q : Polynomial L, Irreducible q → ∃ m, ¬ (q ∣ Q2.coeff m) := by
    intro q hq_irr; by_contra! hall
    have hqg_dvd : q * g ∣ g := by
      refine Finset.dvd_gcd fun m hm => ?_
      obtain ⟨r, hr⟩ := hall m
      have hcm : Q1.coeff m = g * Q2.coeff m := by rw [hQ1_fac, MvPolynomial.coeff_C_mul]
      exact ⟨r, by rw [hcm, hr]; ring⟩
    obtain ⟨u, hu⟩ := hqg_dvd
    have h1 : q * u = 1 := mul_right_cancel₀ hg_ne (by linear_combination hu.symm)
    exact hq_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨u, h1⟩)
  let θ0 : Source2 := Koala7000.Anchor25Q.ofPoly4 Q2
  have hθ0_1p : Koala7000.Anchor25Q.IsOnePole θ0 := Koala7000.Anchor25Q.isOnePole_ofPoly4 Q2
  have hto4 : Koala7000.Anchor25Q.toPoly4 θ0 = Q2 := Koala7000.Anchor25Q.toPoly4_ofPoly4 Q2
  have hθ0_prim : Koala7000.Anchor25Q.IsPrimitiveX θ0 := by
    refine ⟨fun h0 => hQ1_ne (by rw [hQ1_fac, ← hto4, h0, map_zero, mul_zero]), fun q hq_irr ⟨R, hR⟩ => ?_⟩
    obtain ⟨m, hm_ndvd⟩ := hQ2_prim q hq_irr
    apply hm_ndvd
    rw [← hto4, hR, MvPolynomial.coeff_C_mul]
    exact dvd_mul_right q (R.coeff m)
  have hg_inc_ne : inc g ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective (Polynomial L) BaseField)).mpr hg_ne
  have hd_inc_ne : inc d ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective (Polynomial L) BaseField)).mpr hd_ne
  refine ⟨θ0, inc d / inc g, div_ne_zero hd_inc_ne hg_inc_ne, hθ0_1p, hθ0_prim, ?_⟩
  unfold sourceToPoly4; rw [hto4]
  have hmap_fac : MvPolynomial.map inc Q1 = MvPolynomial.C (inc g) * MvPolynomial.map inc Q2 := by
    rw [hQ1_fac, map_mul, MvPolynomial.map_C]
  rw [hQ1_eq] at hmap_fac
  have hC_ne : MvPolynomial.C (inc g) ≠ (0 : Poly4) :=
    (map_ne_zero_iff MvPolynomial.C (MvPolynomial.C_injective (Fin 4) BaseField)).mpr hg_inc_ne
  apply mul_left_cancel₀ hC_ne
  rw [← hmap_fac, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hg_inc_ne]

def bankCap (bk : ℕ × ℕ × ℕ × ℕ) : Class4 :=
  ((bk.1, bk.2.1, bk.2.2.1, bk.2.1), bk.2.2.2)

lemma chamber4_bankCap {bk : ℕ × ℕ × ℕ × ℕ}
    (hu : 2 * bk.2.2.1 ≤ bk.2.1) (hd : bk.2.1 ≤ bk.1) :
    Chamber4 (bankCap bk).1 := by
  unfold Chamber4 bankCap
  dsimp only
  omega

/-- A seed derivative cancels modulo a product of distinct moving factors. -/
def CancelZ (p : Poly4) : Prop :=
  ∀ lhs0, p ∣ lhs0 * hasseZ4 1 p → p ∣ lhs0

theorem cancelZ_prime {p : Poly4} (hp : Irreducible p)
    (hpos : 1 ≤ p.degreeOf 3) (hlt : p.degreeOf 3 < p7000) : CancelZ p := by
  intro lhs0 hx
  exact (hp.prime.dvd_or_dvd hx).resolve_right (prime_not_dvd_hasse hp hpos hlt)

theorem cancelZ_scale {p : Poly4} (hp : CancelZ p) {c : BaseField}
    (hc : c ≠ 0) : CancelZ (MvPolynomial.C c * p) := by
  intro lhs0 hx
  rw [Koala7000.FloorBeforeFrob.hasseZ4_mul_of_isZFree 1 (Koala7000.StaticDiff.isZFree_C c),
    mul_left_comm lhs0] at hx
  have hc' : (MvPolynomial.C c : Poly4) ≠ 0 :=
    (map_ne_zero_iff MvPolynomial.C (MvPolynomial.C_injective (Fin 4) BaseField)).mpr hc
  obtain ⟨u,hu⟩ := hx
  rw [mul_assoc] at hu
  obtain ⟨v,hv⟩ := hp lhs0 ⟨u, mul_left_cancel₀ hc' hu⟩
  refine ⟨MvPolynomial.C c⁻¹ * v, ?_⟩
  rw [hv, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

theorem hasseZ4_mul_one (p q : Poly4) :
    hasseZ4 1 (p * q) = p * hasseZ4 1 q + hasseZ4 1 p * q := by
  rw [hasseZ4_mul, show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} from by decide]
  simp [hasseZ4_zero]

private lemma cancelZ_no_left {p q : Poly4}
    (hp : Irreducible p) (hcan : CancelZ p) (hpq : ¬ p ∣ q) :
    ¬ p ∣ hasseZ4 1 (p * q) := by
  rw [hasseZ4_mul_one]
  intro h
  have hn : p ∣ hasseZ4 1 p * q := (dvd_add_right (dvd_mul_right _ _)).mp h
  rw [mul_comm] at hn
  exact hpq (hcan q hn)

theorem cancelZ_pair {p q : Poly4} (hp : Irreducible p) (hq : Irreducible q)
    (hpq : ¬ p ∣ q) (hqp : ¬ q ∣ p) (h1 : CancelZ p) (h2 : CancelZ q) :
    CancelZ (p * q) := by
  intro lhs0 hx
  have hp' := cancelZ_no_left hp h1 hpq
  have hq' := cancelZ_no_left hq h2 hqp
  rw [mul_comm q p] at hq'
  obtain ⟨u,hu⟩ := (hp.prime.dvd_or_dvd ((dvd_mul_right p q).trans hx)).resolve_right hp'
  have hd := (hq.prime.dvd_or_dvd ((dvd_mul_left q p).trans hx)).resolve_right hq'
  rw [hu] at hd
  obtain ⟨v,hv⟩ := (hq.prime.dvd_or_dvd hd).resolve_left hqp
  exact ⟨v, by rw [hu, hv, mul_assoc]⟩


end
end Koala7000.Cascade26A
