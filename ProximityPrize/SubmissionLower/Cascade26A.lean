import ProximityPrize.SubmissionLower.EarlyFee7022
import ProximityPrize.SubmissionLower.ThetaCharge7020
import ProximityPrize.SubmissionLower.StageStrip7020
import ProximityPrize.SubmissionLower.MiddleBanks7000
import ProximityPrize.SubmissionLower.Anchor25Q

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 56000
set_option backward.isDefEq.respectTransparency false

/-!
# Reverse cofactor assignment with reserved terminal degrees

For KoalaBear 70.23, the middle windows cover overheads 1058 through 3600.
Each narrow terminal factor contributes one unit to the third coordinate.
In a high window any two such factors admit a product anchor, so at most one
lacks a generic partner. Factors of degree at least six contribute at least
five more units of ordinary degree than the basic unit.

The cascade first determines the terminal set and the resulting lower bounds
on its total degrees. It reserves those degrees before charging the static
surfaces, the first cofactor pair and the later stages. The tier-A terminal
comparison excludes the same narrow factors. The estimates telescope over
the stage index, leaving a price checked for each feasible terminal choice.
-/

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
  cap4OfRow chamber4_cap4OfRow chamber4_max leCap4_max_left leCap4_max_right Support4Cap HasCap4 hasCap4_mono hasCap4_add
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
open Koala7000.MiddleBanks (BankRow WindowCert MiddleBanksData win qRow21 eRow22 eOrder22)
open Koala7014.CascadePair (eAxis coord5 pairGuardsIBool cascade_pair_bound_E pairGuardsBool pairRatesNat pairMatInt
  Cstat_mono_mid cpConst_mono_mid cascade_pair_bound cascade_pair_bound_mat)
open Koala7014.ReverseCheck (rowClass4 curOfOnes curOfOnes_zero curOfOnes_succ
  rawRate prefixMax prefixMax_zero prefixMax_succ rawRate_le_prefixMax prefixMax_mono
  fixedCostNat provBaseNat qHat chamber4_qHat leCap4_qHat leCap4_qHat_le
  isHiWindow tierABank tierB1Bank tierB2Bank tierB1Max tierB2Max tierHiExc max20 bank20 guard20 price20 small20 large20 guards20 guards21 rates21 stagePartner20 increment20 cEnd20 splitW s0cap s1cap
  tierPartnerCap chamber4_tierPartnerCap termParams termExcessAux le_termExcessAux
  Branch19 AllCharges19 phase19 reserve19 carrier19 chamber_carrier19 le_carrier19 jointTerm19 terminalFee19
  termExcessNat penCoord reverseExpr reverseGuardsBool comparison priceAt qHat_antitone cutLevel cutPoint
  badCap badCap_chamber badCap_ge secondGuards secondRate earlyMatrix22
  eClass22 eCommon22 earlyGuards22 earlyMat22 diffMat22 diffRate22 diffBound22 earlyExtra22)
open scoped Polynomial BigOperators Pointwise

noncomputable section

/-! ### Section 1: Exact 5-Cap Algebra and Hasse Divisibility Transport -/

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

/-! ### Section 2: Moving Slope Fallback (`D2`) and Adaptive four-tier `Anchor25Q` Partners -/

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

private lemma cofactor_pow_bounds {k : ℕ} (hk : 2 ≤ k) {θ : Source2}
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

private lemma exists_primitive_source2_of_poly4 {θ : Poly4} (hθ_ne : θ ≠ 0) :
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

/-- Common preparation for terminal `Anchor25Q` partner extraction: pulls `θ^9 ∣ P8` and `θ^2 ∣ P9`
to a primitive 1-pole `θ0 : Source2` matching `exactClass4 θ` on `(d, w, u, a)`. -/
private lemma prep_anchor25q_source2 {k : ℕ} (hk2 : 2 ≤ k)
    {D8 w8 t8 u8 A8 W8 D9 w9 t9 u9 A9 W9 : ℕ} {P8 P9 : Source2}
    (hP8_ne : P8 ≠ 0) (hP8_amb : P8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 t8 u8 A8 0 k W8)
    (hP9_ne : P9 ≠ 0) (hP9_amb : P9 ∈ Koala7000.Plucker.TriWeightedAmbient D9 w9 t9 u9 A9 0 k W9)
    {θ : Poly4} (hθne : θ ≠ 0)
    (hdvd8 : θ ^ 9 ∣ sourceToPoly4 P8) (hdvd9 : θ ^ 2 ∣ sourceToPoly4 P9) :
    ∃ (θ0 : Source2) (c : BaseField),
      c ≠ 0 ∧ Koala7000.Anchor25Q.IsOnePole θ0 ∧ Koala7000.Anchor25Q.IsPrimitiveX θ0 ∧
      (Irreducible θ → Irreducible (sourceToPoly4 θ0)) ∧ sourceToPoly4 θ0 = MvPolynomial.C c * θ ∧
      (Koala7000.Anchor25Q.exactCaps k θ0).1 = (exactClass4 θ).1.1 ∧
      (Koala7000.Anchor25Q.exactCaps k θ0).2.1 = (exactClass4 θ).1.2.2.2 ∧
      (Koala7000.Anchor25Q.exactCaps k θ0).2.2.1 = (exactClass4 θ).1.2.2.1 ∧
      (Koala7000.Anchor25Q.exactCaps k θ0).2.2.2.1 = (exactClass4 θ).2 ∧
      9 * (Koala7000.Anchor25Q.exactCaps k θ0).1 ≤ D8 ∧
      9 * (Koala7000.Anchor25Q.exactCaps k θ0).2.1 ≤ w8 ∧
      9 * (Koala7000.Anchor25Q.exactCaps k θ0).2.2.1 ≤ u8 ∧
      2 * (Koala7000.Anchor25Q.exactCaps k θ0).2.2.2.1 ≤ A9 ∧
      9 * (Koala7000.Anchor25Q.exactCaps k θ0).2.2.2.2 < W8 := by
  obtain ⟨θ0, c, hc_ne, hθ0_1p, hθ0_prim, hθ0_eq⟩ := exists_primitive_source2_of_poly4 hθne
  have hP8_1p : Koala7000.Anchor25Q.IsOnePole P8 :=
    Koala7000.Anchor25Q.isOnePole_of_rect (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hP8_amb)
  have hP9_1p : Koala7000.Anchor25Q.IsOnePole P9 :=
    Koala7000.Anchor25Q.isOnePole_of_rect (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hP9_amb)
  have hθ0_ne' : sourceToPoly4 θ0 ≠ 0 := by
    rw [hθ0_eq]
    exact mul_ne_zero ((map_ne_zero_iff MvPolynomial.C (MvPolynomial.C_injective (Fin 4) BaseField)).mpr hc_ne) hθne
  have hθ0_irr : Irreducible θ → Irreducible (sourceToPoly4 θ0) := by
    intro hθ_irr
    rw [hθ0_eq]
    refine ⟨fun hu => hθ_irr.not_isUnit (isUnit_of_mul_isUnit_right hu), fun a b hab => ?_⟩
    have h1 : θ = (MvPolynomial.C c⁻¹ * a) * b := by
      have := congrArg (MvPolynomial.C c⁻¹ * ·) hab
      simpa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne] using this
    rcases hθ_irr.isUnit_or_isUnit h1 with hu1 | hu2
    · left; exact isUnit_of_mul_isUnit_right hu1
    · right; exact hu2
  have hθ0_ne : θ0 ≠ 0 := fun h0 => hθ0_ne' (by rw [h0]; simp [sourceToPoly4])
  have hpull : ∀ n : ℕ, ∀ M0 : Source2, Koala7000.Anchor25Q.IsOnePole M0 →
      θ ^ n ∣ sourceToPoly4 M0 →
      ∃ Q : Source2, Koala7000.Anchor25Q.IsOnePole Q ∧ M0 = θ0 ^ n * Q := by
    intro n M0 hM1 hd_raw
    have hd_0 : (sourceToPoly4 θ0) ^ n ∣ sourceToPoly4 M0 := by
      obtain ⟨q, hq⟩ := hd_raw
      refine ⟨MvPolynomial.C (c ^ n)⁻¹ * q, ?_⟩
      rw [hq, hθ0_eq, mul_pow, ← map_pow]
      calc θ ^ n * q = (MvPolynomial.C (c ^ n) * MvPolynomial.C (c ^ n)⁻¹) * (θ ^ n * q) := by
            rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero n hc_ne), map_one, one_mul]
        _ = MvPolynomial.C (c ^ n) * θ ^ n * (MvPolynomial.C (c ^ n)⁻¹ * q) := by ring
    clear hd_raw
    induction n generalizing M0 with
    | zero => exact ⟨M0, hM1, by simp⟩
    | succ n ih =>
      have hd1 : sourceToPoly4 θ0 ∣ sourceToPoly4 M0 := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans hd_0
      obtain ⟨Q1, hQ1_1p, hM0_eq⟩ := Koala7000.Anchor25Q.gauss_lemma_onePole hθ0_1p hM1 hθ0_prim hd1
      have hdn : (sourceToPoly4 θ0) ^ n ∣ sourceToPoly4 Q1 := by
        obtain ⟨q, hq⟩ := hd_0
        have hmap : sourceToPoly4 M0 = sourceToPoly4 θ0 * sourceToPoly4 Q1 := by
          rw [hM0_eq]; unfold sourceToPoly4; rw [map_mul, map_mul]
        rw [hmap, pow_succ', mul_assoc] at hq
        exact ⟨q, mul_left_cancel₀ hθ0_ne' hq⟩
      obtain ⟨Q2, hQ2_1p, hQ1_eq⟩ := ih Q1 hQ1_1p hdn
      exact ⟨Q2, hQ2_1p, by rw [hM0_eq, hQ1_eq, pow_succ', mul_assoc]⟩
  obtain ⟨Q8, hQ8_1p, hP8_fac⟩ := hpull 9 P8 hP8_1p hdvd8
  obtain ⟨Q9, hQ9_1p, hP9_fac⟩ := hpull 2 P9 hP9_1p hdvd9
  have hQ8_ne : Q8 ≠ 0 := fun h0 => hP8_ne (by rw [hP8_fac, h0, mul_zero])
  have hQ9_ne : Q9 ≠ 0 := fun h0 => hP9_ne (by rw [hP9_fac, h0, mul_zero])
  have hP8_amb' : θ0 ^ 9 * Q8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 w8 u8 A8 0 k W8 := by
    intro e a s hcond; rw [← hP8_fac]
    exact hP8_amb e a s fun hc => hcond ⟨⟨hc.1.1, by have := hc.1.2.2.2; omega, hc.1.2.2.1, hc.1.2.2.2⟩, hc.2.1, hc.2.2⟩
  have hP9_amb' : θ0 ^ 2 * Q9 ∈ Koala7000.Plucker.TriWeightedAmbient D9 w9 w9 u9 A9 0 k W9 := by
    intro e a s hcond; rw [← hP9_fac]
    exact hP9_amb e a s fun hc => hcond ⟨⟨hc.1.1, by have := hc.1.2.2.2; omega, hc.1.2.2.1, hc.1.2.2.2⟩, hc.2.1, hc.2.2⟩
  obtain ⟨h9d, h9r, h9h, _, h9H⟩ := cofactor_pow_bounds hk2 hθ0_1p hθ0_ne 9 D8 w8 u8 A8 W8 Q8 hQ8_1p hQ8_ne hP8_amb'
  obtain ⟨_, _, _, h2a, _⟩ := cofactor_pow_bounds hk2 hθ0_1p hθ0_ne 2 D9 w9 u9 A9 W9 Q9 hQ9_1p hQ9_ne hP9_amb'
  have hsupp_eq : (sourceToPoly4 θ0).support = θ.support := by
    rw [hθ0_eq]; ext m; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
    exact ⟨right_ne_zero_of_mul, fun h => mul_ne_zero hc_ne h⟩
  have hsupp4 : (Koala7000.Anchor25Q.toPoly4 θ0).support = θ.support := by
    rw [← hsupp_eq]; unfold sourceToPoly4; ext m
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).symm
  have hsup_match : ∀ (f4 : (Fin 4 →₀ ℕ) → ℕ) (f5 : (Fin 5 →₀ ℕ) → ℕ),
      (∀ m5 : Fin 5 →₀ ℕ, f5 m5 = f4 (Finsupp.equivFunOnFinite.symm ![m5 0, m5 1, m5 2, m5 3])) →
      (∀ (m4 : Fin 4 →₀ ℕ) (a : ℕ), f4 m4 = f5 (Finsupp.equivFunOnFinite.symm ![m4 0, m4 1, m4 2, m4 3, a])) →
      (Koala7000.Anchor25Q.toPoly5 θ0).support.sup f5 = θ.support.sup f4 := fun f4 f5 h54 h45 => by
    apply le_antisymm
    · refine Finset.sup_le fun m5 hm5 => ?_
      let m4 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m5 0, m5 1, m5 2, m5 3]
      have hm4 : m4 ∈ θ.support := by
        rw [← hsupp4, MvPolynomial.mem_support_iff]; intro h0
        have ha0 := congrArg (fun p : Polynomial L => p.coeff (m5 4)) h0
        rw [Polynomial.coeff_zero, Koala7000.Anchor25Q.coeff_toPoly4 hθ0_1p] at ha0
        rw [MvPolynomial.mem_support_iff, Koala7000.Anchor25Q.coeff_toPoly5 hθ0_1p] at hm5
        exact hm5 (by simpa [m4] using ha0)
      rw [h54 m5]; exact Finset.le_sup (f := f4) hm4
    · refine Finset.sup_le fun m4 hm4 => ?_
      rw [← hsupp4, MvPolynomial.mem_support_iff] at hm4
      obtain ⟨a, ha⟩ : ∃ a, ((Koala7000.Anchor25Q.toPoly4 θ0).coeff m4).coeff a ≠ 0 := by
        by_contra! hall; exact hm4 (Polynomial.ext hall)
      let m5 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m4 0, m4 1, m4 2, m4 3, a]
      have hm5 : m5 ∈ (Koala7000.Anchor25Q.toPoly5 θ0).support := by
        rw [MvPolynomial.mem_support_iff, Koala7000.Anchor25Q.coeff_toPoly5 hθ0_1p]
        rw [Koala7000.Anchor25Q.coeff_toPoly4 hθ0_1p] at ha
        simpa [m5] using ha
      rw [h45 m4 a]; exact Finset.le_sup (f := f5) hm5
  refine ⟨θ0, c, hc_ne, hθ0_1p, hθ0_prim, hθ0_irr, hθ0_eq, ?_, ?_, ?_, ?_, h9d, h9r, h9h, h2a, h9H⟩
  · exact hsup_match (fun s => s 0 + s 1 + s 2) (fun s => s 0 + s 1 + s 2) (fun _ => rfl) (fun _ _ => rfl)
  · exact hsup_match (fun s => s 1 + 2 * s 2) (fun s => s 1 + 2 * s 2) (fun _ => rfl) (fun _ _ => rfl)
  · exact hsup_match (fun s => s 2) (fun s => s 2) (fun _ => rfl) (fun _ _ => rfl)
  · rw [exactClass4, MvPolynomial.degreeOf_eq_sup]
    exact hsup_match (fun s => s 3) (fun s => s 3) (fun _ => rfl) (fun _ _ => rfl)

/-- **Terminal Moving Positive-`E` Partner (LO Band `1058 ≤ m ≤ 2550`):**
Wraps `Anchor25Q.anchor_25q_lo_7014`, returning a coprime 4-cap partner of cap
`tierPartnerCap (tierBankLo d w u) (exactClass4 θ)` with zero exception polynomials. -/
theorem anchor25q_partner_of_posE_prime_lo {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1058 ≤ M.overhead) (hhi : M.overhead ≤ 2550)
    {D8 w8 t8 u8 A8 W8 D9 w9 t9 u9 A9 W9 : ℕ} {P8 P9 : Source2}
    (hP8_ne : P8 ≠ 0) (hP8_amb : P8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 t8 u8 A8 0 (b7000 + M.overhead.toNat) W8)
    (hP9_ne : P9 ≠ 0) (hP9_amb : P9 ∈ Koala7000.Plucker.TriWeightedAmbient D9 w9 t9 u9 A9 0 (b7000 + M.overhead.toNat) W9)
    (hD8 : D8 / 9 ≤ 29) (hw8 : w8 / 9 ≤ 9) (hu8 : u8 / 9 ≤ 4) (hA9 : A9 / 2 ≤ 398) (hW8 : (W8 - 1) / 9 ≤ 3970000)
    {θ : Poly4} (hθ_irr : Irreducible θ)
    (hu_pos : 1 ≤ (exactClass4 θ).1.2.2.1) (ha_pos : 1 ≤ (exactClass4 θ).2)
    (hdvd8 : θ ^ 9 ∣ sourceToPoly4 P8) (hdvd9 : θ ^ 2 ∣ sourceToPoly4 P9) :
    let bk := Koala7000.Anchor25Q.tierBankLo M.overhead.toNat (exactClass4 θ).1.1 (exactClass4 θ).1.2.2.2 (exactClass4 θ).1.2.2.1
    ∃ G4 : Poly4,
      ¬ (θ ∣ G4) ∧
      HasCap4 G4 (tierPartnerCap bk (exactClass4 θ)) ∧
      ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) θ = 0 →
        MvPolynomial.eval (jetPoint M F γ) G4 = 0 := by
  have hk2 : 2 ≤ b7000 + M.overhead.toNat := by unfold b7000; omega
  obtain ⟨θ0, c, hc_ne, hθ0_1p, hθ0_prim, hθ0_irr, hθ0_eq, hsd, hsw, hsu, hsa, h9d, h9r, h9h, h2a, h9H⟩ :=
    prep_anchor25q_source2 hk2 hP8_ne hP8_amb hP9_ne hP9_amb hθ_irr.ne_zero hdvd8 hdvd9
  have hb_eq : Koala7000.Anchor25QCert.b7000 = b7000 := rfl
  obtain ⟨G, _, hG_1p, hG_ndvd, hG_amb, hG_van⟩ :=
    Koala7000.Anchor25Q.anchor_25q_lo_7014 M F hlo hhi hθ0_1p hθ0_prim (hθ0_irr hθ_irr)
      (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
      (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
  dsimp only
  refine ⟨sourceToPoly4 G, ?_, ?_, ?_⟩
  · intro ⟨q, hq⟩
    apply hG_ndvd
    exact ⟨MvPolynomial.C c⁻¹ * q, by
      change sourceToPoly4 G = sourceToPoly4 θ0 * (MvPolynomial.C c⁻¹ * q)
      rw [hq, hθ0_eq]
      calc θ * q = (MvPolynomial.C c * MvPolynomial.C c⁻¹) * (θ * q) := by
            rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
        _ = MvPolynomial.C c * θ * (MvPolynomial.C c⁻¹ * q) := by ring⟩
  · have hG_cap := hasCap4_of_sourceToPoly4_tight
      (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hG_amb)
    change HasCap4 (sourceToPoly4 G)
      (((let bk0 := Koala7000.Anchor25Q.tierBankLo M.overhead.toNat
            (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).1
            (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1
            (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.1
         (bk0.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).1,
          min (bk0.2.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1)
              (bk0.2.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1),
          bk0.2.2.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.1,
          min (bk0.2.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1)
              ((bk0.2.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1) +
               (bk0.2.2.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.1)))),
        (Koala7000.Anchor25Q.tierBankLo M.overhead.toNat
            (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).1
            (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1
            (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.1).2.2.2 +
          (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.2.1 - 1)) at hG_cap
    rw [hsd, hsw, hsu, hsa] at hG_cap
    refine hasCap4_mono ?_ hG_cap
    unfold tierPartnerCap leClass4 leCap4
    dsimp only
    exact ⟨⟨le_rfl, min_le_left _ _, le_rfl, min_le_left _ _⟩, Nat.sub_le _ _⟩
  · intro γ hγ hθ0
    have hev0 : evalAt2 θ0 (M.label γ) (F.scalar γ) = 0 := by
      apply IsFractionRing.injective (Polynomial L) BaseField
      rw [map_zero, ← aeval_jetPoint_sourceToPoly4 M F γ hθ0_1p, hθ0_eq]
      change MvPolynomial.eval (jetPoint M F γ) (MvPolynomial.C c * θ) = 0
      rw [map_mul, hθ0, mul_zero]
    have hGv := hG_van γ hγ hev0
    change MvPolynomial.aeval (jetPoint M F γ) (sourceToPoly4 G) = 0
    rw [aeval_jetPoint_sourceToPoly4 M F γ hG_1p, hGv, map_zero]

/-- Divisibility by a primitive multiple can be tested after removing the
first Hasse derivative. This condition works for products of distinct
moving factors as well as individual primes. -/
def MovingCancel (θ : Poly4) : Prop :=
  ∀ c : BaseField, c ≠ 0 → ∀ m : Poly4, MvPolynomial.C c * θ ∣
    m * hasseZ4 1 (MvPolynomial.C c * θ) → MvPolynomial.C c * θ ∣ m

private lemma not_dvd_moving_deriv {θ : Poly4} (hi : Irreducible θ)
    (ha : 1 ≤ θ.degreeOf 3) (hp : θ.degreeOf 3 < p7000) :
    ¬ θ ∣ hasseZ4 1 θ := by
  intro h
  have hd := pow_dvd_of_forall_hasseZ4_dvd hi ha hp 1 θ (by
    intro r hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · rw [hasseZ4_zero]
    · exact h)
  rw [show 1 + 1 = (2 : ℕ) by decide, sq] at hd
  have h' : θ * θ ∣ θ * 1 := by simpa using hd
  exact hi.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hi.ne_zero).mp h'))

theorem moving_cancel_two {α β : Poly4} (ha : Irreducible α) (hb : Irreducible β)
    (hab : ¬ α ∣ β) (hba : ¬ β ∣ α)
    (ha1 : 1 ≤ α.degreeOf 3) (ha2 : α.degreeOf 3 < p7000)
    (hb1 : 1 ≤ β.degreeOf 3) (hb2 : β.degreeOf 3 < p7000) :
    MovingCancel (α * β) := by
  intro c hc m h
  have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [Koala7000.FloorBeforeFrob.hasseZ4_mul_of_isZFree 1 (Koala7000.StaticDiff.isZFree_C c),
    hasseZ4_mul, hanti, Finset.sum_pair (by decide), hasseZ4_zero, hasseZ4_zero] at h
  exact Koala7000.Anchor25Q.cancel_two_moving
    ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C) ha.prime hb.prime hab hba
    (not_dvd_moving_deriv ha ha1 ha2) (not_dvd_moving_deriv hb hb1 hb2) m h

theorem anchor25q_partner_of_posE_cancel_hi {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 2551 ≤ M.overhead) (hhi : M.overhead ≤ 3600)
    {D8 w8 t8 u8 A8 W8 D9 w9 t9 u9 A9 W9 : ℕ} {P8 P9 : Source2}
    (hP8_ne : P8 ≠ 0) (hP8_amb : P8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 t8 u8 A8 0 (b7000 + M.overhead.toNat) W8)
    (hP9_ne : P9 ≠ 0) (hP9_amb : P9 ∈ Koala7000.Plucker.TriWeightedAmbient D9 w9 t9 u9 A9 0 (b7000 + M.overhead.toNat) W9)
    (hD8 : D8 / 9 ≤ 34) (hw8 : w8 / 9 ≤ 11) (hu8 : u8 / 9 ≤ 5) (hA9 : A9 / 2 ≤ 398) (hW8 : (W8 - 1) / 9 ≤ 4770000)
    {θ : Poly4} (hθne : θ ≠ 0) (hcancel : θ.degreeOf 3 < p7000 → MovingCancel θ)
    (hu_pos : 1 ≤ (exactClass4 θ).1.2.2.1) (ha_pos : 1 ≤ (exactClass4 θ).2)
    (hdvd8 : θ ^ 9 ∣ sourceToPoly4 P8) (hdvd9 : θ ^ 2 ∣ sourceToPoly4 P9) :
    let d := (exactClass4 θ).1.1
    let r := (exactClass4 θ).1.2.2.2
    let h := (exactClass4 θ).1.2.2.1
    let a := (exactClass4 θ).2
    let bk := Koala7000.Anchor25Q.tierBankHi M.overhead.toNat d r h
    ∃ (Vs : Finset Poly4) (G4 : Poly4),
      Vs.card ≤ (if r = 2 ∧ h = 1 ∧ d ≤ 5 then 2 else 0) ∧
      (∀ V ∈ Vs, V ≠ 0 ∧ HasCap4 V ((d, 0, 0, 0), a)) ∧
      ¬ (θ ∣ G4) ∧
      HasCap4 G4 (tierPartnerCap bk (exactClass4 θ)) ∧
      ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) θ = 0 →
        (∃ V ∈ Vs, MvPolynomial.eval (jetPoint M F γ) V = 0) ∨
        MvPolynomial.eval (jetPoint M F γ) G4 = 0 := by
  classical
  have hk2 : 2 ≤ b7000 + M.overhead.toNat := by unfold b7000; omega
  obtain ⟨θ0, c, hc_ne, hθ0_1p, hθ0_prim, _, hθ0_eq, hsd, hsw, hsu, hsa, h9d, h9r, h9h, h2a, h9H⟩ :=
    prep_anchor25q_source2 hk2 hP8_ne hP8_amb hP9_ne hP9_amb hθne hdvd8 hdvd9
  have hb_eq : Koala7000.Anchor25QCert.b7000 = b7000 := rfl
  obtain ⟨Vs0, G, hVs_card, hVs_spec, _, hG_1p, hG_ndvd, hG_amb, hG_van⟩ :=
    Koala7000.Anchor25Q.anchor_25q_hi_cancel M F hlo hhi hθ0_1p hθ0_prim (by
      change ∀ m, sourceToPoly4 θ0 ∣ m * sourceToPoly4 (sourceHasse2 0 1 θ0) → sourceToPoly4 θ0 ∣ m
      rw [sourceToPoly4_sourceHasse2_zero hθ0_1p, hθ0_eq]
      exact hcancel (by
        change (exactClass4 θ).2 < p7000
        unfold p7000
        omega) c hc_ne)
      (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
      (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
  dsimp only
  refine ⟨Vs0.image sourceToPoly4, sourceToPoly4 G, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    change Vs0.card ≤ (if (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1 = 2 ∧
        (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.1 = 1 ∧
        (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).1 ≤ 5 then 2 else 0) at hVs_card
    rw [hsd, hsw, hsu] at hVs_card; exact hVs_card
  · intro V hV
    obtain ⟨V0, hV0, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨hV0_ne, hV0_1p, hV0_supp⟩ := hVs_spec V0 hV0
    change ∀ (e : Fin 3 →₀ ℕ) (b0 : ℕ) (s : Fin 2 →₀ ℕ), coeffAt2 V0 e b0 s ≠ 0 →
      e 0 ≤ (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).1 ∧
      e 1 = 0 ∧ e 2 = 0 ∧
      s 0 ≤ (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.2.1 at hV0_supp
    rw [hsd, hsa] at hV0_supp
    constructor
    · intro h0; apply hV0_ne
      have h4 : Koala7000.Anchor25Q.toPoly4 V0 = 0 :=
        MvPolynomial.map_injective (algebraMap (Polynomial L) BaseField)
          (IsFractionRing.injective (Polynomial L) BaseField) (by simpa [sourceToPoly4] using h0)
      rw [← Koala7000.Anchor25Q.ofPoly4_toPoly4 hV0_1p, h4, map_zero]
    · intro m hm
      rw [sourceToPoly4, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
      have hne4 : (Koala7000.Anchor25Q.toPoly4 V0).coeff m ≠ 0 := fun h0 => hm (by simp [h0])
      obtain ⟨b0, hb0⟩ : ∃ b0, ((Koala7000.Anchor25Q.toPoly4 V0).coeff m).coeff b0 ≠ 0 := by
        by_contra! hall; exact hne4 (Polynomial.ext hall)
      rw [Koala7000.Anchor25Q.coeff_toPoly4 hV0_1p] at hb0
      obtain ⟨hd0, he1, he2, hs0⟩ := hV0_supp _ b0 _ hb0
      simp only [Support4Cap, Set.mem_setOf_eq, Koala7000.Plucker.jetMon3_zero,
        Koala7000.Plucker.jetMon3_one, Koala7000.Plucker.jetMon3_two, Finsupp.single_eq_same] at hd0 he1 he2 hs0 ⊢
      refine ⟨hs0, by omega, by omega, by omega, by omega⟩
  · intro ⟨q, hq⟩
    apply hG_ndvd
    exact ⟨MvPolynomial.C c⁻¹ * q, by
      change sourceToPoly4 G = sourceToPoly4 θ0 * (MvPolynomial.C c⁻¹ * q)
      rw [hq, hθ0_eq]
      calc θ * q = (MvPolynomial.C c * MvPolynomial.C c⁻¹) * (θ * q) := by
            rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
        _ = MvPolynomial.C c * θ * (MvPolynomial.C c⁻¹ * q) := by ring⟩
  · have hG_cap := hasCap4_of_sourceToPoly4_tight
      (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hG_amb)
    change HasCap4 (sourceToPoly4 G)
      (((let bk0 := Koala7000.Anchor25Q.tierBankHi M.overhead.toNat
            (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).1
            (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1
            (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.1
         (bk0.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).1,
          min (bk0.2.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1)
              (bk0.2.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1),
          bk0.2.2.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.1,
          min (bk0.2.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1)
              ((bk0.2.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1) +
               (bk0.2.2.1 + (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.1)))),
        (Koala7000.Anchor25Q.tierBankHi M.overhead.toNat
            (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).1
            (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1
            (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.1).2.2.2 +
          (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.2.1 - 1)) at hG_cap
    rw [hsd, hsw, hsu, hsa] at hG_cap
    refine hasCap4_mono ?_ hG_cap
    unfold tierPartnerCap leClass4 leCap4
    dsimp only
    exact ⟨⟨le_rfl, min_le_left _ _, le_rfl, min_le_left _ _⟩, Nat.sub_le _ _⟩
  · intro γ hγ hθ0
    have hev0 : evalAt2 θ0 (M.label γ) (F.scalar γ) = 0 := by
      apply IsFractionRing.injective (Polynomial L) BaseField
      rw [map_zero, ← aeval_jetPoint_sourceToPoly4 M F γ hθ0_1p, hθ0_eq]
      change MvPolynomial.eval (jetPoint M F γ) (MvPolynomial.C c * θ) = 0
      rw [map_mul, hθ0, mul_zero]
    rcases hG_van γ hγ hev0 with ⟨V0, hV0, hV0_z⟩ | hGv
    · left
      refine ⟨sourceToPoly4 V0, Finset.mem_image_of_mem _ hV0, ?_⟩
      change MvPolynomial.aeval (jetPoint M F γ) (sourceToPoly4 V0) = 0
      rw [aeval_jetPoint_sourceToPoly4 M F γ (hVs_spec V0 hV0).2.1, hV0_z, map_zero]
    · right
      change MvPolynomial.aeval (jetPoint M F γ) (sourceToPoly4 G) = 0
      rw [aeval_jetPoint_sourceToPoly4 M F γ hG_1p, hGv, map_zero]

/-- **Terminal Moving Positive-`E` Partner (HI Band `2551 ≤ m ≤ 3600`):**
Wraps `Anchor25Q.anchor_25q_hi_7014`, returning `Vs` (at most `2` nonzero moving-value exception
polynomials of cap `((d, 0, 0, 0), a)` when `w = 2 ∧ u = 1 ∧ d ≤ 5`, else empty) and a coprime
4-cap partner `G4` of cap `tierPartnerCap (tierBankHi M.overhead.toNat d w u) (exactClass4 θ)`. -/
theorem anchor25q_partner_of_posE_prime_hi {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 2551 ≤ M.overhead) (hhi : M.overhead ≤ 3600)
    {D8 w8 t8 u8 A8 W8 D9 w9 t9 u9 A9 W9 : ℕ} {P8 P9 : Source2}
    (hP8_ne : P8 ≠ 0) (hP8_amb : P8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 t8 u8 A8 0 (b7000 + M.overhead.toNat) W8)
    (hP9_ne : P9 ≠ 0) (hP9_amb : P9 ∈ Koala7000.Plucker.TriWeightedAmbient D9 w9 t9 u9 A9 0 (b7000 + M.overhead.toNat) W9)
    (hD8 : D8 / 9 ≤ 34) (hw8 : w8 / 9 ≤ 11) (hu8 : u8 / 9 ≤ 5) (hA9 : A9 / 2 ≤ 398) (hW8 : (W8 - 1) / 9 ≤ 4770000)
    {θ : Poly4} (hθ_irr : Irreducible θ)
    (hu_pos : 1 ≤ (exactClass4 θ).1.2.2.1) (ha_pos : 1 ≤ (exactClass4 θ).2)
    (hdvd8 : θ ^ 9 ∣ sourceToPoly4 P8) (hdvd9 : θ ^ 2 ∣ sourceToPoly4 P9) :
    let d := (exactClass4 θ).1.1
    let r := (exactClass4 θ).1.2.2.2
    let h := (exactClass4 θ).1.2.2.1
    let a := (exactClass4 θ).2
    let bk := Koala7000.Anchor25Q.tierBankHi M.overhead.toNat d r h
    ∃ (Vs : Finset Poly4) (G4 : Poly4),
      Vs.card ≤ (if r = 2 ∧ h = 1 ∧ d ≤ 5 then 2 else 0) ∧
      (∀ V ∈ Vs, V ≠ 0 ∧ HasCap4 V ((d, 0, 0, 0), a)) ∧
      ¬ (θ ∣ G4) ∧
      HasCap4 G4 (tierPartnerCap bk (exactClass4 θ)) ∧
      ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) θ = 0 →
        (∃ V ∈ Vs, MvPolynomial.eval (jetPoint M F γ) V = 0) ∨
        MvPolynomial.eval (jetPoint M F γ) G4 = 0 := by
  refine anchor25q_partner_of_posE_cancel_hi M F hlo hhi hP8_ne hP8_amb hP9_ne
    hP9_amb hD8 hw8 hu8 hA9 hW8 hθ_irr.ne_zero ?_ hu_pos ha_pos hdvd8 hdvd9
  intro hp c hc m hm
  have hc' : IsUnit (MvPolynomial.C c : Poly4) := (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
  rw [Koala7000.FloorBeforeFrob.hasseZ4_mul_of_isZFree 1 (Koala7000.StaticDiff.isZFree_C c),
    mul_left_comm m (MvPolynomial.C c)] at hm
  have h := (hθ_irr.prime.dvd_or_dvd ((mul_dvd_mul_iff_left hc'.ne_zero).mp hm)).resolve_right
    (not_dvd_moving_deriv hθ_irr ha_pos hp)
  simpa only [one_mul] using mul_dvd_mul (show MvPolynomial.C c ∣ (1 : Poly4) from hc'.dvd) h

/-- An anchor for a pair has width at least four and gives a proper partner for at least one factor. -/
theorem paired_anchor {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 2551 ≤ M.overhead) (hhi : M.overhead ≤ 3600)
    {D8 w8 t8 u8 A8 W8 D9 w9 t9 u9 A9 W9 : ℕ} {P8 P9 : Source2}
    (hP8_ne : P8 ≠ 0) (hP8_amb : P8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 t8 u8 A8 0 (b7000 + M.overhead.toNat) W8)
    (hP9_ne : P9 ≠ 0) (hP9_amb : P9 ∈ Koala7000.Plucker.TriWeightedAmbient D9 w9 t9 u9 A9 0 (b7000 + M.overhead.toNat) W9)
    (hD8 : D8 / 9 ≤ 34) (hw8 : w8 / 9 ≤ 11) (hu8 : u8 / 9 ≤ 5) (hA9 : A9 / 2 ≤ 398) (hW8 : (W8 - 1) / 9 ≤ 4770000)
    {α β : Poly4} (ha : Irreducible α) (hb : Irreducible β)
    (hab : ¬ α ∣ β) (hba : ¬ β ∣ α)
    (ha1 : 1 ≤ (exactClass4 α).2) (hb1 : 1 ≤ (exactClass4 β).2)
    {A : ℕ} (hA : A ≤ 398)
    (hadeg : (exactClass4 α).2 + (exactClass4 β).2 ≤ A)
    (hda : (exactClass4 α).1.1 ≤ 11) (hdb : (exactClass4 β).1.1 ≤ 11)
    (hwa : 2 ≤ (exactClass4 α).1.2.2.2) (hwa' : (exactClass4 α).1.2.2.2 ≤ 3)
    (hwb : 2 ≤ (exactClass4 β).1.2.2.2) (hwb' : (exactClass4 β).1.2.2.2 ≤ 3)
    (hua : (exactClass4 α).1.2.2.1 = 1) (hub : (exactClass4 β).1.2.2.1 = 1)
    (hdvd8 : (α * β) ^ 9 ∣ sourceToPoly4 P8) (hdvd9 : (α * β) ^ 2 ∣ sourceToPoly4 P9)
    (bk : ℕ × ℕ × ℕ × ℕ)
    (hbk : ∀ d ≤ 22, ∀ r, 4 ≤ r → r ≤ 6 → Koala7000.Anchor25Q.tierBankHi M.overhead.toNat d r 2 = bk) :
    ∃ G : Poly4, HasCap4 G (tierPartnerCap bk ((22, 6, 2, 6), A)) ∧
      ((¬ α ∣ G) ∨ (¬ β ∣ G)) ∧
      ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) α = 0 ∨
        MvPolynomial.eval (jetPoint M F γ) β = 0 →
          MvPolynomial.eval (jetPoint M F γ) G = 0 := by
  classical
  have heq := exactClass4_mul ha.ne_zero hb.ne_zero
  have hpos : 1 ≤ (exactClass4 (α * β)).2 := by
    rw [heq]; dsimp only [addClass4]; omega
  have hp : (exactClass4 (α * β)).2 ≤ A := by
    rw [heq]; exact hadeg
  have hu : (exactClass4 (α * β)).1.2.2.1 = 2 := by
    rw [heq]; dsimp only [addClass4, addCap4]; omega
  have hw : 4 ≤ (exactClass4 (α * β)).1.2.2.2 ∧ (exactClass4 (α * β)).1.2.2.2 ≤ 6 := by
    rw [heq]; dsimp only [addClass4, addCap4]; omega
  have hd : (exactClass4 (α * β)).1.1 ≤ 22 := by
    rw [heq]; exact Nat.add_le_add hda hdb
  have hac : (exactClass4 α).2 < p7000 := by unfold p7000; omega
  have hbc : (exactClass4 β).2 < p7000 := by unfold p7000; omega
  obtain ⟨Vs, G, hVs, _, hn, hc, hv⟩ :=
    anchor25q_partner_of_posE_cancel_hi M F hlo hhi hP8_ne hP8_amb hP9_ne hP9_amb
      hD8 hw8 hu8 hA9 hW8 (mul_ne_zero ha.ne_zero hb.ne_zero)
      (fun _ => moving_cancel_two ha hb hab hba ha1 hac hb1 hbc)
      (by omega) hpos hdvd8 hdvd9
  have hem : Vs = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [if_neg (fun h => by have := h.1; omega)] at hVs
    exact Nat.eq_zero_of_le_zero hVs
  rw [hu, hbk _ hd _ hw.1 hw.2] at hc
  refine ⟨G, hasCap4_mono ?_ hc, Koala7000.Anchor25Q.one_cheap_cut hb.prime hba hn, ?_⟩
  · unfold tierPartnerCap leClass4 leCap4
    dsimp only
    omega
  · intro γ hγ hz
    rcases hv γ hγ (by rw [map_mul]; exact mul_eq_zero.mpr hz) with ⟨V, hV, _⟩ | hvG
    · rw [hem] at hV
      exact (Finset.notMem_empty V hV).elim
    · exact hvG

/-- Only one narrow prime needs an individual charge when every distinct
pair admits a cut at the common price. -/
theorem sum_charges_one_exception {ι : Type*} (B : Finset ι)
    (cost base : ι → ℚ) {R : ℚ} (hn : 0 ≤ R)
    (hind : ∀ i ∈ B, cost i ≤ base i + R)
    (hpair : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → cost i ≤ base i ∨ cost j ≤ base j) :
    ∑ i ∈ B, cost i ≤ (∑ i ∈ B, base i) + R := by
  classical
  by_cases h : ∀ i ∈ B, cost i ≤ base i
  · exact (Finset.sum_le_sum h).trans (le_add_of_nonneg_right hn)
  push Not at h
  obtain ⟨i, hi, hbad⟩ := h
  have hrest : ∑ j ∈ B.erase i, cost j ≤ ∑ j ∈ B.erase i, base j := by
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hne, hjB⟩ := Finset.mem_erase.mp hj
    exact (hpair i hi j hjB (Ne.symm hne)).resolve_left (not_le.mpr hbad)
  rw [← Finset.add_sum_erase B cost hi, ← Finset.add_sum_erase B base hi]
  linarith only [hrest, hind i hi]

/-- A terminal prime admits a proper auxiliary equation within the generic cap. -/
def HasPartner {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (C : Class4) (θ : Poly4) : Prop :=
  ∃ G : Poly4, HasCap4 G C ∧ ¬ θ ∣ G ∧
    ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) θ = 0 →
      MvPolynomial.eval (jetPoint M F γ) G = 0

/-- The terminal prime set for which the generic cap fails has at most one
member, provided all profiles have width at most three and degree at most eleven. -/
theorem terminal_bad_card_le_one {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 2551 ≤ M.overhead) (hhi : M.overhead ≤ 3600)
    {D8 w8 t8 u8 A8 W8 D9 w9 t9 u9 A9 W9 : ℕ} {P8 P9 : Source2}
    (hP8_ne : P8 ≠ 0) (hP8_amb : P8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 t8 u8 A8 0 (b7000 + M.overhead.toNat) W8)
    (hP9_ne : P9 ≠ 0) (hP9_amb : P9 ∈ Koala7000.Plucker.TriWeightedAmbient D9 w9 t9 u9 A9 0 (b7000 + M.overhead.toNat) W9)
    (hD8 : D8 / 9 ≤ 34) (hw8 : w8 / 9 ≤ 11) (hu8 : u8 / 9 ≤ 5) (hA9 : A9 / 2 ≤ 398) (hW8 : (W8 - 1) / 9 ≤ 4770000)
    (B : Finset Poly4) (A : ℕ) (hA : A ≤ 398)
    (hirr : ∀ α ∈ B, Irreducible α)
    (hnorm : ∀ α ∈ B, ∀ β ∈ B, Associated α β → α = β)
    (hsum : ∑ α ∈ B, (exactClass4 α).2 ≤ A)
    (hpos : ∀ α ∈ B, 1 ≤ (exactClass4 α).2)
    (hclass : ∀ α ∈ B, (exactClass4 α).1.1 ≤ 11 ∧
      2 ≤ (exactClass4 α).1.2.2.2 ∧ (exactClass4 α).1.2.2.2 ≤ 3 ∧
      (exactClass4 α).1.2.2.1 = 1)
    (hprod : ∀ (S : Finset Poly4) (m : ℕ) (G : Poly4), S ⊆ B →
      (∀ θ ∈ S, θ ^ m ∣ G) → (∏ θ ∈ S, θ ^ m) ∣ G)
    (hdvd8 : ∀ θ ∈ B, θ ^ 9 ∣ sourceToPoly4 P8)
    (hdvd9 : ∀ θ ∈ B, θ ^ 2 ∣ sourceToPoly4 P9)
    (bk : ℕ × ℕ × ℕ × ℕ)
    (hbk : ∀ d ≤ 22, ∀ r, 4 ≤ r → r ≤ 6 → Koala7000.Anchor25Q.tierBankHi M.overhead.toNat d r 2 = bk)
    (hbad : ∀ θ ∈ B, ¬ HasPartner M F (tierPartnerCap bk ((22, 6, 2, 6), A)) θ) :
    B.card ≤ 1 := by
  classical
  have hnd : ∀ α ∈ B, ∀ β ∈ B, α ≠ β → ¬ α ∣ β := by
    rintro α ha β hb hne ⟨v, hv⟩
    have hu : IsUnit v := ((hirr _ hb).isUnit_or_isUnit hv).resolve_left (hirr _ ha).not_isUnit
    exact hne (hnorm _ ha _ hb ⟨hu.unit, hv.symm⟩)
  apply Finset.card_le_one.mpr
  intro α ha β hb
  by_contra hne
  have hsub : ({α, β} : Finset Poly4) ⊆ B := by
    intro θ hθ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl <;> assumption
  have hdeg := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun θ _ _ => Nat.zero_le (exactClass4 θ).2)).trans hsum
  rw [Finset.sum_pair hne] at hdeg
  have hmul : ∀ (m : ℕ) (G : Poly4), (∀ θ ∈ B, θ ^ m ∣ G) → (α * β) ^ m ∣ G := by
    intro m G hd
    rw [mul_pow]
    have hv := hprod _ m G hsub (fun θ hθ => hd θ (hsub hθ))
    rwa [Finset.prod_pair hne] at hv
  obtain ⟨hda, hwa, hwa', hua⟩ := hclass α ha
  obtain ⟨hdb, hwb, hwb', hub⟩ := hclass β hb
  obtain ⟨G, hc, hn, hv⟩ := paired_anchor M F hlo hhi hP8_ne hP8_amb hP9_ne hP9_amb
    hD8 hw8 hu8 hA9 hW8 (hirr α ha) (hirr β hb) (hnd _ ha _ hb hne)
    (hnd _ hb _ ha (Ne.symm hne)) (hpos _ ha) (hpos _ hb) hA hdeg hda hdb
    hwa hwa' hwb hwb' hua hub (hmul _ _ hdvd8) (hmul _ _ hdvd9) bk hbk
  rcases hn with h | h
  · exact hbad α ha ⟨G, hc, h, fun γ hγ hz => hv γ hγ (Or.inl hz)⟩
  · exact hbad β hb ⟨G, hc, h, fun γ hγ hz => hv γ hγ (Or.inr hz)⟩

/-! ### Section 3: Main Theorem `cascade_reverse_bound` (Stage-1 Reverse Assignment + four-tier Terminal) -/

/-- Find the least stage `j ∈ {2..9}` satisfying `P j`, or `10` (terminal) if none. -/
private def stageOf10 (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  if P 2 then 2 else if P 3 then 3 else if P 4 then 4 else if P 5 then 5
  else if P 6 then 6 else if P 7 then 7 else if P 8 then 8 else if P 9 then 9 else 10

private lemma stageOf10_bounds (P : ℕ → Prop) [DecidablePred P] :
    2 ≤ stageOf10 P ∧ stageOf10 P ≤ 10 := by
  unfold stageOf10; split_ifs <;> omega

private lemma stageOf10_killed {P : ℕ → Prop} [DecidablePred P] {s : ℕ}
    (hs2 : 2 ≤ s) (hs9 : s ≤ 9) (heq : stageOf10 P = s) : P s := by
  unfold stageOf10 at heq
  split_ifs at heq with h2 h3 h4 h5 h6 h7 h8 h9 <;> subst heq <;> first | assumption | omega

private lemma stageOf10_not_killed {P : ℕ → Prop} [DecidablePred P] {m : ℕ}
    (hm2 : 2 ≤ m) (hm9 : m ≤ 9) (hlt : m < stageOf10 P) : ¬ P m := by
  unfold stageOf10 at hlt
  split_ifs at hlt with h2 h3 h4 h5 h6 h7 h8 h9
  all_goals
    (have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
     rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | omega)

private lemma residual_bound (uB n0 n1 n2 n3 n4 e0 e1 e2 e3 e4 E x0 x1 x2 x3 x4 : ℕ)
    (h0 : x0 ≤ n0 - uB) (h1 : x1 ≤ n1 - uB) (h2 : x2 ≤ n2 - uB)
    (h3 : x3 ≤ n3 - 2 * uB) (h4 : x4 ≤ n4 - uB) (hu : uB ≤ n2)
    (hem : uB = n2 → x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0) :
    uB * E + (e0 * x0 + e1 * x1 + e2 * x2 + e3 * x3 + e4 * x4) ≤
      max (n2 * E) (Koala7014.ReverseCheck.termExcessAux n0 n1 n2 n3 n4 e0 e1 e2 e3 e4 E (n2 - 1)) := by
  by_cases h : uB = n2
  · obtain ⟨z0, z1, z2, z3, z4⟩ := hem h
    apply le_max_of_le_left
    simp only [h, z0, z1, z2, z3, z4, Nat.mul_zero, Nat.add_zero, le_refl]
  · apply le_max_of_le_right
    have he : uB ≤ n2 - 1 := by omega
    refine le_trans ?_ (le_termExcessAux he)
    have m0 := Nat.mul_le_mul_left e0 h0
    have m1 := Nat.mul_le_mul_left e1 h1
    have m2 := Nat.mul_le_mul_left e2 h2
    have m3 := Nat.mul_le_mul_left e3 h3
    have m4 := Nat.mul_le_mul_left e4 h4
    omega


/-- If an irreducible belongs to a stage but not to its terminal subset, it
can spend only the capacity left by that subset. -/
private lemma residual_class19 {B S : Finset Poly4} {q : Class4} {R : Cap4}
    (hb : ∀ i : Fin 4, coord5 (R, 0) i.castSucc ≤ ∑ θ ∈ B, coord5 (exactClass4 θ) i.castSucc)
    (hs : ∀ i : Fin 5, ∑ θ ∈ S, coord5 (exactClass4 θ) i ≤ coord5 q i)
    (hbs : B ⊆ S) {θ : Poly4} (hθ : θ ∈ S) (hθb : θ ∉ B) :
    leClass4 (exactClass4 θ) (carrier19 q R) := by
  classical
  have hx (i : Fin 4) : coord5 (exactClass4 θ) i.castSucc + coord5 (R, 0) i.castSucc ≤
      coord5 q i.castSucc := by
    refine (Nat.add_le_add_left (hb i) _).trans ?_
    rw [← Finset.sum_insert (f := fun ψ => coord5 (exactClass4 ψ) i.castSucc) hθb]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hθ hbs)
      (fun _ _ _ => Nat.zero_le _)).trans (hs i.castSucc)
  have ha : coord5 (exactClass4 θ) 4 ≤ coord5 q 4 :=
    (Finset.single_le_sum (fun ψ _ => Nat.zero_le (coord5 (exactClass4 ψ) 4)) hθ).trans (hs 4)
  exact le_carrier19 (chamber4_exactClass4 θ) (hx 0) (hx 1) (hx 2) (hx 3) ha

private lemma charge_eq19 {α : Type*} (B : Finset α) (P : α → Prop)
    [DecidablePred P] (E H : ℕ) :
    ∑ θ ∈ B, (if P θ then H else E) =
      (B.card - (B.filter P).card) * E + (B.filter P).card * H := by
  classical
  have he : ∀ θ, (if P θ then H else E) = (if P θ then H else 0) + (if ¬ P θ then E else 0) :=
    fun θ => by by_cases h : P θ <;> simp [h]
  simp only [he, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [add_comm]
  have hcard := Finset.card_filter_add_card_filter_not (s := B) P
  congr 2
  omega

private lemma bonus20 {α : Type*} (B : Finset α) (price a : α → ℕ) (E R : ℕ)
    (hE : ∑ θ ∈ B, price θ = E) (ha : ∑ θ ∈ B, a θ ≤ 398) :
    ∑ θ ∈ B, ((price θ : ℚ) + ((a θ : ℚ) - 1) * (R : ℚ) / 397) ≤ ((E + R : ℕ) : ℚ) := by
  classical
  have h : ∑ θ ∈ B, ((a θ : ℚ) - 1) ≤ 397 := by
    by_cases he : B = ∅
    · simp [he]
    have hb : (1 : ℚ) ≤ B.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    have hs : ∑ θ ∈ B, (a θ : ℚ) ≤ 398 := by exact_mod_cast ha
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith only [hb, hs]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum, hE, Nat.cast_add]
  refine add_le_add le_rfl ?_
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℚ) R)]

private lemma heavy_degree19 {α : Type*} (B : Finset α) (P : α → Prop)
    [DecidablePred P] (d : α → ℕ) (hd : ∀ θ ∈ B, 1 ≤ d θ) (hp : ∀ θ, P θ → 6 ≤ d θ) :
    B.card + 5 * (B.filter P).card ≤ ∑ θ ∈ B, d θ := by
  calc B.card + 5 * (B.filter P).card
      = ∑ θ ∈ B, (1 + 5 * (if P θ then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
        simp
    _ ≤ ∑ θ ∈ B, d θ := Finset.sum_le_sum fun θ h => by
      split
      · next hP => exact hp θ hP
      · exact hd θ h

private lemma carrier_width19 (q : Class4) (R : Cap4) :
    (carrier19 q R).1.2.2.2 ≤ q.1.2.2.2 := by
  unfold carrier19
  dsimp only
  split
  · exact le_rfl
  · exact (min_le_left _ _).trans (Nat.sub_le _ _)

private lemma residual_joint19 (W : WindowCert) (uB nh n0 n1 n2 n3 n4 e0 e1 e2 e3 e4 E H x0 x1 x2 x3 x4 : ℕ)
    (hz : W.tierCount = if isHiWindow W then uB else 0)
    (hn : W.tierHeavy ≤ nh)
    (heq : W.swap = false → isHiWindow W = true → W.tierHeavy = nh)
    (hnh : nh ≤ uB)
    (hn0 : isHiWindow W = false → nh = 0)
    (h0 : x0 ≤ n0 - (uB + 5 * nh)) (h1 : x1 ≤ n1 - uB) (h2 : x2 ≤ n2 - uB)
    (h3 : x3 ≤ n3 - 2 * uB) (h4 : x4 ≤ n4 - uB) (hu : uB ≤ n2)
    (hem : uB = n2 → x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0) :
    (uB - nh) * E + nh * H + increment20 W E H + (e0 * x0 + e1 * x1 + e2 * x2 + e3 * x3 + e4 * x4) ≤
      jointTerm19 (isHiWindow W) W.tierCount (reserve19 W).1 (terminalFee19 W E H)
        n0 n1 n2 n3 n4 e0 e1 e2 e3 e4 E := by
  unfold jointTerm19 reserve19 terminalFee19
  cases hhi : isHiWindow W
  · specialize hn0 hhi
    subst nh
    rw [show increment20 W E H = 0 by simp [increment20, hhi]]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at h0 ⊢
    exact residual_bound uB n0 n1 n2 n3 n4 e0 e1 e2 e3 e4 E _ _ _ _ _ h0 h1 h2 h3 h4 hu hem
  · simp only [hhi, ↓reduceIte] at hz
    simp only [↓reduceIte, hz]
    refine Nat.add_le_add (Nat.add_le_add_right ?_ _) ?_
    · cases hsw : W.swap
      · rw [heq hsw hhi]; simp
      · simp only [↓reduceIte]
        have hs : uB - W.tierHeavy = (uB - nh) + (nh - W.tierHeavy) := by omega
        rw [hs, Nat.add_mul, Nat.add_assoc]
        refine Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _)) ?_
        calc
          nh * H = (nh - W.tierHeavy) * H + W.tierHeavy * H := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hn]
          _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right _ _)) _
    split
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ h1))
        (Nat.mul_le_mul_left _ h2)) (Nat.mul_le_mul_left _ h3)) (Nat.mul_le_mul_left _ h4)
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hem (by omega)
      simp

private lemma generic_cap21 (m d r h : ℕ) (hn : ¬ (r ≤ 3 ∧ d ≤ 11)) :
    Koala7000.Anchor25Q.tierBankHi m d r h = (255, 82, 38, 1500000) := by
  unfold Koala7000.Anchor25Q.tierBankHi Koala7000.Anchor25QCert.tierBankHi
  by_cases hr : r = 2
  · simp [hr, show ¬ d ≤ 11 by omega, show d ≠ 6 by omega, show d ≠ 7 by omega, show d ≠ 5 by omega,
      show d ≠ 4 by omega, show d ≠ 3 by omega, show d ≠ 2 by omega, show ¬ d ≤ 2 by omega]
  · simp [hr, hn]

private lemma terminal_cap20 (W : WindowCert) (m : ℕ) (hlo : W.lo ≤ m) (hhi : m ≤ W.hi)
    (hg : guards20 W = true) (x : Class4) (hw : x.1.2.2.2 = 2) (hu : x.1.2.2.1 = 1)
    (hd : x.1.1 ≤ 7) (ha : x.2 ≤ 398) :
    leClass4 (tierPartnerCap (Koala7000.Anchor25Q.tierBankHi m x.1.1 x.1.2.2.2 x.1.2.2.1) x)
      (tierPartnerCap (bank20 W (max 3 x.1.1)) (max20 (max 3 x.1.1))) := by
  simp only [guards20, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨_, h33, h34, h35, h55, h70⟩ := hg
  have e33 : 3301 ≤ W.hi ↔ 3301 ≤ m := by omega
  have e34 : 3451 ≤ W.hi ↔ 3451 ≤ m := by omega
  have e35 : 3511 ≤ W.hi ↔ 3511 ≤ m := by omega
  have e55 : 3550 ≤ W.hi ↔ 3550 ≤ m := by omega
  have e70 : 3570 ≤ W.hi ↔ 3570 ≤ m := by omega
  simp only [Koala7000.Anchor25Q.tierBankHi, Koala7000.Anchor25QCert.tierBankHi,
    bank20, tierPartnerCap, max20, hw, hu, e33, e34, e35, e55, e70, true_and, leClass4, leCap4]
  have hcases : x.1.1 ≤ 2 ∨ x.1.1 = 3 ∨ x.1.1 = 4 ∨ x.1.1 = 5 ∨ x.1.1 = 6 ∨ x.1.1 = 7 := by omega
  rcases hcases with h | h | h | h | h | h
  · simp [show x.1.1 ≠ 6 by omega, show x.1.1 ≠ 7 by omega, show x.1.1 ≠ 5 by omega,
      show x.1.1 ≠ 4 by omega, show x.1.1 ≠ 3 by omega, h, max_eq_left (show x.1.1 ≤ 3 by omega)] <;>
      split_ifs <;> dsimp only <;> omega
  all_goals simp [h] <;> first | omega | (split_ifs <;> dsimp only <;> omega)

/-- Cover every high terminal profile of width at most three and degree at most
eleven. Two additional price indices suffice for all profiles outside the
ordinary degree-one through degree-seven width-two groups. -/
private lemma narrow_price23 (W : WindowCert) (m : ℕ) (hlo : W.lo ≤ m) (hhi : m ≤ W.hi)
    (hW : isHiWindow W = true) (hg : guards20 W = true) (hs : secondGuards W = true)
    (x : Class4) (hx : Chamber4 x.1) (hw : x.1.2.2.2 ≤ 3) (hu : x.1.2.2.1 = 1)
    (hd : x.1.1 ≤ 11) (ha : x.2 ≤ 398) :
    ∃ d : ℕ, 3 ≤ d ∧ guard20 W d = true ∧
      price20 W (cEnd20 W) d 1 ≤ (if 6 ≤ x.1.1 then (termParams W).2.2 else (termParams W).2.1) ∧
      leClass4 x (max20 d) ∧
      leClass4 (tierPartnerCap (Koala7000.Anchor25Q.tierBankHi m x.1.1 x.1.2.2.2 x.1.2.2.1) x)
        (tierPartnerCap (bank20 W d) (max20 d)) := by
  have ht := hx.2.2.1
  by_cases hc : x.1.2.2.2 = 2 ∧ x.1.1 ≤ 7
  · obtain ⟨h2, h7⟩ := hc
    obtain ⟨hg', hp⟩ := charge_comparison20 W (max 3 x.1.1) (le_max_left _ _)
      (max_le (by decide) h7) hW hg
    refine ⟨max 3 x.1.1, le_max_left _ _, hg', ?_, ?_, terminal_cap20 W m hlo hhi hg x h2 hu h7 ha⟩
    · have he : 6 ≤ max 3 x.1.1 ↔ 6 ≤ x.1.1 := by omega
      simpa only [he] using hp
    · simp only [leClass4, leCap4, max20, show max 3 x.1.1 ≠ 8 by omega,
        show ¬ 8 ≤ max 3 x.1.1 by omega, ↓reduceIte]
      omega
  have hb : Koala7000.Anchor25Q.tierBankHi m x.1.1 x.1.2.2.2 x.1.2.2.1 =
      (353, 112, 50, 1500000) := by
    unfold Koala7000.Anchor25Q.tierBankHi Koala7000.Anchor25QCert.tierBankHi
    by_cases h2 : x.1.2.2.2 = 2
    · simp [h2, hd, show x.1.1 ≠ 6 by omega, show x.1.1 ≠ 7 by omega,
        show x.1.1 ≠ 5 by omega, show x.1.1 ≠ 4 by omega, show x.1.1 ≠ 3 by omega,
        show x.1.1 ≠ 2 by omega, show ¬ x.1.1 ≤ 2 by omega]
    · simp [h2, hw, hd]
  have hhi' : 2551 ≤ W.hi := by
    have hv := hW
    unfold isHiWindow at hv
    rw [decide_eq_true_iff] at hv
    omega
  unfold secondGuards at hs
  rw [if_pos hhi'] at hs
  simp only [Bool.and_eq_true] at hs
  rw [hb]
  by_cases hd5 : x.1.1 ≤ 5
  · refine ⟨8, by decide, hs.2.1, ?_, ?_, ?_⟩
    · rw [if_neg (by omega : ¬ 6 ≤ x.1.1)]
      dsimp only [termParams]
      rw [ite_eq_left hW]
      exact le_max_right _ _
    · simp [leClass4, leCap4, max20] <;> omega
    · simp [tierPartnerCap, bank20, max20, leClass4, leCap4] <;> omega
  · refine ⟨11, by decide, hs.2.2, ?_, ?_, ?_⟩
    · rw [if_pos (by omega : 6 ≤ x.1.1)]
      dsimp only [termParams]
      rw [ite_eq_left hW]
      exact le_max_right _ _
    · simp [leClass4, leCap4, max20] <;> omega
    · simp [tierPartnerCap, bank20, max20, leClass4, leCap4] <;> omega

/-- On the exceptional divisors use the old matrix. The extra fee per axis
is the positive part of the difference, after contracting with the partner. -/
private lemma extra_rate22 (m n : Fin 5 → ℤ) (y : Class4) (b : ℤ) :
    ((∑ j, m j * (coord5 y j : ℤ) : ℤ) : ℚ) ≤
    ((max b (∑ j, n j * (coord5 y j : ℤ)) : ℤ) : ℚ) +
    ((max 0 (∑ j, (m j - n j) * (coord5 y j : ℤ)) : ℤ) : ℚ) := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [← Int.cast_add, Int.cast_le]
  have hh := le_max_right b (∑ j, n j * (coord5 y j : ℤ))
  have hd := le_max_right 0 ((∑ j, m j * (coord5 y j : ℤ)) - (∑ j, n j * (coord5 y j : ℤ)))
  omega

private theorem cascade_reverse_bound_aux {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1058 ≤ M.overhead) (hhi : M.overhead ≤ 3600)
    (h22J : IsolatedJet22JSpec7014)
    (V : WindowCert) (hsrc : AsymSource21 M F (qRow21 V.hi))
    (hesrc : AsymSource22 M F (eRow22 V.hi) (eOrder22 V.hi))
    (hW_lo : V.lo ≤ M.overhead.toNat) (hW_hi : M.overhead.toNat ≤ V.hi)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (P1 : Fin 10 → Source2) (hP1_ne : ∀ idx, P1 idx ≠ 0)
    (hP1_amb : ∀ idx, let r := V.ones idx;
      P1 idx ∈ Koala7000.Plucker.TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
        (r.S * T7000 + M.overhead.toNat * (r.D + r.w)))
    (hP1_zero : ∀ idx (γ : K), γ ∈ Γ → ∀ s ≤ (V.ones idx).g,
      evalAt2 (sourceHasse2 0 s (P1 idx)) (M.label γ) (F.scalar γ) = 0)
    {S0_stat S1_stat : Poly4} {H0' H1' : Poly5} {budget : ℕ}
    (hS0_ne : S0_stat ≠ 0) (hS0_Z : IsZFree S0_stat)
    (hS0_cap : HasCap4 S0_stat (s0cap V, 0))
    (hS0_wt : TrueWeightLT S0_stat (b7000 + M.overhead.toNat) p7000)
    (hS1_ne : S1_stat ≠ 0) (hS1_Z : IsZFree S1_stat)
    (hS1_cap : HasCap4 S1_stat (s1cap V, 0))
    (hS1_wt : TrueWeightLT S1_stat (b7000 + M.overhead.toNat) p7000)
    (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ V.h0.A)
    (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (cap4OfRow V.h0.D V.h0.w V.h0.t V.h0.u, V.h0.A))
    (hH1'_deg : H1'.natDegree ≤ V.h1.A)
    (hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) (cap4OfRow V.h1.D V.h1.w V.h1.t V.h1.u, V.h1.A))
    (hH0_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S0_stat ≠ 0 →
      MvPolynomial.eval (jetPoint M F γ) S1_stat ≠ 0 →
      ∀ r0 ≤ V.h0.g, ∀ r1 ≤ V.h0.g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hH1_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S1_stat ≠ 0 →
      ∀ r0 ≤ V.h1.g, ∀ r1 ≤ V.h1.g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0)
    (hcheck : AllCharges19 V budget) :
    Γ.card ≤ budget := by
  classical
  set kM := b7000 + M.overhead.toNat
  set kW := b7000 + V.hi
  set S0 := s0cap V
  set S1 := s1cap V
  set C0 := cap4OfRow V.h0.D V.h0.w V.h0.t V.h0.u
  set C1 := cap4OfRow V.h1.D V.h1.w V.h1.t V.h1.u
  set B0 := V.h0.A
  set g0 := V.h0.g
  set B1 := V.h1.A
  set g1 := V.h1.g
  set cur := curOfOnes V.ones
  set u0 := cur 0
  set u1 := cur ⟨1, by decide⟩
  set u9 := cur ⟨9, by decide⟩
  set q1 := cap4OfRow (V.ones 1).D (V.ones 1).w (V.ones 1).t (V.ones 1).u
  set A1 := (V.ones 1).A
  have hk_le : kM ≤ kW := Nat.add_le_add_left hW_hi b7000
  have hkM_lo : 131071 ≤ kM := by dsimp only [kM, b7000]; omega
  have hkM_hi : kM ≤ 134671 := by dsimp only [kM, b7000]; omega
  have hcs_mono : csConst kM ≤ csConst kW := by
    unfold csConst
    exact Nat.mul_le_mul (Nat.add_le_add_right hk_le 1) (Cstat_mono_mid hkM_lo hkM_hi hk_le)
  -- Step 1: Unpack all `reverseGuardsBool V = true` invariants.
  obtain ⟨n0, sw0, _, _, hcheck0⟩ := hcheck 0 0 le_rfl (Nat.zero_le _)
  let V0 := phase19 V 0 n0 sw0
  have hg_all : reverseGuardsBool V0 = true := hcheck0.1
  unfold reverseGuardsBool at hg_all
  rw [Bool.and_eq_true] at hg_all
  obtain ⟨hg_all, _⟩ := hg_all
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg_all
  rcases hg_all with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, ⟨hC0_ok, hS0_ok⟩⟩, ⟨hC1_ok, hS1_ok⟩⟩, hones_ch⟩, hW0_hi⟩, hones_g⟩, hA0_lt⟩, _⟩, hwin_bd⟩, h89_ok⟩,
      _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  dsimp only [V0, phase19] at hC0_ok hC1_ok hS0_ok hS1_ok hones_ch hW0_hi hones_g hA0_lt hwin_bd h89_ok
  have hC0_ch : Chamber4 C0 := chamber4_cap4OfRow hC0_ok.1 hC0_ok.2.1 hC0_ok.2.2.1 hC0_ok.2.2.2.1
  have hS0_ch : Chamber4 S0 := chamber4_cap4OfRow hS0_ok.1 hS0_ok.2.1 hS0_ok.2.2.1 hS0_ok.2.2.2.1
  have hC1_ch : Chamber4 C1 := chamber4_cap4OfRow hC1_ok.1 hC1_ok.2.1 hC1_ok.2.2.1 hC1_ok.2.2.2.1
  have hS1_ch : Chamber4 S1 := chamber4_cap4OfRow hS1_ok.1 hS1_ok.2.1 hS1_ok.2.2.1 hS1_ok.2.2.2.1
  have hrow_ch : ∀ j : Fin 10, Chamber4 (rowClass4 (V.ones j)).1 := fun j =>
    chamber4_cap4OfRow (hones_ch j).1 (hones_ch j).2.1 (hones_ch j).2.2.1 (hones_ch j).2.2.2.1
  have hrow_D_lt : ∀ j : Fin 10, (V.ones j).D < p7000 := fun j => (hones_ch j).2.2.2.2.1
  have hcur_ch : ∀ j : Fin 10, Chamber4 (cur j).1 := fun j => (hones_ch j).2.2.2.2.2
  have hcp_mono : cpConst kM ≤ cpConst kW := cpConst_mono_mid hkM_hi
  -- Step 2: Strip `Γ_s0 ∪ Γ_s1` via `static_surface_product_count`.
  let Γ_s0 : Finset K := Γ.filter fun γ => MvPolynomial.eval (jetPoint M F γ) S0_stat = 0
  let Γ_s1 : Finset K := Γ.filter fun γ => MvPolynomial.eval (jetPoint M F γ) S1_stat = 0
  let Γ_clean : Finset K := Γ \ (Γ_s0 ∪ Γ_s1)
  have hclean_H0 : ∀ γ ∈ Γ_clean, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0 := fun γ hγ => by
    have hmem := Finset.mem_sdiff.mp hγ
    exact hH0_van γ hmem.1
      (fun h0 => hmem.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem.1, h0⟩)))
      (fun h1 => hmem.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem.1, h1⟩)))
  have hclean_H1 : ∀ γ ∈ Γ_clean, ∀ r0 ≤ g1, ∀ r1 ≤ g1,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0 := fun γ hγ => by
    have hmem := Finset.mem_sdiff.mp hγ
    exact hH1_van γ hmem.1 fun h0 => hmem.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem.1, h0⟩))
  have hstat_s0 : (Γ_s0.card : ℚ) ≤ (cpConst kW : ℚ) * (S0.1 : ℚ) ^ 2 + (csConst kW : ℚ) * (J4 S0 : ℚ) := by
    have h1 := static_surface_product_count M F hlo hhi hS0_ch hS0_ok.2.2.2.2 hS0_ne hS0_cap hS0_wt
      (Finset.filter_subset _ _) (fun γ hγ => by rw [eval_staticJetPoint_eq_jetPoint M F γ hS0_Z]; exact (Finset.mem_filter.mp hγ).2)
    have hJnn : (0 : ℚ) ≤ (J4 S0 : ℚ) := by exact_mod_cast J4_nonneg hS0_ch
    have hcsQ : (csConst kM : ℚ) ≤ (csConst kW : ℚ) := by exact_mod_cast hcs_mono
    have hcpQ : (cpConst kM : ℚ) ≤ (cpConst kW : ℚ) := by exact_mod_cast hcp_mono
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right hcpQ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hcsQ hJnn))
  have hstat_s1 : (Γ_s1.card : ℚ) ≤ (cpConst kW : ℚ) * (S1.1 : ℚ) ^ 2 + (csConst kW : ℚ) * (J4 S1 : ℚ) := by
    have h1 := static_surface_product_count M F hlo hhi hS1_ch hS1_ok.2.2.2.2 hS1_ne hS1_cap hS1_wt
      (Finset.filter_subset _ _) (fun γ hγ => by rw [eval_staticJetPoint_eq_jetPoint M F γ hS1_Z]; exact (Finset.mem_filter.mp hγ).2)
    have hJnn : (0 : ℚ) ≤ (J4 S1 : ℚ) := by exact_mod_cast J4_nonneg hS1_ch
    have hcsQ : (csConst kM : ℚ) ≤ (csConst kW : ℚ) := by exact_mod_cast hcs_mono
    have hcpQ : (cpConst kM : ℚ) ≤ (cpConst kW : ℚ) := by exact_mod_cast hcp_mono
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right hcpQ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hcsQ hJnn))
  have hstat_union : ((Γ_s0 ∪ Γ_s1).card : ℚ) ≤
      (cpConst kW : ℚ) * ((S0.1 : ℚ) ^ 2 + (S1.1 : ℚ) ^ 2) +
      (csConst kW : ℚ) * ((J4 S0 : ℚ) + (J4 S1 : ℚ)) := by
    have hu : ((Γ_s0 ∪ Γ_s1).card : ℚ) ≤ (Γ_s0.card : ℚ) + (Γ_s1.card : ℚ) := by exact_mod_cast Finset.card_union_le _ _
    linarith only [hu, hstat_s0, hstat_s1]
  -- Step 3: Lift all 10 one-pole donors `P1 0..9` to `Poly4` and factor `F_one 0`.
  let F_one (j : Fin 10) : Poly4 := sourceToPoly4 (P1 j)
  have h1p_one : ∀ j : Fin 10, Koala7000.Anchor25Q.IsOnePole (P1 j) := fun j =>
    Koala7000.Anchor25Q.isOnePole_of_rect (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (hP1_amb j))
  have hcap_one : ∀ j : Fin 10, HasCap4 (F_one j) (rowClass4 (V.ones j)) := fun j => by
    have h0 := hasCap4_of_sourceToPoly4_tight
      (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (hP1_amb j))
    refine hasCap4_mono ?_ h0
    unfold rowClass4 cap4OfRow leClass4 leCap4
    exact ⟨⟨le_rfl, min_le_left _ _, le_rfl, le_rfl⟩, le_rfl⟩
  have hne_one : ∀ j : Fin 10, F_one j ≠ 0 := fun j h0 => hP1_ne j <| by
    have h4 : Koala7000.Anchor25Q.toPoly4 (P1 j) = 0 :=
      MvPolynomial.map_injective (algebraMap (Polynomial L) BaseField)
        (IsFractionRing.injective (Polynomial L) BaseField) (by simpa [F_one, sourceToPoly4] using h0)
    rw [← Koala7000.Anchor25Q.ofPoly4_toPoly4 (h1p_one j), h4, map_zero]
  have hvan_one : ∀ (j : Fin 10) (r : ℕ), r ≤ (V.ones j).g → ∀ γ ∈ Γ,
      MvPolynomial.eval (jetPoint M F γ) (hasseZ4 r (F_one j)) = 0 := fun j r hr γ hγ => by
    rw [← sourceToPoly4_sourceHasse2_zero (h1p_one j) r]
    change MvPolynomial.aeval (jetPoint M F γ) _ = 0
    rw [aeval_jetPoint_sourceToPoly4 M F γ (Koala7000.Anchor25Q.isOnePole_sourceHasse2_zero r (h1p_one j))]
    rw [hP1_zero j γ hγ r hr, map_zero]
  -- Deduplicated pairwise non-associate irreducible factors of `F_one 0`:
  obtain ⟨facs, hfacs_irr, hfacs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors (F_one 0) (hne_one 0)
  let normFac (p : Poly4) : Poly4 :=
    if h : ∃ q ∈ facs, Associated p q then Classical.choose h else p
  let Primes : Finset Poly4 := facs.toFinset.image normFac
  have hP_irr : ∀ θ ∈ Primes, Irreducible θ := fun θ hθ => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hθ
    have hex : ∃ q ∈ facs, Associated p q := ⟨p, Multiset.mem_toFinset.mp hp, Associated.refl p⟩
    dsimp only [normFac]; rw [dite_eq_left hex]
    exact (hfacs_irr _ (Classical.choose_spec hex).1).irreducible
  have hP_nonassoc : ∀ θ1 ∈ Primes, ∀ θ2 ∈ Primes, Associated θ1 θ2 → θ1 = θ2 := by
    intro θ1 h1 θ2 h2 hass
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp h2
    have hex1 : ∃ q ∈ facs, Associated p1 q := ⟨p1, Multiset.mem_toFinset.mp hp1, Associated.refl p1⟩
    have hex2 : ∃ q ∈ facs, Associated p2 q := ⟨p2, Multiset.mem_toFinset.mp hp2, Associated.refl p2⟩
    have ha1 : Associated p1 (normFac p1) := by dsimp only [normFac]; rw [dite_eq_left hex1]; exact (Classical.choose_spec hex1).2
    have ha2 : Associated p2 (normFac p2) := by dsimp only [normFac]; rw [dite_eq_left hex2]; exact (Classical.choose_spec hex2).2
    have h12 : Associated p1 p2 := ha1.trans (hass.trans ha2.symm)
    have hpred : (fun q => q ∈ facs ∧ Associated p1 q) = (fun q => q ∈ facs ∧ Associated p2 q) := by
      ext q; exact ⟨fun ⟨hq, ha⟩ => ⟨hq, h12.symm.trans ha⟩, fun ⟨hq, ha⟩ => ⟨hq, h12.trans ha⟩⟩
    dsimp only [normFac]; rw [dite_eq_left hex1, dite_eq_left hex2]
    have hch : ∀ (P Q : Poly4 → Prop) (hP : ∃ q, P q) (hQ : ∃ q, Q q), P = Q →
        Classical.choose hP = Classical.choose hQ := by rintro P _ hP hQ rfl; rfl
    exact hch _ _ hex1 hex2 hpred
  have hP_dvd0 : ∀ θ ∈ Primes, θ ∣ F_one 0 := fun θ hθ => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hθ
    have hex : ∃ q ∈ facs, Associated p q := ⟨p, Multiset.mem_toFinset.mp hp, Associated.refl p⟩
    have hq_in : normFac p ∈ facs := by dsimp only [normFac]; rw [dite_eq_left hex]; exact (Classical.choose_spec hex).1
    exact (Multiset.dvd_prod hq_in).trans hfacs_assoc.dvd
  have hP_prod_dvd : ∀ (Sub : Finset Poly4) (m : ℕ) (G : Poly4), Sub ⊆ Primes →
      (∀ θ ∈ Sub, θ ^ m ∣ G) → (∏ θ ∈ Sub, θ ^ m) ∣ G := fun Sub m G hSub hd => by
    induction Sub using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 : a ^ m ∣ G := hd a (Finset.mem_insert_self _ _)
      have h2 : (∏ θ ∈ s, θ ^ m) ∣ G := ih (fun x hx => hSub (Finset.mem_insert_of_mem hx))
        (fun x hx => hd x (Finset.mem_insert_of_mem hx))
      have ha_prime : Prime a := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hP_irr a (hSub (Finset.mem_insert_self _ _)))
      rw [Finset.prod_insert ha]
      have hcop : ∀ θ ∈ s, ¬ (a ∣ θ) := fun θ hθ hdvd => by
        have hθ_irr := hP_irr θ (hSub (Finset.mem_insert_of_mem hθ))
        have hass : Associated a θ := by
          obtain ⟨u, hu⟩ := hdvd
          have hu_u : IsUnit u := (hθ_irr.isUnit_or_isUnit hu).resolve_left ha_prime.not_isUnit
          exact ⟨hu_u.unit, hu.symm⟩
        exact ha (hP_nonassoc a (hSub (Finset.mem_insert_self _ _)) θ (hSub (Finset.mem_insert_of_mem hθ)) hass ▸ hθ)
      have hmul_dvd : ∀ k : ℕ, a ^ k ∣ G → (∏ θ ∈ s, θ ^ m) ∣ G → a ^ k * (∏ θ ∈ s, θ ^ m) ∣ G := by
        intro k; induction k with
        | zero => intro _ h2'; simpa using h2'
        | succ k ihk =>
          intro hak1 hs_dvd
          obtain ⟨Q, hQ⟩ := ihk ((pow_dvd_pow a (Nat.le_succ k)).trans hak1) hs_dvd
          have ha_dvd_prodQ : a ^ (k + 1) ∣ a ^ k * (∏ θ ∈ s, θ ^ m) * Q := by rwa [← hQ]
          have ha_dvd_sQ : a ∣ (∏ θ ∈ s, θ ^ m) * Q := by
            obtain ⟨R, hR⟩ := ha_dvd_prodQ
            refine ⟨R, mul_left_cancel₀ (pow_ne_zero k ha_prime.ne_zero) ?_⟩
            rw [pow_succ] at hR; linear_combination hR
          have ha_ndvd_s : ¬ (a ∣ ∏ θ ∈ s, θ ^ m) := fun hd_s => by
            have hprod_prime : ∀ t : Finset Poly4, a ∣ ∏ θ ∈ t, θ ^ m → ∃ θ ∈ t, a ∣ θ ^ m := by
              intro t; induction t using Finset.induction_on with
              | empty => intro h1'; rw [Finset.prod_empty] at h1'; exact (ha_prime.not_isUnit (isUnit_of_dvd_one h1')).elim
              | insert b t hb iht =>
                intro h1'; rw [Finset.prod_insert hb] at h1'
                rcases ha_prime.dvd_or_dvd h1' with hL | hR
                · exact ⟨b, Finset.mem_insert_self _ _, hL⟩
                · obtain ⟨θ, hθt, hθd⟩ := iht hR; exact ⟨θ, Finset.mem_insert_of_mem hθt, hθd⟩
            obtain ⟨θ, hθs, hθd⟩ := hprod_prime s hd_s
            exact hcop θ hθs (ha_prime.dvd_of_dvd_pow hθd)
          obtain ⟨Q', rfl⟩ := (ha_prime.dvd_or_dvd ha_dvd_sQ).resolve_left ha_ndvd_s
          exact ⟨Q', by rw [hQ, pow_succ]; ring⟩
      exact hmul_dvd m h1 h2
  have hP_cov : ∀ γ ∈ Γ_clean, ∃ θ ∈ Primes, MvPolynomial.eval (jetPoint M F γ) θ = 0 := fun γ hγ => by
    have h0 : MvPolynomial.eval (jetPoint M F γ) (F_one 0) = 0 := by
      simpa [hasseZ4_zero] using hvan_one 0 0 (by omega) γ (Finset.mem_sdiff.mp hγ).1
    obtain ⟨u, hu⟩ := hfacs_assoc
    have hprod0 : MvPolynomial.eval (jetPoint M F γ) facs.prod = 0 := by
      have h1 : MvPolynomial.eval (jetPoint M F γ) (facs.prod * (u : Poly4)) = 0 := by rwa [hu]
      rw [map_mul] at h1
      have hu_ne : MvPolynomial.eval (jetPoint M F γ) (u : Poly4) ≠ 0 := by
        intro h0u
        have h1u := congrArg (MvPolynomial.eval (jetPoint M F γ)) u.mul_inv
        rw [map_mul, map_one, h0u, zero_mul] at h1u; exact zero_ne_one h1u
      exact (mul_eq_zero.mp h1).resolve_right hu_ne
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
    obtain ⟨p, hp_in, hp0⟩ := Multiset.mem_map.mp hprod0
    have hθ_in : normFac p ∈ Primes := Finset.mem_image.mpr ⟨p, Multiset.mem_toFinset.mpr hp_in, rfl⟩
    have hex : ∃ q ∈ facs, Associated p q := ⟨p, hp_in, Associated.refl p⟩
    have hass : Associated p (normFac p) := by dsimp only [normFac]; rw [dite_eq_left hex]; exact (Classical.choose_spec hex).2
    obtain ⟨v, hv⟩ := hass
    exact ⟨normFac p, hθ_in, by rw [← hv, map_mul, hp0, zero_mul]⟩
  -- Step 4: Partition `Primes` into fixed-fee groups, `P_st0`, and `P_movHi`.
  let Γ_θ (θ : Poly4) : Finset K := Γ_clean.filter fun γ => MvPolynomial.eval (jetPoint M F γ) θ = 0
  let P_zonly := Primes.filter fun θ => (exactClass4 θ).1.1 = 0
  let P_statLo := Primes.filter fun θ => 1 ≤ (exactClass4 θ).1.1 ∧ (exactClass4 θ).2 = 0 ∧ (exactClass4 θ).1.2.2.1 = 0
  let P_movVal := Primes.filter fun θ => 1 ≤ (exactClass4 θ).1.1 ∧ 1 ≤ (exactClass4 θ).2 ∧ (exactClass4 θ).1.2.1 = 0
  let P_st0 := Primes.filter fun θ => (exactClass4 θ).2 = 0 ∧ 1 ≤ (exactClass4 θ).1.2.2.1
  let P_movHi := Primes.filter fun θ => 1 ≤ (exactClass4 θ).2 ∧ 1 ≤ (exactClass4 θ).1.2.1
  have hcap0_le : leClass4 (exactClass4 (F_one 0)) u0 :=
    leClass4_exactClass4_of_hasCap4 (hcap_one 0)
  have hsum_sub_le : ∀ (Sub : Finset Poly4), Sub ⊆ Primes →
      ∀ i : Fin 5, ∑ θ ∈ Sub, coord5 (exactClass4 θ) i ≤ coord5 u0 i := fun Sub hSub i => by
    have hdvd := hP_prod_dvd Sub 1 (F_one 0) hSub (fun θ hθ => by simpa using hP_dvd0 θ (hSub hθ))
    simp only [pow_one] at hdvd
    have hle := leClass4_trans (exactClass4_le_of_dvd (hne_one 0) hdvd) hcap0_le
    rw [exactClass4_prod Sub (fun θ => θ) (fun θ hθ => (hP_irr θ (hSub hθ)).ne_zero)] at hle
    fin_cases i
    · exact hle.1.1
    · exact hle.1.2.1
    · exact hle.1.2.2.1
    · exact hle.1.2.2.2
    · exact hle.2
  -- 4a. `z`-only primes (`d = 0`): total `≤ A_0`!
  have hzonly_cnt : ((P_zonly.biUnion Γ_θ).card : ℚ) ≤ ((V.ones 0).A : ℚ) := by
    have hbi : ((P_zonly.biUnion Γ_θ).card : ℚ) ≤ ∑ θ ∈ P_zonly, ((Γ_θ θ).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsumQ : (∑ θ ∈ P_zonly, ((exactClass4 θ).2 : ℚ)) ≤ ((V.ones 0).A : ℚ) := by
      exact_mod_cast hsum_sub_le P_zonly (Finset.filter_subset _ _) 4
    refine hbi.trans ((Finset.sum_le_sum fun θ hθ => ?_).trans hsumQ)
    obtain ⟨hθP, hd0⟩ := Finset.mem_filter.mp hθ
    have hθ_irr := hP_irr θ hθP
    have ha1 : 1 ≤ (exactClass4 θ).2 := by
      by_contra ha0; have haz : (exactClass4 θ).2 = 0 := by omega
      have htd : θ.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
        obtain ⟨hA, _, _, _, hd⟩ := hasCap4_exactClass4 θ m hm
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
      have hc0 : θ.coeff 0 ≠ 0 := fun h0 => hθ_irr.ne_zero (by rw [hC, h0, map_zero])
      exact hθ_irr.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    have hθ_vert : ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 3) f ∈ Ideal.span {θ} := by
      let q : Polynomial BaseField := ∑ m ∈ θ.support, Polynomial.monomial (m 3) (θ.coeff m)
      have hq_eq : Polynomial.aeval (MvPolynomial.X (3 : Fin 4) : Poly4) q = θ := by
        dsimp only [q]; rw [map_sum]
        conv_rhs => rw [← θ.support_sum_monomial_coeff]
        refine Finset.sum_congr rfl fun m hm => ?_
        have h012 := (hasCap4_exactClass4 θ m hm).2.2.2.2
        rw [hd0] at h012
        have hm_eq : m = Finsupp.single 3 (m 3) := by ext j; fin_cases j <;> simp <;> omega
        rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one, ← hm_eq]
      exact ⟨q, fun h0 => hθ_irr.ne_zero (by rw [← hq_eq, h0, map_zero]), by rw [hq_eq]; exact Ideal.subset_span rfl⟩
    have hprime : (Ideal.span {θ}).IsPrime :=
      (Ideal.span_singleton_prime hθ_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hθ_irr)
    have hcard1 : (Γ_θ θ).card ≤ 1 := vertical_prime_count M F hprime hθ_vert fun γ hγ =>
      (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (Finset.mem_filter.mp hγ).2)
    exact_mod_cast hcard1.trans ha1
  -- 4b. Static lower (`a = 0, u = 0`): total `≤ cpConst kW * u0.d^2`!
  have hstatLo_cnt : ((P_statLo.biUnion Γ_θ).card : ℚ) ≤ (cpConst kW : ℚ) * (u0.1.1 : ℚ) ^ 2 := by
    let G_lo : Poly4 := ∏ θ ∈ P_statLo, θ
    have hG_ne : G_lo ≠ 0 := Finset.prod_ne_zero_iff.mpr fun θ hθ => (hP_irr θ (Finset.mem_filter.mp hθ).1).ne_zero
    have hG_ex := exactClass4_prod P_statLo (fun θ => θ) (fun θ hθ => (hP_irr θ (Finset.mem_filter.mp hθ).1).ne_zero)
    have hG_cap : HasCap4 G_lo ((u0.1.1, u0.1.1, 0, u0.1.1), 0) := by
      have hd0 := hsum_sub_le P_statLo (Finset.filter_subset _ _) 0
      have hu0 : ∑ θ ∈ P_statLo, (exactClass4 θ).1.2.2.1 = 0 :=
        Finset.sum_eq_zero fun θ hθ => (Finset.mem_filter.mp hθ).2.2.2
      have ha0 : ∑ θ ∈ P_statLo, (exactClass4 θ).2 = 0 :=
        Finset.sum_eq_zero fun θ hθ => (Finset.mem_filter.mp hθ).2.2.1
      have hle : leClass4 (exactClass4 G_lo) ((u0.1.1, u0.1.1, 0, u0.1.1), 0) := by
        dsimp only [G_lo]; rw [hG_ex]; simp only [leClass4, leCap4, hu0, ha0]
        have ht_le : ∑ θ ∈ P_statLo, (exactClass4 θ).1.2.1 ≤ u0.1.1 :=
          (Finset.sum_le_sum fun θ _ => (chamber4_exactClass4 θ).2.1).trans hd0
        have hw_le : ∑ θ ∈ P_statLo, (exactClass4 θ).1.2.2.2 ≤ u0.1.1 := by
          refine (Finset.sum_le_sum fun θ hθ => ?_).trans ht_le
          have hch := chamber4_exactClass4 θ
          have hu_z := (Finset.mem_filter.mp hθ).2.2.2
          have := hch.2.2.2; omega
        exact ⟨⟨hd0, ht_le, le_rfl, hw_le⟩, le_rfl⟩
      exact hasCap4_mono hle (hasCap4_exactClass4 G_lo)
    have hG_Z : IsZFree G_lo := isZFree_of_hasCap4 hG_cap
    have hsub_lo : P_statLo.biUnion Γ_θ ⊆ Γ := fun γ hγ => by
      obtain ⟨_, _, hγθ⟩ := Finset.mem_biUnion.mp hγ
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγθ).1).1
    have hon_lo : ∀ γ ∈ P_statLo.biUnion Γ_θ, MvPolynomial.eval (staticJetPoint M F γ) G_lo = 0 := fun γ hγ => by
      rw [eval_staticJetPoint_eq_jetPoint M F γ hG_Z]
      obtain ⟨θ, hθ, hγθ⟩ := Finset.mem_biUnion.mp hγ
      dsimp only [G_lo]; rw [map_prod]
      exact Finset.prod_eq_zero hθ (Finset.mem_filter.mp hγθ).2
    have h1 := static_lower_count M F hlo hhi (hrow_D_lt 0) hG_ne hG_cap hsub_lo hon_lo
    have hcpQ : (cpConst kM : ℚ) ≤ (cpConst kW : ℚ) := by exact_mod_cast hcp_mono
    exact h1.trans (mul_le_mul_of_nonneg_right hcpQ (sq_nonneg _))
  -- 4c. Moving value (`a ≥ 1, t = 0, d ≥ 1`): total `≤ A_0 + p7000 * u0.d`!
  have hmovVal_cnt : ((P_movVal.biUnion Γ_θ).card : ℚ) ≤ ((V.ones 0).A : ℚ) + (p7000 : ℚ) * (u0.1.1 : ℚ) := by
    have hbi : ((P_movVal.biUnion Γ_θ).card : ℚ) ≤ ∑ θ ∈ P_movVal, ((Γ_θ θ).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hper : ∀ θ ∈ P_movVal, ((Γ_θ θ).card : ℚ) ≤ ((exactClass4 θ).2 : ℚ) + (p7000 : ℚ) * ((exactClass4 θ).1.1 : ℚ) := fun θ hθ => by
      obtain ⟨hθP, _, _, ht0⟩ := Finset.mem_filter.mp hθ
      have hθ_irr := hP_irr θ hθP
      have hch := chamber4_exactClass4 θ
      have hu0 : (exactClass4 θ).1.2.2.1 = 0 := by have := hch.1; omega
      have hw0 : (exactClass4 θ).1.2.2.2 = 0 := by have := hch.2.2.2; omega
      have hcap_v : HasCap4 θ (((exactClass4 θ).1.1, 0, 0, 0), (exactClass4 θ).2) :=
        hasCap4_mono (leClass4_mk le_rfl (le_of_eq ht0) (le_of_eq hu0) (le_of_eq hw0) le_rfl) (hasCap4_exactClass4 θ)
      have ha_lt : (exactClass4 θ).2 < p7000 :=
        lt_of_le_of_lt ((exactClass4_le_of_dvd (hne_one 0) (hP_dvd0 θ hθP)).2.trans hcap0_le.2) hA0_lt
      exact_mod_cast moving_value_count M F (by omega) Dpole hres ha_lt hθ_irr.ne_zero hcap_v
        (Γ_R := Γ_θ θ)
        (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hd_sum := hsum_sub_le P_movVal (Finset.filter_subset _ _) 0
    have ha_sum := hsum_sub_le P_movVal (Finset.filter_subset _ _) 4
    calc ((P_movVal.biUnion Γ_θ).card : ℚ) ≤ ∑ θ ∈ P_movVal, (((exactClass4 θ).2 : ℚ) + (p7000 : ℚ) * ((exactClass4 θ).1.1 : ℚ)) :=
          hbi.trans (Finset.sum_le_sum hper)
      _ = (∑ θ ∈ P_movVal, ((exactClass4 θ).2 : ℚ)) + (p7000 : ℚ) * ∑ θ ∈ P_movVal, ((exactClass4 θ).1.1 : ℚ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ((V.ones 0).A : ℚ) + (p7000 : ℚ) * (u0.1.1 : ℚ) :=
          add_le_add (by exact_mod_cast ha_sum) (mul_le_mul_of_nonneg_left (by exact_mod_cast hd_sum) (Nat.cast_nonneg _))
  -- Step 5: Stage-1 Reverse Cofactor Assignment (`D_set`, `D`, `P`, `Xstar`, `Γ_early`, `Γ_late`)!
  let D_set : Finset Poly4 := P_movHi.filter fun θ => θ ^ 2 ∣ F_one 1
  have hD_sub : D_set ⊆ Primes := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  let D : Poly4 := ∏ θ ∈ D_set, θ
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun θ hθ => (hP_irr θ (hD_sub hθ)).ne_zero
  have hD2_dvd : D ^ 2 ∣ F_one 1 := by
    have hprod_eq : ∏ θ ∈ D_set, θ ^ 2 = D ^ 2 := by dsimp only [D]; rw [Finset.prod_pow]
    rw [← hprod_eq]
    exact hP_prod_dvd D_set 2 (F_one 1) hD_sub (fun θ hθ => (Finset.mem_filter.mp hθ).2)
  obtain ⟨P, hF1_fac⟩ := hD2_dvd
  have hP_ne : P ≠ 0 := right_ne_zero_of_mul (hF1_fac ▸ hne_one 1)
  set Xstar : Cap4 := exactCap4 D
  have hXstar_ch : Chamber4 Xstar := chamber4_exactCap4 D
  have hD_ex := exactClass4_prod D_set (fun θ => θ) (fun θ hθ => (hP_irr θ (hD_sub hθ)).ne_zero)
  have hXstar_sum : ∀ i : Fin 4, ∑ θ ∈ D_set, coord5 (exactClass4 θ) i.castSucc = coord5 (Xstar, 0) i.castSucc := fun i => by
    have h1 : (exactClass4 D).1 = Xstar := rfl
    rw [← h1, hD_ex]; fin_cases i <;> rfl
  have hD_dvd0 : D ∣ F_one 0 := by
    simpa [D] using hP_prod_dvd D_set 1 (F_one 0) hD_sub (fun θ hθ => by simpa using hP_dvd0 θ (hD_sub hθ))
  have hD_le0 : leClass4 (exactClass4 D) u0 := leClass4_trans (exactClass4_le_of_dvd (hne_one 0) hD_dvd0) hcap0_le
  have hcap1_le : leClass4 (exactClass4 (F_one 1)) (q1, A1) :=
    leClass4_exactClass4_of_hasCap4 (hcap_one 1)
  have hF1_ex : exactClass4 (F_one 1) = addClass4 (scaleClass4 2 (exactClass4 D)) (exactClass4 P) := by
    rw [hF1_fac, exactClass4_mul (pow_ne_zero 2 hD_ne) hP_ne, exactClass4_pow hD_ne 2]
  have hXstar_le_u1 : leCap4 Xstar u1.1 := by
    have hg1_eq : (V.ones ⟨0 + 1, by decide⟩).g = 1 := hones_g.2.1
    rw [show u1 = curOfOnes V.ones ⟨1, by decide⟩ from rfl, curOfOnes_succ]
    dsimp only; rw [hg1_eq]
    have h2le : leCap4 (scaleCap4 2 Xstar) q1 := by
      have h1 := hcap1_le.1; rw [hF1_ex] at h1
      simp only [addClass4, addCap4, scaleClass4, scaleCap4, leCap4, exactClass4, Xstar] at h1 ⊢
      exact ⟨by omega, by omega, by omega, by omega⟩
    change leCap4 (scaleCap4 2 Xstar)
      (cap4OfRow (V.ones ⟨0 + 1, by decide⟩).D (V.ones ⟨0 + 1, by decide⟩).w
        (V.ones ⟨0 + 1, by decide⟩).t (V.ones ⟨0 + 1, by decide⟩).u) at h2le
    simp only [leCap4, scaleCap4, Xstar] at h2le ⊢
    have hD0 := hD_le0.1
    dsimp only [leCap4, exactClass4] at hD0
    exact ⟨le_min hD0.1 (by omega), le_min hD0.2.1 (by omega),
      le_min hD0.2.2.1 (by omega), le_min hD0.2.2.2 (by omega)⟩
  have hP_le_qHat : leCap4 (exactCap4 P) (qHat q1 Xstar) := by
    have h1 := hcap1_le.1; rw [hF1_ex] at h1
    simp only [addClass4, addCap4, scaleClass4, scaleCap4, leCap4, exactClass4, Xstar] at h1 ⊢
    exact leCap4_qHat (chamber4_exactCap4 P) (by omega) (by omega) (by omega) (by omega)
  have hP_deg3 : P.degreeOf 3 ≤ A1 := by
    have h1 := hcap1_le.2; rw [hF1_ex] at h1
    simp only [addClass4, scaleClass4, exactClass4] at h1; omega
  have hP_cap : HasCap4 P (qHat q1 Xstar, A1) :=
    hasCap4_mono ⟨hP_le_qHat, hP_deg3⟩ (hasCap4_exactClass4 P)
  have hPz_cap : HasCap4 (hasseZ4 1 P) (qHat q1 Xstar, A1) := by
    refine hasCap4_mono ?_ (hasCap4_hasseZ4 1 hP_cap)
    exact ⟨leCap4_refl _, Nat.sub_le _ _⟩
  -- Step 6: Stages `2..9` + Terminal four-tier Assignment (`stageOf θ = 10`) on `D_set`!
  let killedAt (θ : Poly4) (j : ℕ) : Prop :=
    if h : j < 10 then ∃ r ≤ (V.ones ⟨j, h⟩).g, ¬ (θ ∣ hasseZ4 r (F_one ⟨j, h⟩)) else True
  let stageOf (θ : Poly4) : ℕ :=
    if (exactClass4 θ).1.2.2.1 = 0 then 2 else stageOf10 (killedAt θ)
  have hstageOf_bd : ∀ θ, 2 ≤ stageOf θ ∧ stageOf θ ≤ 10 := fun θ => by
    dsimp only [stageOf]; split_ifs
    · exact ⟨le_rfl, by decide⟩
    · exact stageOf10_bounds (killedAt θ)
  -- Divisibility inheritance for `θ ∈ D_set` with `stageOf θ ≥ m + 1`:
  have hD_dvd_stage : ∀ θ ∈ D_set, ∀ (m : ℕ) (hm10 : m < 10), m < stageOf θ →
      θ ^ ((V.ones ⟨m, hm10⟩).g + 1) ∣ F_one ⟨m, hm10⟩ := fun θ hθD m hm10 hlt => by
    obtain ⟨hθM, hθ_d1⟩ := Finset.mem_filter.mp hθD
    obtain ⟨hθP, ha1, _⟩ := Finset.mem_filter.mp hθM
    have hθ_irr := hP_irr θ hθP
    have ha_lt : θ.degreeOf 3 < p7000 :=
      lt_of_le_of_lt ((exactClass4_le_of_dvd (hne_one 0) (hP_dvd0 θ hθP)).2.trans hcap0_le.2) hA0_lt
    by_cases hm0 : m = 0
    · subst hm0
      change θ ^ ((V.ones 0).g + 1) ∣ F_one 0
      rw [hones_g.1]; simpa using hP_dvd0 θ hθP
    · by_cases hm1 : m = 1
      · subst hm1
        change θ ^ ((V.ones 1).g + 1) ∣ F_one 1
        rw [hones_g.2.1]; exact hθ_d1
      · have hu_ne : (exactClass4 θ).1.2.2.1 ≠ 0 := by
          intro hu0; dsimp only [stageOf] at hlt; rw [ite_eq_left hu0] at hlt; omega
        dsimp only [stageOf] at hlt; rw [ite_eq_right hu_ne] at hlt
        have hnk : ¬ killedAt θ m := stageOf10_not_killed (by omega) (by omega) hlt
        have hall : ∀ r ≤ (V.ones ⟨m, hm10⟩).g, θ ∣ hasseZ4 r (F_one ⟨m, hm10⟩) := fun r hr => by
          by_contra hnd; exact hnk (by simp only [killedAt, dite_eq_left hm10]; exact ⟨r, hr, hnd⟩)
        exact pow_dvd_of_forall_hasseZ4_dvd hθ_irr ha1 ha_lt (V.ones ⟨m, hm10⟩).g (F_one ⟨m, hm10⟩) hall
  -- Sum of `coord5 θ i` over `S_ge k := D_set.filter (k + 1 ≤ stageOf θ)` is `≤ coord5 (cur k) i`!
  let S_ge (k : ℕ) : Finset Poly4 := D_set.filter fun θ => k + 1 ≤ stageOf θ
  have hS_ge_le_cur : ∀ (k : ℕ) (hk10 : k < 10) (i : Fin 5),
      ∑ θ ∈ S_ge k, coord5 (exactClass4 θ) i ≤ coord5 (cur ⟨k, hk10⟩) i := by
    intro k hk10 i
    have hSub_sub : S_ge k ⊆ Primes := (Finset.filter_subset _ _).trans hD_sub
    have hrec : ∀ (m : ℕ) (hm10 : m < 10), m ≤ k →
        ∑ θ ∈ S_ge k, coord5 (exactClass4 θ) i ≤ coord5 (cur ⟨m, hm10⟩) i := by
      intro m
      induction m with
      | zero =>
        intro _ _; exact hsum_sub_le (S_ge k) hSub_sub i
      | succ m ihm =>
        intro hm10 hmk
        have hprev := ihm (by omega) (by omega)
        set d := (V.ones ⟨m + 1, hm10⟩).g + 1
        have hd_pos : 0 < d := Nat.succ_pos _
        have hdvd_all : ∀ θ ∈ S_ge k, θ ^ d ∣ F_one ⟨m + 1, hm10⟩ := fun θ hθ => by
          obtain ⟨hθD, hst⟩ := Finset.mem_filter.mp hθ
          exact hD_dvd_stage θ hθD (m + 1) hm10 (by omega)
        have hprod_dvd := hP_prod_dvd (S_ge k) d (F_one ⟨m + 1, hm10⟩) hSub_sub hdvd_all
        have hle_prod := leClass4_trans (exactClass4_le_of_dvd (hne_one ⟨m + 1, hm10⟩) hprod_dvd)
          (leClass4_exactClass4_of_hasCap4 (hcap_one ⟨m + 1, hm10⟩))
        rw [exactClass4_prod (S_ge k) (fun θ => θ ^ d) (fun θ hθ => pow_ne_zero _ (hP_irr θ (hSub_sub hθ)).ne_zero)] at hle_prod
        have hsum_sc : ∑ θ ∈ S_ge k, coord5 (exactClass4 (θ ^ d)) i = d * ∑ θ ∈ S_ge k, coord5 (exactClass4 θ) i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ hθ => ?_
          rw [exactClass4_pow (hP_irr θ (hSub_sub hθ)).ne_zero d]
          fin_cases i <;> rfl
        have hdiv_row : ∑ θ ∈ S_ge k, coord5 (exactClass4 θ) i ≤ coord5 (rowClass4 (V.ones ⟨m + 1, hm10⟩)) i / d := by
          rw [Nat.le_div_iff_mul_le hd_pos, mul_comm, ← hsum_sc]
          fin_cases i
          · exact hle_prod.1.1
          · exact hle_prod.1.2.1
          · exact hle_prod.1.2.2.1
          · exact hle_prod.1.2.2.2
          · exact hle_prod.2
        rw [show cur ⟨m + 1, hm10⟩ = curOfOnes V.ones ⟨m + 1, hm10⟩ from rfl, curOfOnes_succ]
        fin_cases i <;> exact le_min hprev hdiv_row
    exact hrec k hk10 le_rfl
  -- Individual cap bound for `θ ∈ S_ge k`:
  have hθ_le_cur : ∀ {θ : Poly4} {k : ℕ} (hk10 : k < 10), θ ∈ S_ge k →
      leClass4 (exactClass4 θ) (cur ⟨k, hk10⟩) := fun {θ k} hk10 hθ => by
    have h1 : ∀ i : Fin 5, coord5 (exactClass4 θ) i ≤ coord5 (cur ⟨k, hk10⟩) i := fun i =>
      (Finset.single_le_sum (f := fun p => coord5 (exactClass4 p) i) (fun _ _ => Nat.zero_le _) hθ).trans
        (hS_ge_le_cur k hk10 i)
    exact ⟨⟨h1 0, h1 1, h1 2, h1 3⟩, h1 4⟩
  -- Per-prime count on stages `s ∈ {2..9}`:
  let P_st (s : ℕ) : Finset Poly4 := D_set.filter fun θ => stageOf θ = s
  -- Terminal stage `P_term = P_st 10 = S_ge 9`, split into Tier A (`P_termA`) and Tier B (`P_termB`):
  let P_term : Finset Poly4 := P_st 10
  let narrow (θ : Poly4) : Prop :=
    if isHiWindow V then
      2 ≤ (exactClass4 θ).1.2.2.2 ∧ (exactClass4 θ).1.2.2.2 ≤ 3 ∧
      (exactClass4 θ).1.2.2.1 = 1 ∧ (exactClass4 θ).1.1 ≤ 11
    else (exactClass4 θ).1.2.2.2 = 2 ∧ (exactClass4 θ).1.2.2.1 = 1 ∧ (exactClass4 θ).1.1 ≤ 7
  let cheapBank := Koala7000.Anchor25Q.tierBankHi M.overhead.toNat 22 4 2
  let cheap := tierPartnerCap cheapBank ((22, 6, 2, 6), u9.2)
  let isTierB (θ : Poly4) : Prop :=
    narrow θ ∧ (isHiWindow V = true → ¬ HasPartner M F cheap θ)
  let P_termA : Finset Poly4 := P_term.filter fun θ => ¬ isTierB θ
  let P_termB : Finset Poly4 := P_term.filter isTierB

  let uB := P_termB.card
  let heavy (θ : Poly4) : Prop :=
    isHiWindow V = true ∧ 6 ≤ (exactClass4 θ).1.1 ∧ (exactClass4 θ).1.1 ≤ 11
  let nh := (P_termB.filter heavy).card
  have hnh : nh ≤ uB := Finset.card_le_card (Finset.filter_subset _ _)
  have hnh0 : isHiWindow V = false → nh = 0 := by
    intro hn
    simp [nh, heavy, hn]
  have hB_lb : ∀ θ ∈ P_termB,
      1 ≤ (exactClass4 θ).1.1 ∧ 1 ≤ (exactClass4 θ).1.2.1 ∧
      (exactClass4 θ).1.2.2.1 = 1 ∧ 2 ≤ (exactClass4 θ).1.2.2.2 ∧ 1 ≤ (exactClass4 θ).2 := fun θ hθ => by
    obtain ⟨hθT, hn, _⟩ := Finset.mem_filter.mp hθ
    have hu1 : (exactClass4 θ).1.2.2.1 = 1 := by unfold narrow at hn; split at hn <;> omega
    have hw2 : 2 ≤ (exactClass4 θ).1.2.2.2 := by unfold narrow at hn; split at hn <;> omega
    obtain ⟨hθD, _⟩ := Finset.mem_filter.mp hθT
    obtain ⟨hθM, _⟩ := Finset.mem_filter.mp hθD
    obtain ⟨_, ha1, ht1⟩ := Finset.mem_filter.mp hθM
    have hch := chamber4_exactClass4 θ
    exact ⟨by have := hch.2.1; omega, ht1, hu1, hw2, ha1⟩
  have hB_t : uB ≤ ∑ θ ∈ P_termB, coord5 (exactClass4 θ) 1 := by
    calc uB = ∑ _θ ∈ P_termB, 1 := by simp [uB]
      _ ≤ ∑ θ ∈ P_termB, coord5 (exactClass4 θ) 1 := Finset.sum_le_sum fun θ hθ => (hB_lb θ hθ).2.1
  have hB_u : uB = ∑ θ ∈ P_termB, coord5 (exactClass4 θ) 2 := by
    calc uB = ∑ _θ ∈ P_termB, 1 := by simp [uB]
      _ = ∑ θ ∈ P_termB, coord5 (exactClass4 θ) 2 := Finset.sum_congr rfl fun θ hθ => (hB_lb θ hθ).2.2.1.symm
  have hB_w : 2 * uB ≤ ∑ θ ∈ P_termB, coord5 (exactClass4 θ) 3 := by
    calc 2 * uB = ∑ _θ ∈ P_termB, 2 := by simp [uB, mul_comm]
      _ ≤ ∑ θ ∈ P_termB, coord5 (exactClass4 θ) 3 := Finset.sum_le_sum fun θ hθ => (hB_lb θ hθ).2.2.2.1
  have hB_a : uB ≤ ∑ θ ∈ P_termB, coord5 (exactClass4 θ) 4 := by
    calc uB = ∑ _θ ∈ P_termB, 1 := by simp [uB]
      _ ≤ ∑ θ ∈ P_termB, coord5 (exactClass4 θ) 4 := Finset.sum_le_sum fun θ hθ => (hB_lb θ hθ).2.2.2.2

  have hB_degrees : uB + 5 * nh ≤ ∑ θ ∈ P_termB, coord5 (exactClass4 θ) 0 :=
    heavy_degree19 P_termB heavy (fun θ => coord5 (exactClass4 θ) 0)
      (fun θ hθ => (hB_lb θ hθ).1) (fun θ hθ => hθ.2.1)
  have hB_stage : ∀ {m : ℕ}, m ≤ 9 → P_termB ⊆ S_ge m := by
    intro m hm θ hθ
    obtain ⟨hθD, he⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hθ).1
    exact Finset.mem_filter.mpr ⟨hθD, by omega⟩
  have hB_D : P_termB ⊆ D_set := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hB_P : P_termB ⊆ Primes := hB_D.trans hD_sub
  have hu9_max : u9.1.2.2.1 ≤ 5 := by
    have h8 : u9.1.2.2.1 ≤ (cur ⟨8, by decide⟩).1.2.2.1 := by
      rw [show u9 = curOfOnes V.ones ⟨9, by decide⟩ from rfl, curOfOnes_succ]; exact min_le_left _ _
    have h7 : (cur ⟨8, by decide⟩).1.2.2.1 ≤ (V.ones ⟨8, by decide⟩).u / 9 := by
      have h8g : (V.ones ⟨7 + 1, by decide⟩).g = 8 := hones_g.2.2.2.2.2.2.2.2.1
      rw [show cur ⟨8, by decide⟩ = curOfOnes V.ones ⟨8, by decide⟩ from rfl, curOfOnes_succ]
      dsimp only; rw [h8g]
      exact min_le_right _ _
    exact h8.trans (h7.trans (h89_ok.2.2.1.trans (by split_ifs <;> decide)))
  have hB5 : uB ≤ 5 := by
    rw [hB_u]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (hB_stage (m := 9) le_rfl)
      (fun _ _ _ => Nat.zero_le _)).trans ((hS_ge_le_cur 9 (by decide) 2).trans hu9_max)
  have hBcount : uB ≤ (if isHiWindow V then 1 else 5) := by
    split
    case isFalse => exact hB5
    case isTrue hw =>
      have hM_lo_hi : 2551 ≤ M.overhead := by
        have h := hw
        unfold isHiWindow at h
        rw [decide_eq_true_iff] at h
        have := hW_lo
        omega
      have hw0 : isHiWindow V0 = true := hw
      dsimp only [V0, phase19] at hw0
      simp only [hw0, ↓reduceIte] at h89_ok
      have hW8 : ((V.ones ⟨8, by decide⟩).S * T7000 + M.overhead.toNat *
          ((V.ones ⟨8, by decide⟩).D + (V.ones ⟨8, by decide⟩).w) - 1) / 9 ≤ 4770000 := by
        have hmul := Nat.mul_le_mul_right ((V.ones ⟨8, by decide⟩).D + (V.ones ⟨8, by decide⟩).w) hW_hi
        exact (Nat.div_le_div_right (by omega)).trans h89_ok.2.2.2.2.1
      refine terminal_bad_card_le_one M F hM_lo_hi hhi
        (hP1_ne ⟨8, by decide⟩) (hP1_amb ⟨8, by decide⟩)
        (hP1_ne ⟨9, by decide⟩) (hP1_amb ⟨9, by decide⟩)
        h89_ok.1 h89_ok.2.1 h89_ok.2.2.1 h89_ok.2.2.2.1 hW8
        P_termB u9.2 h89_ok.2.2.2.2.2
        (fun θ hθ => hP_irr θ (hB_P hθ))
        (fun θ hθ ψ hψ => hP_nonassoc θ (hB_P hθ) ψ (hB_P hψ))
        ?_ (fun θ hθ => (hB_lb θ hθ).2.2.2.2) ?_
        (fun S m G hs => hP_prod_dvd S m G (hs.trans hB_P)) ?_ ?_ cheapBank ?_
        (fun θ hθ => (Finset.mem_filter.mp hθ).2.2 hw)
      · change ∑ θ ∈ P_termB, coord5 (exactClass4 θ) 4 ≤ u9.2
        exact (Finset.sum_le_sum_of_subset_of_nonneg (hB_stage (m := 9) le_rfl)
          (fun _ _ _ => Nat.zero_le _)).trans (hS_ge_le_cur 9 (by decide) 4)
      · intro θ hθ
        have hn := (Finset.mem_filter.mp hθ).2.1
        simp only [narrow, hw, ↓reduceIte] at hn
        exact ⟨hn.2.2.2, hn.1, hn.2.1, hn.2.2.1⟩
      · intro θ hθ
        obtain ⟨hθD, hst⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hθ).1
        have hv := hD_dvd_stage θ hθD 8 (by decide) (by omega)
        have hg : (V.ones ⟨8, by decide⟩).g = 8 := hones_g.2.2.2.2.2.2.2.2.1
        rwa [hg] at hv
      · intro θ hθ
        obtain ⟨hθD, hst⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hθ).1
        have hv := hD_dvd_stage θ hθD 9 (by decide) (by omega)
        have hg : (V.ones ⟨9, by decide⟩).g = 1 := hones_g.2.2.2.2.2.2.2.2.2
        rwa [hg] at hv
      · intro d hd r hr hr'
        unfold cheapBank Koala7000.Anchor25Q.tierBankHi Koala7000.Anchor25QCert.tierBankHi
        simp [show r ≠ 2 by omega, show ¬ r ≤ 3 by omega]
  obtain ⟨nl, sw, hnl, hsw, hguardW, hrev⟩ := hcheck uB nh hnh hBcount
  let W := phase19 V uB nl sw
  change reverseGuardsBool W = true at hguardW
  unfold reverseGuardsBool at hguardW
  rw [Bool.and_eq_true] at hguardW
  obtain ⟨hguardW, hecheck⟩ := hguardW
  unfold earlyGuards22 at hecheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hecheck
  obtain ⟨⟨⟨⟨heApos, heA, heB, heg, heut, hetD, hetw, heuw⟩, he1⟩, he2⟩, he_second⟩ := hecheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguardW
  rcases hguardW with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hslope_sel⟩, hwin_sel⟩, h89_sel⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hp6⟩, hp7⟩, hp8⟩, hp9⟩, hpA⟩, hpB1⟩, ⟨hpB2, hpB3⟩⟩
  have hW_hi' : M.overhead.toNat ≤ W.hi := hW_hi
  have hW_lo' : W.lo ≤ M.overhead.toNat := hW_lo
  have htz : W.tierCount ≤ uB := by simp only [W, phase19]; split <;> omega
  have hth : W.tierHeavy ≤ nh := by simp only [W, phase19]; split_ifs <;> omega
  have heheavy : W.swap = false → isHiWindow W = true → W.tierHeavy = nh := by
    intro hsw' hh
    have hV : isHiWindow V = true := hh
    simp only [W, phase19, hV, Bool.true_and] at hsw'
    simp only [W, phase19, hV, ↓reduceIte, hsw hsw']
  have hR : ∀ i : Fin 4, coord5 (reserve19 W, 0) i.castSucc ≤ ∑ θ ∈ P_termB, coord5 (exactClass4 θ) i.castSucc := by
    intro i
    fin_cases i
    · exact (Nat.add_le_add htz (Nat.mul_le_mul_left 5 hth)).trans hB_degrees
    · exact htz.trans hB_t
    · exact htz.trans hB_u.le
    · exact (Nat.mul_le_mul_left 2 htz).trans hB_w
  have hRx : leCap4 (reserve19 W) Xstar := by
    have hh (i : Fin 4) : coord5 (reserve19 W, 0) i.castSucc ≤ coord5 (Xstar, 0) i.castSucc := by
      rw [← hXstar_sum i]
      exact (hR i).trans (Finset.sum_le_sum_of_subset_of_nonneg hB_D (fun _ _ _ => Nat.zero_le _))
    exact ⟨hh 0, hh 1, hh 2, hh 3⟩
  set b0 := rawRate kW W.ones C0 B0 g0 C1 B1 g1 (reserve19 W) 0
  set c := prefixMax kW W.ones C0 B0 g0 C1 B1 g1 (reserve19 W)
  set c1 := c ⟨1, by decide⟩
  set c9 := c ⟨9, by decide⟩
  let pRemain := carrier19 u0 (reserve19 W)
  have hpc : Chamber4 pRemain.1 := chamber_carrier19 _ (hcur_ch 0)
  have hp_rem : ∀ θ ∈ Primes, θ ∉ P_termB → leClass4 (exactClass4 θ) pRemain :=
    fun θ hθ hn => residual_class19 hR (hsum_sub_le Primes (fun _ h => h)) hB_P hθ hn
  -- 4d. Static positive-`E` primes (`P_st0`): each bounded by `∑_i b0 i * coord5 θ i`!
  have hst0_per : ∀ θ ∈ P_st0,
      ((Γ_θ θ).card : ℚ) ≤ ∑ i : Fin 5, (b0 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) := fun θ hθ => by
    as_aux_lemma =>
      obtain ⟨hθP, ha0, hu1⟩ := Finset.mem_filter.mp hθ
      have hθ_irr := hP_irr θ hθP
      have hθ_le0 := leCap4_trans (exactClass4_le_of_dvd (hne_one 0) (hP_dvd0 θ hθP)).1 hcap0_le.1
      have hθ_Z : IsZFree θ := isZFree_of_hasCap4 (hasCap4_mono (leClass4_mk le_rfl le_rfl le_rfl le_rfl (le_of_eq ha0)) (hasCap4_exactClass4 θ))
      have hθ_wt : TrueWeightLT θ kM p7000 := by
        obtain ⟨i0, hi0⟩ := Koala7000.StaticDiff.exists_zCoeff_ne_zero (hne_one 0)
        have hcoeff_eq : zCoeff i0 (F_one 0) = embedL4 (zvCoeff4 (P1 0) i0 0) := by
          change zCoeff i0 (sourceToPoly4 (P1 0)) = _
          rw [← sourceToPoly5_coeff_zero (P1 0), zCoeff_coeff_sourceToPoly5]
        have hzv_ne : zvCoeff4 (P1 0) i0 0 ≠ 0 := fun h0 => hi0 (by rw [hcoeff_eq, h0, map_zero])
        have hdvd_i0 : θ ∣ embedL4 (zvCoeff4 (P1 0) i0 0) := by
          rw [← hcoeff_eq]
          obtain ⟨q, hq⟩ := hP_dvd0 θ hθP
          refine ⟨zCoeff i0 q, ?_⟩
          rw [hq]; apply MvPolynomial.ext; intro m
          rw [Koala7000.FloorBeforeFrob.coeff_zCoeff]
          by_cases hm3 : m 3 = 0
          · rw [ite_eq_left hm3, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
            let s3 : Fin 4 →₀ ℕ := Finsupp.single (3 : Fin 4) i0
            let m1 : Fin 4 →₀ ℕ := m + s3
            have hfl1 : ∑ ab ∈ Finset.antidiagonal m1, θ.coeff ab.1 * q.coeff ab.2 =
                ∑ ab ∈ (Finset.antidiagonal m1).filter (fun ab => ab.1 3 = 0), θ.coeff ab.1 * q.coeff ab.2 := by
              symm; exact Finset.sum_filter_of_ne fun ab _ hne => hθ_Z _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
            have hfl2 : ∑ ab ∈ Finset.antidiagonal m, θ.coeff ab.1 * (zCoeff i0 q).coeff ab.2 =
                ∑ ab ∈ (Finset.antidiagonal m).filter (fun ab => ab.1 3 = 0), θ.coeff ab.1 * (zCoeff i0 q).coeff ab.2 := by
              symm; exact Finset.sum_filter_of_ne fun ab _ hne => hθ_Z _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
            change ∑ ab ∈ Finset.antidiagonal m1, θ.coeff ab.1 * q.coeff ab.2 = _
            rw [hfl1, hfl2]; symm
            refine Finset.sum_bij (fun ab _ => (ab.1, ab.2 + s3)) ?_ ?_ ?_ ?_
            · intro ab hab; obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hab
              exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by dsimp only [m1]; rw [← add_assoc, Finset.mem_antidiagonal.mp hs]), ha⟩
            · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (add_right_cancel h.2)
            · intro ab hab; obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hab
              have hs' : ab.1 + ab.2 = m + s3 := Finset.mem_antidiagonal.mp hs
              have hb3 : ab.2 3 = i0 := by
                have h3 := congrArg (fun u : Fin 4 →₀ ℕ => u 3) hs'
                simp only [Finsupp.add_apply, s3, Finsupp.single_eq_same, ha, hm3, zero_add] at h3; exact h3
              refine ⟨(ab.1, ab.2 - s3), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ha⟩, Prod.ext rfl ?_⟩
              · ext j; by_cases hj : j = 3
                · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, s3, Finsupp.single_eq_same, ha, hb3, hm3, Nat.sub_self]
                · have hsj : s3 j = 0 := Finsupp.single_eq_of_ne hj
                  have h3 := congrArg (fun u : Fin 4 →₀ ℕ => u j) hs'
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, hsj, Nat.sub_zero, add_zero] at h3 ⊢; exact h3
              · ext j; by_cases hj : j = 3
                · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, s3, Finsupp.single_eq_same, hb3, Nat.sub_self, zero_add]
                · have hsj : s3 j = 0 := Finsupp.single_eq_of_ne hj
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, hsj, Nat.sub_zero, add_zero]
            · intro ab hab; obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hab
              have hb3 : ab.2 3 = 0 := by have := congrArg (fun u : Fin 4 →₀ ℕ => u 3) (Finset.mem_antidiagonal.mp hs); simp [ha, hm3] at this; exact this
              rw [Koala7000.FloorBeforeFrob.coeff_zCoeff, ite_eq_left hb3]
          · rw [ite_eq_right hm3]; symm; rw [MvPolynomial.coeff_mul]
            refine Finset.sum_eq_zero fun ab hab => ?_
            rw [Koala7000.FloorBeforeFrob.coeff_zCoeff]
            by_cases hb3 : ab.2 3 = 0
            · have ha3 : ab.1 3 ≠ 0 := fun h0 => hm3 (by have := congrArg (fun u : Fin 4 →₀ ℕ => u 3) (Finset.mem_antidiagonal.mp hab); simp [h0, hb3] at this; exact this.symm)
              rw [show θ.coeff ab.1 = 0 from by by_contra hne; exact ha3 (hθ_Z _ (MvPolynomial.mem_support_iff.mpr hne)), zero_mul]
            · rw [ite_eq_right hb3, mul_zero]
        have hW0_lt : (W.ones 0).S * T7000 + M.overhead.toNat * ((W.ones 0).D + (W.ones 0).w) < p7000 := by
          have hmul : M.overhead.toNat * ((W.ones 0).D + (W.ones 0).w) ≤ W.hi * ((W.ones 0).D + (W.ones 0).w) :=
            Nat.mul_le_mul_right _ hW_hi
          exact lt_of_le_of_lt (Nat.add_le_add_left hmul _) hW0_hi
        obtain ⟨Q_L, c_L, hc_L, hQ_eq, hQ_bd⟩ :=
          trueWeightLT_of_dvd_zvCoeff4 (by change 2 ≤ b7000 + M.overhead.toNat; unfold b7000; omega) (hP1_amb 0) hzv_ne hθ_Z hθ_irr.ne_zero hdvd_i0
        exact ⟨Q_L, c_L, hc_L, hQ_eq, fun m hm => (hQ_bd m hm).trans hW0_lt⟩
      have hRE : 1 ≤ θ.degreeOf 2 := by
        have hne_s : θ.support.Nonempty := MvPolynomial.support_nonempty.mpr hθ_irr.ne_zero
        obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 4 →₀ ℕ => s 2)
        have h1 : m 2 = (exactClass4 θ).1.2.2.1 := by
          change m 2 = θ.support.sup (fun s : Fin 4 →₀ ℕ => s 2)
          rw [← Finset.sup'_eq_sup hne_s]; exact hmax.symm
        rw [MvPolynomial.degreeOf_eq_sup]; have := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm; omega
      have hcnt := static_surface_irred_count M F hlo hhi (chamber4_exactClass4 θ) hu1
        (lt_of_le_of_lt hθ_le0.1 (hrow_D_lt 0)) hθ_irr
        (hasCap4_mono (leClass4_mk le_rfl le_rfl le_rfl le_rfl (le_of_eq ha0)) (hasCap4_exactClass4 θ)) hRE hθ_wt
        (Γ_R := Γ_θ θ)
        (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => by rw [eval_staticJetPoint_eq_jetPoint M F γ hθ_Z]; exact (Finset.mem_filter.mp hγ).2)
      have hθ_sm : leCap4 (exactClass4 θ).1 pRemain.1 := by
        refine (hp_rem θ hθP ?_).1
        intro hb
        have hmov := (Finset.mem_filter.mp (hB_D hb)).1
        have ha := (Finset.mem_filter.mp hmov).2.1
        omega
      have hp0_ch : Chamber4 pRemain.1 := hpc
      have hJ_le_M : J4 (exactClass4 θ).1 ≤ M4 (exactClass4 θ).1 pRemain.1 pRemain.1 := by
        have hθc := chamber4_exactClass4 θ
        rw [← M4_diag]
        calc M4 (exactClass4 θ).1 (exactClass4 θ).1 (exactClass4 θ).1
            ≤ M4 (exactClass4 θ).1 (exactClass4 θ).1 pRemain.1 := M4_mono_right hθc hθc hθ_sm
          _ = M4 (exactClass4 θ).1 pRemain.1 (exactClass4 θ).1 := M4_symm23 _ _ _
          _ ≤ M4 (exactClass4 θ).1 pRemain.1 pRemain.1 := M4_mono_right hθc hp0_ch hθ_sm
      have hM_decomp : (M4 (exactClass4 θ).1 pRemain.1 pRemain.1 : ℚ) =
          ∑ i : Fin 5, ((M4 (eAxis i).1 pRemain.1 pRemain.1).toNat : ℚ) * (coord5 (exactClass4 θ) i : ℚ) := by
        have h0 := M4Z_axis_nonneg hp0_ch hp0_ch
        have hsym : ∀ a b c : ℤ × ℤ × ℤ × ℤ, M4Z c a b = M4Z a b c := fun a b c => by unfold M4Z; ring
        have hnn0 : 0 ≤ M4 (eAxis 0).1 pRemain.1 pRemain.1 := by change 0 ≤ M4Z (1, 0, 0, 0) (cap4Z pRemain.1) (cap4Z pRemain.1); rw [hsym]; exact h0.1
        have hnn1 : 0 ≤ M4 (eAxis 1).1 pRemain.1 pRemain.1 := by change 0 ≤ M4Z (0, 1, 0, 0) (cap4Z pRemain.1) (cap4Z pRemain.1); rw [hsym]; exact h0.2.1
        have hnn2 : 0 ≤ M4 (eAxis 2).1 pRemain.1 pRemain.1 := by change 0 ≤ M4Z (0, 0, 1, 0) (cap4Z pRemain.1) (cap4Z pRemain.1); rw [hsym]; exact h0.2.2.1
        have hnn3 : 0 ≤ M4 (eAxis 3).1 pRemain.1 pRemain.1 := by change 0 ≤ M4Z (0, 0, 0, 1) (cap4Z pRemain.1) (cap4Z pRemain.1); rw [hsym]; exact h0.2.2.2
        have hz4 : M4 (eAxis 4).1 pRemain.1 pRemain.1 = 0 := by unfold M4 M4Z cap4Z eAxis; dsimp; ring
        rw [Fin.sum_univ_five]
        simp only [coord5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hz4, Int.toNat_zero, Nat.cast_zero, zero_mul, add_zero]
        rw [show ((M4 (eAxis 0).1 pRemain.1 pRemain.1).toNat : ℚ) = (M4 (eAxis 0).1 pRemain.1 pRemain.1 : ℚ) from by exact_mod_cast Int.toNat_of_nonneg hnn0,
          show ((M4 (eAxis 1).1 pRemain.1 pRemain.1).toNat : ℚ) = (M4 (eAxis 1).1 pRemain.1 pRemain.1 : ℚ) from by exact_mod_cast Int.toNat_of_nonneg hnn1,
          show ((M4 (eAxis 2).1 pRemain.1 pRemain.1).toNat : ℚ) = (M4 (eAxis 2).1 pRemain.1 pRemain.1 : ℚ) from by exact_mod_cast Int.toNat_of_nonneg hnn2,
          show ((M4 (eAxis 3).1 pRemain.1 pRemain.1).toNat : ℚ) = (M4 (eAxis 3).1 pRemain.1 pRemain.1 : ℚ) from by exact_mod_cast Int.toNat_of_nonneg hnn3]
        have hlin : M4 (exactClass4 θ).1 pRemain.1 pRemain.1 =
            ((exactClass4 θ).1.1 : ℤ) * M4 (eAxis 0).1 pRemain.1 pRemain.1 +
            ((exactClass4 θ).1.2.1 : ℤ) * M4 (eAxis 1).1 pRemain.1 pRemain.1 +
            ((exactClass4 θ).1.2.2.1 : ℤ) * M4 (eAxis 2).1 pRemain.1 pRemain.1 +
            ((exactClass4 θ).1.2.2.2 : ℤ) * M4 (eAxis 3).1 pRemain.1 pRemain.1 := by
          unfold M4 M4Z cap4Z eAxis; dsimp; ring
        rw [hlin]; push_cast; ring
      have hcsQ : (csConst kM : ℚ) ≤ (csConst kW : ℚ) := by exact_mod_cast hcs_mono
      have hJnn : (0 : ℚ) ≤ (J4 (exactClass4 θ).1 : ℚ) := by exact_mod_cast J4_nonneg (chamber4_exactClass4 θ)
      have hJ_le_MQ : (J4 (exactClass4 θ).1 : ℚ) ≤ (M4 (exactClass4 θ).1 pRemain.1 pRemain.1 : ℚ) := by exact_mod_cast hJ_le_M
      have hRHS_eq : ∑ i : Fin 5, (b0 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) =
          (csConst kW : ℚ) * (M4 (exactClass4 θ).1 pRemain.1 pRemain.1 : ℚ) := by
        rw [hM_decomp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [b0, rawRate]; simp only [Fin.val_zero, ↓reduceDIte]; push_cast; rw [mul_assoc]; rfl
      rw [hRHS_eq]
      exact hcnt.trans (mul_le_mul hcsQ hJ_le_MQ hJnn (Nat.cast_nonneg _))
  let yHat : Class4 := (qHat q1 Xstar, A1)
  let cap := comparison (priceAt W Xstar) q1
  let ordMat := pairMatInt kW (badCap W.hi) (cap, A1) C0 B0 g0 C1 B1 g1
  let mat := earlyMat22 (priceAt W Xstar)
  have hcapch : Chamber4 cap := by
    unfold cap comparison
    split
    · exact chamber4_qHat _ _
    · exact hrow_ch 1
  have hguardCap : pairGuardsBool kW (badCap W.hi) (cap, A1) C0 B0 g0 C1 B1 g1 = true := by
    unfold cap comparison
    split
    · exact hp1.2
    · exact hp1.1
  have heguardCap : pairGuardsIBool kW pRemain (cap, A1) C0 B0 g0 (eCommon22 W) B1 g1 60000 = true := by
    unfold cap comparison
    split
    · exact he2
    · exact he1
  have hech : Chamber4 (eClass22 W).1 := chamber4_cap4OfRow heut hetD hetw heuw
  have hch_common : Chamber4 (eCommon22 W) := chamber4_max hC1_ch hech
  have he_le : leCap4 (eClass22 W).1 (eCommon22 W) := leCap4_max_right C1 _
  have hc_le : leCap4 C1 (eCommon22 W) := leCap4_max_left _ (eClass22 W).1
  obtain ⟨Pearly, hene, hecap, hecut⟩ := early_cut22 M F (eRow22 W.hi) (eOrder22 W.hi) hesrc
  let bad (θ : Poly4) : Prop := θ ^ (eOrder22 W.hi + 1) ∣ Pearly
  have hbad_le : ∀ θ, Irreducible θ → bad θ → leClass4 (exactClass4 θ) (badCap W.hi) := by
    intro θ hirr hb
    have hle := leClass4_trans (exactClass4_le_of_dvd hene hb)
      (leClass4_exactClass4_of_hasCap4 hecap)
    rw [exactClass4_pow hirr.ne_zero] at hle
    exact badCap_ge W.hi _ (chamber4_exactClass4 θ) hle
  let oldfee (θ : Poly4) : ℚ :=
    if bad θ then ∑ i : Fin 5, (diffRate22 (priceAt W Xstar) yHat i : ℚ) *
      (coord5 (exactClass4 θ) i : ℚ) else 0
  let ai : Fin 5 → ℤ := fun i => max (b0 i : ℤ) (∑ j : Fin 5, mat i j * (coord5 yHat j : ℤ))
  have hai_nn : ∀ i : Fin 5, (0 : ℤ) ≤ ai i := fun i => le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  -- Priority split `Γ_clean = Γ_early ∪ Γ_late`:
  let Γ_late : Finset K := Γ_clean.filter fun γ => ∃ θ ∈ D_set, MvPolynomial.eval (jetPoint M F γ) θ = 0
  let Γ_early : Finset K := Γ_clean \ Γ_late
  let Γ_e (θ : Poly4) : Finset K := Γ_early.filter fun γ => MvPolynomial.eval (jetPoint M F γ) θ = 0
  have hP_van_early : ∀ γ ∈ Γ_early,
      MvPolynomial.eval (jetPoint M F γ) P = 0 ∧
      MvPolynomial.eval (jetPoint M F γ) (hasseZ4 1 P) = 0 := fun γ hγ => by
    have hγc : γ ∈ Γ_clean := (Finset.mem_sdiff.mp hγ).1
    have hγ_nl : γ ∉ Γ_late := (Finset.mem_sdiff.mp hγ).2
    have hD_ev_ne : MvPolynomial.eval (jetPoint M F γ) D ≠ 0 := by
      dsimp only [D]; rw [map_prod, Finset.prod_ne_zero_iff]
      intro θ hθ h0; exact hγ_nl (Finset.mem_filter.mpr ⟨hγc, θ, hθ, h0⟩)
    have hF1_0 : MvPolynomial.eval (jetPoint M F γ) (F_one 1) = 0 := by
      simpa [hasseZ4_zero] using hvan_one 1 0 (by omega) γ (Finset.mem_sdiff.mp hγc).1
    have hP0 : MvPolynomial.eval (jetPoint M F γ) P = 0 := by
      rw [hF1_fac, map_mul, map_pow] at hF1_0
      exact (mul_eq_zero.mp hF1_0).resolve_left (pow_ne_zero 2 hD_ev_ne)
    have hF1_1 : MvPolynomial.eval (jetPoint M F γ) (hasseZ4 1 (F_one 1)) = 0 :=
      hvan_one 1 1 (by rw [hones_g.2.1]) γ (Finset.mem_sdiff.mp hγc).1
    have hPz0 : MvPolynomial.eval (jetPoint M F γ) (hasseZ4 1 P) = 0 := by
      rw [hF1_fac, hasseZ4_mul] at hF1_1
      have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
      rw [hanti, Finset.sum_pair (by decide), hasseZ4_zero, hasseZ4_zero,
        map_add, map_mul, map_mul, map_pow, hP0, mul_zero, add_zero] at hF1_1
      exact (mul_eq_zero.mp hF1_1).resolve_left (pow_ne_zero 2 hD_ev_ne)
    exact ⟨hP0, hPz0⟩
  -- Bound every early moving prime `θ ∈ P_movHi \ D_set` via `cascade_pair_bound_mat` on `P` or `hasseZ4 1 P`!
  let P_earlyMov : Finset Poly4 := P_movHi \ D_set
  have hearlyMov_per : ∀ θ ∈ P_earlyMov,
      ((Γ_e θ).card : ℚ) ≤ (∑ i : Fin 5, (ai i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) + oldfee θ := fun θ hθ => by
    as_aux_lemma =>
      obtain ⟨hθM, hθnD⟩ := Finset.mem_sdiff.mp hθ
      obtain ⟨hθP, ha1, _⟩ := Finset.mem_filter.mp hθM
      have hθ_irr := hP_irr θ hθP
      have ha_lt : θ.degreeOf 3 < p7000 :=
        lt_of_le_of_lt ((exactClass4_le_of_dvd (hne_one 0) (hP_dvd0 θ hθP)).2.trans hcap0_le.2) hA0_lt
      have hnot_both : ¬ (θ ∣ P) ∨ ¬ (θ ∣ hasseZ4 1 P) := by
        by_contra! hboth
        have hd2 : θ ^ 2 ∣ P := pow_dvd_of_forall_hasseZ4_dvd hθ_irr ha1 ha_lt 1 P fun r hr => by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
          · simpa [hasseZ4_zero] using hboth.1
          · exact hboth.2
        have hdF1 : θ ^ 2 ∣ F_one 1 := dvd_trans hd2 ⟨D ^ 2, by rw [hF1_fac]; ring⟩
        exact hθnD (Finset.mem_filter.mpr ⟨hθM, hdF1⟩)
      have hθ_le0 : leClass4 (exactClass4 θ) pRemain :=
        hp_rem θ hθP (fun hn => hθnD (hB_D hn))
      have hyHat_le : leClass4 yHat (cap, A1) := by
        refine ⟨?_, le_rfl⟩
        change leCap4 (qHat q1 Xstar) cap
        by_cases h : cutLevel W ≤ Xstar.2.2.1
        · simp only [cap, comparison, priceAt, decide_eq_true h, ↓reduceIte]
          apply qHat_antitone
          have hch' := hXstar_ch
          unfold Chamber4 at hch'
          change leCap4 (cutPoint W) Xstar
          cases hh : isHiWindow W
          · simp only [cutPoint, hh, Bool.false_eq_true, ↓reduceIte, leCap4]
            simp only [cutLevel, hh, Bool.false_eq_true, ↓reduceIte] at h
            omega
          · simpa only [cutPoint, hh, ↓reduceIte] using hRx
        · simp only [cap, comparison, priceAt, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
          exact leCap4_qHat_le q1 Xstar
      have hbound_mat : ∀ (P2 : Poly4), ¬ (θ ∣ P2) → HasCap4 P2 yHat →
          (∀ γ ∈ Γ_e θ, MvPolynomial.eval (jetPoint M F γ) P2 = 0) →
          ((Γ_e θ).card : ℚ) ≤ (∑ i : Fin 5, (ai i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) + oldfee θ := fun P2 hnd hcap2 hvan2 => by
        by_cases hb : bad θ
        · simp only [oldfee, if_pos hb, ← Finset.sum_add_distrib]
          have hcb := cascade_pair_bound_mat M F hlo hhi Dpole hres h22J hk_le
            (chamber4_exactClass4 θ) (chamber4_qHat q1 Xstar) (badCap_chamber W.hi) hcapch
            (hbad_le θ hθ_irr hb) hyHat_le hθ_irr hnd (hasCap4_exactClass4 θ) hcap2
            hC0_ch hC1_ch hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap hguardCap
            (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1).1)
            (fun γ hγ => (Finset.mem_filter.mp hγ).2) hvan2
            (fun γ hγ => hclean_H0 γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)
            (fun γ hγ => hclean_H1 γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)
          refine hcb.trans (Finset.sum_le_sum fun i _ => ?_)
          rw [← add_mul]
          have hh := extra_rate22 (ordMat i) (mat i) yHat (b0 i)
          rw [Int.cast_sum] at hh
          simp only [Int.cast_mul, Int.cast_natCast] at hh
          exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
        simp only [oldfee, if_neg hb, add_zero]
        obtain ⟨Q, jQ, hQnd, _, hQdeg, hQcap, hQvan⟩ := hecut θ hθ_irr ha1 ha_lt hb
        have hcb := cascade_pair_bound_E M F hlo hhi Dpole hres h22J hk_le
          (chamber4_exactClass4 θ) (chamber4_qHat q1 Xstar) hpc hcapch
          hθ_le0 hyHat_le hθ_irr hnd (hasCap4_exactClass4 θ) hcap2
          hC0_ch hch_common hH0'_ne hH1'_ne hH0'_prim hH0'_deg hH0'_cap hH1'_prim hH1'_deg
          (fun j => hasCap4_mono (c1 := (C1, B1)) (c2 := (eCommon22 W, B1)) ⟨hc_le, le_rfl⟩ (hH1'_cap j))
          hech hQnd (hQcap jQ) hQdeg (fun j => hasCap4_mono (c1 := eClass22 W)
            (c2 := (eCommon22 W, 60000)) ⟨he_le, le_rfl⟩ (hQcap j))
          heA heB heApos rfl heguardCap
          (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1).1)
          (fun γ hγ => (Finset.mem_filter.mp hγ).2) hvan2
          (fun γ hγ => hclean_H0 γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)
          (fun γ hγ => hclean_H1 γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)
          (fun γ hγ r hr => hQvan γ
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1).1 r (hr.trans heg))
        refine hcb.trans (Finset.sum_le_sum fun i _ => ?_)
        have hle_ai : ((∑ j : Fin 5, mat i j * (coord5 yHat j : ℤ) : ℤ) : ℚ) ≤ (ai i : ℚ) := by
          exact_mod_cast le_max_right (b0 i : ℤ) _
        exact mul_le_mul_of_nonneg_right hle_ai (Nat.cast_nonneg _)
      rcases hnot_both with hnd0 | hnd1
      · exact hbound_mat P hnd0 hP_cap (fun γ hγ => (hP_van_early γ (Finset.mem_filter.mp hγ).1).1)
      · exact hbound_mat (hasseZ4 1 P) hnd1 hPz_cap (fun γ hγ => (hP_van_early γ (Finset.mem_filter.mp hγ).1).2)
  -- A point with a narrow terminal factor is assigned to that factor first.
  let Γ_cut (θ : Poly4) := (Γ_θ θ).filter fun γ =>
    θ ∈ P_term ∨ ∀ η ∈ P_termB, MvPolynomial.eval (jetPoint M F γ) η ≠ 0
  have hΓ_term : ∀ θ ∈ P_term, Γ_cut θ = Γ_θ θ := by
    intro θ hθ
    ext γ; simp [Γ_cut, hθ]
  have hΓ_sub : D_set.biUnion Γ_θ ⊆ D_set.biUnion Γ_cut := by
    intro γ hγ
    obtain ⟨θ, hθD, hθγ⟩ := Finset.mem_biUnion.mp hγ
    by_cases hc : ∀ η ∈ P_termB, MvPolynomial.eval (jetPoint M F γ) η ≠ 0
    · exact Finset.mem_biUnion.mpr ⟨θ, hθD, Finset.mem_filter.mpr ⟨hθγ, Or.inr hc⟩⟩
    push_neg at hc
    obtain ⟨η, hηB, hη⟩ := hc
    exact Finset.mem_biUnion.mpr ⟨η, hB_D hηB, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hθγ).1, hη⟩, Or.inl (Finset.mem_filter.mp hηB).1⟩⟩
  have hstage29_per : ∀ (s : ℕ) (hs2 : 2 ≤ s) (hs9 : s ≤ 9) (θ : Poly4), θ ∈ P_st s →
      ((Γ_cut θ).card : ℚ) ≤ ∑ i : Fin 5, (c ⟨s, by omega⟩ i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) := by
    as_aux_lemma =>
      intro s hs2 hs9 θ hθ
      obtain ⟨hθD, hst_eq⟩ := Finset.mem_filter.mp hθ
      obtain ⟨hθM, _⟩ := Finset.mem_filter.mp hθD
      obtain ⟨hθP, ha1, ht1⟩ := Finset.mem_filter.mp hθM
      have hθ_irr := hP_irr θ hθP
      have hθ_in_prev : θ ∈ S_ge (s - 1) := Finset.mem_filter.mpr ⟨hθD, by omega⟩
      have hθ_le_prev : leClass4 (exactClass4 θ) (carrier19 (cur ⟨s - 1, by omega⟩) (reserve19 W)) := by
        refine residual_class19 hR (hS_ge_le_cur (s - 1) (by omega)) (hB_stage (by omega)) hθ_in_prev ?_
        intro hb
        have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
        omega
      have hgp_s : pairGuardsBool kW (carrier19 (cur ⟨s - 1, by omega⟩) (reserve19 W)) (stagePartner20 (W.ones ⟨s, by omega⟩) (reserve19 W)) C0 B0 g0 C1 B1 g1 = true := by
        have hc : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hp2
        · exact hp3
        · exact hp4
        · exact hp5
        · exact hp6
        · exact hp7
        · exact hp8
        · exact hp9
      have hex_partner : ∃ P2 : Poly4, ¬ (θ ∣ P2) ∧ HasCap4 P2 (stagePartner20 (W.ones ⟨s, by omega⟩) (reserve19 W)) ∧
          ∀ γ ∈ Γ_cut θ, MvPolynomial.eval (jetPoint M F γ) P2 = 0 := by
        by_cases hu0 : (exactClass4 θ).1.2.2.1 = 0
        · have hs_eq2 : s = 2 := by dsimp only [stageOf] at hst_eq; rw [ite_eq_left hu0] at hst_eq; omega
          subst hs_eq2
          have ht_lt : (exactClass4 θ).1.2.1 < p7000 :=
            lt_of_le_of_lt ((chamber4_exactClass4 θ).2.1.trans ((exactClass4_le_of_dvd (hne_one 0) (hP_dvd0 θ hθP)).1.1.trans hcap0_le.1.1))
              (hrow_D_lt 0)
          obtain ⟨hcapD2, hndD2, hvanD2⟩ := D2_partner_of_slope_prime M F hθ_irr ht1 ht_lt hu0
          have hθ_le1 : leClass4 (exactClass4 θ) u1 := hθ_le_cur (by decide) hθ_in_prev
          refine ⟨D2 θ, hndD2, hasCap4_mono ?_ hcapD2, fun γ hγ =>
            hvanD2 γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1 (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2⟩
          have h1 := hθ_le1.1; have h2 := hθ_le1.2
          rcases hslope_sel with ⟨hsd, hst, hsu, hsw, hsa⟩
          unfold leClass4 leCap4
          dsimp only [leCap4] at h1
          exact ⟨⟨h1.1.trans hsd, (Nat.add_le_add_right h1.2.1 1).trans hst,
            (Nat.le_add_left 1 _).trans hsu, (Nat.add_le_add_right h1.2.2.2 1).trans hsw⟩, h2.trans hsa⟩
        · dsimp only [stageOf] at hst_eq; rw [ite_eq_right hu0] at hst_eq
          have hkill := stageOf10_killed hs2 hs9 hst_eq
          simp only [killedAt, dite_eq_left (by omega : s < 10)] at hkill
          refine stripped_partner20 P_termB (reserve19 W) (W.ones ⟨s, by omega⟩)
            (jetPoint M F) (F_one ⟨s, by omega⟩) θ (Γ_cut θ) hR
            (fun η hη => (hP_irr η (hB_P hη)).ne_zero)
            (hne_one ⟨s, by omega⟩) (hcap_one ⟨s, by omega⟩) ?_ hkill ?_ ?_
          · apply hP_prod_dvd _ _ _ hB_P
            intro η hη
            have hst := (Finset.mem_filter.mp (Finset.mem_filter.mp hη).1).2
            exact hD_dvd_stage η (hB_D hη) s (by omega) (by omega)
          · intro r hr γ hγ
            exact hvan_one ⟨s, by omega⟩ r hr γ
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1
          · intro γ hγ
            refine (Finset.mem_filter.mp hγ).2.resolve_left ?_
            intro hT
            have he := (Finset.mem_filter.mp hT).2
            dsimp only [stageOf] at he
            rw [ite_eq_right hu0] at he
            omega
      obtain ⟨P2, hnd2, hcap2, hvan2⟩ := hex_partner
      by_cases h2 : 2551 ≤ V.hi ∧ s = 2
      · obtain ⟨hh, rfl⟩ := h2
        have he2g : secondGuards W = true := he_second
        unfold secondGuards at he2g
        rw [if_pos (show 2551 ≤ W.hi from hh)] at he2g
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he2g
        obtain ⟨⟨⟨⟨hypos, hgb⟩, hge⟩, _⟩, _⟩ := he2g
        let xComp := carrier19 (cur 1) (reserve19 W)
        let yComp := stagePartner20 (W.ones 2) (reserve19 W)
        have hx : Chamber4 xComp.1 := chamber_carrier19 _ (hcur_ch 1)
        have hy : Chamber4 yComp.1 := chamber_stagePartner20 _ _
        have hle (i : Fin 5) : secondRate W.hi xComp yComp C0 B0 g0 C1 B1 g1 i ≤ c 2 i := by
          have hr := rawRate_le_prefixMax kW W.ones C0 B0 g0 C1 B1 g1 (reserve19 W) 2 i (by decide)
          have hk : kW - b7000 = W.hi := Nat.add_sub_cancel_left _ _
          simp only [rawRate, hk, show 2551 ≤ W.hi from hh, show (2 : Fin 10).val = 2 from rfl,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, true_and, ↓reduceDIte, ↓reduceIte] at hr
          exact hr
        have hsub : Γ_cut θ ⊆ Γ := fun γ hγ =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1
        have hv : ∀ γ ∈ Γ_cut θ, MvPolynomial.eval (jetPoint M F γ) θ = 0 := fun γ hγ =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2
        by_cases hb : bad θ
        · have hcb := cascade_pair_bound M F hlo hhi Dpole hres h22J hk_le
            (chamber4_exactClass4 θ) hy (badCap_chamber W.hi) hy
            (hbad_le θ hθ_irr hb) (leClass4_refl _) hθ_irr hnd2 (hasCap4_exactClass4 θ) hcap2
            hC0_ch hC1_ch hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap hgb
            hsub hv hvan2
            (fun γ hγ => hclean_H0 γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
            (fun γ hγ => hclean_H1 γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
          refine hcb.trans (Finset.sum_le_sum fun i _ => ?_)
          have hi : pairRatesNat kW (badCap W.hi) yComp C0 B0 g0 C1 B1 g1 i ≤ c 2 i :=
            (le_max_left _ _).trans (hle i)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (Nat.cast_nonneg _)
        have ha_lt : θ.degreeOf 3 < p7000 :=
          lt_of_le_of_lt ((exactClass4_le_of_dvd (hne_one 0) (hP_dvd0 θ hθP)).2.trans hcap0_le.2) hA0_lt
        obtain ⟨Q, jQ, hQnd, _, hQdeg, hQcap, hQvan⟩ := hecut θ hθ_irr ha1 ha_lt hb
        have hcb := cascade_pair_bound_E M F hlo hhi Dpole hres h22J hk_le
          (chamber4_exactClass4 θ) hy hx hy
          hθ_le_prev (leClass4_refl _) hθ_irr hnd2 (hasCap4_exactClass4 θ) hcap2
          hC0_ch hch_common hH0'_ne hH1'_ne hH0'_prim hH0'_deg hH0'_cap hH1'_prim hH1'_deg
          (fun j => hasCap4_mono (c1 := (C1, B1)) (c2 := (eCommon22 W, B1)) ⟨hc_le, le_rfl⟩ (hH1'_cap j))
          hech hQnd (hQcap jQ) hQdeg (fun j => hasCap4_mono (c1 := eClass22 W)
            (c2 := (eCommon22 W, 60000)) ⟨he_le, le_rfl⟩ (hQcap j))
          heA heB hypos rfl hge hsub hv hvan2
          (fun γ hγ => hclean_H0 γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
          (fun γ hγ => hclean_H1 γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
          (fun γ hγ r hr => hQvan γ (hsub hγ) r (hr.trans heg))
        refine hcb.trans (Finset.sum_le_sum fun i _ => ?_)
        let m := earlyMatrix22 kW xComp yComp (eClass22 W) C0 B0 g0 (eCommon22 W) B1 g1 60000 (eRow22 W.hi).A
        let a := ∑ j : Fin 5, m i j * (coord5 yComp j : ℤ)
        have ha : a.toNat ≤ c 2 i := (le_max_right _ _).trans (hle i)
        have hai : a ≤ (c 2 i : ℤ) := by omega
        exact mul_le_mul_of_nonneg_right (show (a : ℚ) ≤ (c 2 i : ℚ) by exact_mod_cast hai) (Nat.cast_nonneg _)
      have hcb := cascade_pair_bound M F hlo hhi Dpole hres h22J hk_le
        (chamber4_exactClass4 θ) (chamber_stagePartner20 (W.ones ⟨s, by omega⟩) (reserve19 W)) (chamber_carrier19 _ (hcur_ch ⟨s - 1, by omega⟩)) (chamber_stagePartner20 (W.ones ⟨s, by omega⟩) (reserve19 W))
        hθ_le_prev (leClass4_refl _)
        hθ_irr hnd2 (hasCap4_exactClass4 θ) hcap2
        hC0_ch hC1_ch hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap hgp_s
        (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
        (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2) hvan2
        (fun γ hγ => hclean_H0 γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => hclean_H1 γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
      refine hcb.trans (Finset.sum_le_sum fun i _ => ?_)
      have hle_c : pairRatesNat kW (carrier19 (cur ⟨s - 1, by omega⟩) (reserve19 W)) (stagePartner20 (W.ones ⟨s, by omega⟩) (reserve19 W)) C0 B0 g0 C1 B1 g1 i ≤
          c ⟨s, by omega⟩ i := by
        have hraw : rawRate kW W.ones C0 B0 g0 C1 B1 g1 (reserve19 W) ⟨s, by omega⟩ i =
            pairRatesNat kW (carrier19 (cur ⟨s - 1, by omega⟩) (reserve19 W)) (stagePartner20 (W.ones ⟨s, by omega⟩) (reserve19 W)) C0 B0 g0 C1 B1 g1 i := by
          have hk : kW - b7000 = V.hi := Nat.add_sub_cancel_left _ _
          unfold rawRate
          simp only [hk, show s ≠ 0 by omega, show s ≠ 1 by omega, h2, and_false, ↓reduceDIte, ↓reduceIte]
          rfl
        rw [← hraw]; exact rawRate_le_prefixMax kW W.ones C0 B0 g0 C1 B1 g1 (reserve19 W) ⟨s, by omega⟩ i (by change s ≠ 0; omega)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle_c) (Nat.cast_nonneg _)
  set tp := termParams W
  set exA := tp.1
  set EB := tp.2.1
  set EH := tp.2.2
  let charge (θ : Poly4) : ℕ := if heavy θ then EH else EB
  let inc := increment20 W EB EH
  let bonus (θ : Poly4) : ℚ := (((exactClass4 θ).2 : ℚ) - 1) * (inc : ℚ) / 397
  let bFee := (uB - nh) * EB + nh * EH + inc
  have hscharge : ∑ θ ∈ P_termB, ((charge θ : ℚ) + bonus θ) ≤ (bFee : ℚ) := by
    apply bonus20 P_termB charge (fun θ => (exactClass4 θ).2) _ inc (charge_eq19 P_termB heavy EB EH)
    change ∑ θ ∈ P_termB, coord5 (exactClass4 θ) 4 ≤ 398
    exact (Finset.sum_le_sum_of_subset_of_nonneg (hB_stage (m := 9) le_rfl)
      (fun _ _ _ => Nat.zero_le _)).trans ((hS_ge_le_cur 9 (by decide) 4).trans h89_ok.2.2.2.2.2)
  let last := carrier19 u9 (reserve19 W)
  have hW8_le_hi : ((W.ones ⟨8, by decide⟩).S * T7000 + M.overhead.toNat * ((W.ones ⟨8, by decide⟩).D + (W.ones ⟨8, by decide⟩).w) - 1) / 9 ≤
      (if isHiWindow W then 4770000 else 3970000) := by
    have hmul : M.overhead.toNat * ((W.ones ⟨8, by decide⟩).D + (W.ones ⟨8, by decide⟩).w) ≤
        W.hi * ((W.ones ⟨8, by decide⟩).D + (W.ones ⟨8, by decide⟩).w) :=
      Nat.mul_le_mul_right _ hW_hi
    exact (Nat.div_le_div_right (by omega)).trans h89_sel.2.2.2.2.1
  have hu9_w_le : u9.1.2.2.2 ≤ 11 := by
    have h8 : u9.1.2.2.2 ≤ (cur ⟨8, by decide⟩).1.2.2.2 := by
      rw [show u9 = curOfOnes W.ones ⟨9, by decide⟩ from rfl, curOfOnes_succ]; exact min_le_left _ _
    have h7 : (cur ⟨8, by decide⟩).1.2.2.2 ≤ (W.ones ⟨8, by decide⟩).w / 9 := by
      have h8g : (W.ones ⟨7 + 1, by decide⟩).g = 8 := hones_g.2.2.2.2.2.2.2.2.1
      rw [show cur ⟨8, by decide⟩ = curOfOnes W.ones ⟨8, by decide⟩ from rfl, curOfOnes_succ]
      dsimp only; rw [h8g]
      exact (min_le_right _ _).trans (Nat.div_le_div_right (min_le_left _ _))
    have hwm : (W.ones ⟨8, by decide⟩).w / 9 ≤ 11 := by
      have h := h89_sel.2.1; split_ifs at h <;> omega
    omega
  have hlastWidth : last.1.2.2.2 ≤ 11 := (carrier_width19 _ _).trans hu9_w_le
  have hlastCh : Chamber4 last.1 := chamber_carrier19 _ (hcur_ch ⟨9, by decide⟩)
  have hterm_per : ∀ θ ∈ P_term,
      (¬ isTierB θ → ((Γ_θ θ).card : ℚ) ≤ ∑ i : Fin 5, ((c9 i + exA i : ℕ) : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) ∧
      (isTierB θ → ((Γ_θ θ).card : ℚ) ≤ (∑ i : Fin 5, (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) + ((charge θ : ℚ) + bonus θ)) := by
    as_aux_lemma =>
      intro θ hθ
      obtain ⟨hθD, hst10⟩ := Finset.mem_filter.mp hθ
      obtain ⟨hθM, _⟩ := Finset.mem_filter.mp hθD
      obtain ⟨hθP, ha1, _⟩ := Finset.mem_filter.mp hθM
      have hθ_irr := hP_irr θ hθP
      have hu_pos : 1 ≤ (exactClass4 θ).1.2.2.1 := by
        by_contra h0; dsimp only [stageOf] at hst10; rw [ite_eq_left (by omega)] at hst10; omega
      have hdvd8 : θ ^ 9 ∣ F_one ⟨8, by decide⟩ := by
        have h := hD_dvd_stage θ hθD 8 (by decide) (by omega)
        have h8g : (V.ones ⟨8, by decide⟩).g = 8 := hones_g.2.2.2.2.2.2.2.2.1
        rwa [h8g] at h
      have hdvd9 : θ ^ 2 ∣ F_one ⟨9, by decide⟩ := by
        have h := hD_dvd_stage θ hθD 9 (by decide) (by omega)
        have h9g : (V.ones ⟨9, by decide⟩).g = 1 := hones_g.2.2.2.2.2.2.2.2.2
        rwa [h9g] at h
      have hθ_le9 : leClass4 (exactClass4 θ) u9 := hθ_le_cur (by decide) (Finset.mem_filter.mpr ⟨hθD, by omega⟩)
      -- Helper: bound `|Γ_sub|` given coprime `G4` of cap `tierPartnerCap bk mCap`!
      have hcut_tier : ∀ (bk : ℕ × ℕ × ℕ × ℕ) (mCap : Class4) (G4 : Poly4) (Γ_sub : Finset K),
          2 * bk.2.2.1 ≤ bk.2.1 → bk.2.1 + mCap.1.2.2.2 ≤ bk.1 + mCap.1.1 → Chamber4 mCap.1 →
          leClass4 (exactClass4 θ) mCap →
          pairGuardsBool kW mCap (tierPartnerCap bk mCap) C0 B0 g0 C1 B1 g1 = true →
          ¬ (θ ∣ G4) → HasCap4 G4 (tierPartnerCap bk (exactClass4 θ)) →
          Γ_sub ⊆ Γ_θ θ → (∀ γ ∈ Γ_sub, MvPolynomial.eval (jetPoint M F γ) G4 = 0) →
          (Γ_sub.card : ℚ) ≤ ∑ i : Fin 5, (pairRatesNat kW mCap (tierPartnerCap bk mCap) C0 B0 g0 C1 B1 g1 i : ℚ) *
            (coord5 (exactClass4 θ) i : ℚ) := fun bk mCap G4 Γ_sub hbk1 hbk2 hmCh hθ_m hgp hnd hcapG hsub hvanG => by
        have hG_le : leClass4 (tierPartnerCap bk (exactClass4 θ)) (tierPartnerCap bk mCap) :=
          ⟨⟨Nat.add_le_add_left hθ_m.1.1 _, Nat.add_le_add_left hθ_m.1.2.2.2 _,
            Nat.add_le_add_left hθ_m.1.2.2.1 _, Nat.add_le_add_left hθ_m.1.2.2.2 _⟩,
           Nat.add_le_add_left hθ_m.2 _⟩
        exact cascade_pair_bound M F hlo hhi Dpole hres h22J hk_le
          (chamber4_exactClass4 θ) (chamber4_tierPartnerCap hbk1 hbk2 hmCh)
          hmCh (chamber4_tierPartnerCap hbk1 hbk2 hmCh)
          hθ_m (leClass4_refl _)
          hθ_irr hnd (hasCap4_exactClass4 θ) (hasCap4_mono hG_le hcapG)
          hC0_ch hC1_ch hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap hgp
          (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hsub hγ)).1).1)
          (fun γ hγ => (Finset.mem_filter.mp (hsub hγ)).2) hvanG
          (fun γ hγ => hclean_H0 γ (Finset.mem_filter.mp (hsub hγ)).1)
          (fun γ hγ => hclean_H1 γ (Finset.mem_filter.mp (hsub hγ)).1)
      -- Split LO (`W.hi ≤ 2550`) vs HI (`2551 ≤ W.lo`)!
      rcases hwin_sel.2.2 with hlo_win | hhi_win
      · -- LO band (`1058 ≤ M.overhead ≤ 2550`, `isHiWindow W = false`, zero exceptions!):
        have hM_hi_lo : M.overhead ≤ 2550 := by have := hW_hi; omega
        have hnotHi : isHiWindow W = false := by
          unfold isHiWindow; rw [decide_eq_false_iff_not]; omega
        have hvLo : isHiWindow V = false := hnotHi
        have hcuts : (W.hi ≤ 2110 ∨ 2110 < W.lo) ∧ (W.hi ≤ 2280 ∨ 2280 < W.lo) ∧
            (W.hi ≤ 2450 ∨ 2450 < W.lo) := by
          have hg : secondGuards W = true := he_second
          unfold secondGuards at hg
          rw [if_neg (by omega : ¬ 2551 ≤ W.hi)] at hg
          exact of_decide_eq_true hg
        have e2110 : W.hi ≤ 2110 ↔ M.overhead.toNat ≤ 2110 := by omega
        have e2280 : W.hi ≤ 2280 ↔ M.overhead.toNat ≤ 2280 := by omega
        have e2450 : W.hi ≤ 2450 ↔ M.overhead.toNat ≤ 2450 := by omega
        simp only [hnotHi, Bool.false_eq_true, ↓reduceIte] at h89_sel hW8_le_hi hpA
        obtain ⟨G4, hndG, hcapG, hvanG⟩ := anchor25q_partner_of_posE_prime_lo M F hlo hM_hi_lo
          (hP1_ne ⟨8, by decide⟩) (hP1_amb ⟨8, by decide⟩)
          (hP1_ne ⟨9, by decide⟩) (hP1_amb ⟨9, by decide⟩)
          h89_sel.1 h89_sel.2.1 h89_sel.2.2.1 h89_sel.2.2.2.1 (hW8_le_hi.trans (by decide))
          hθ_irr hu_pos ha1 hdvd8 hdvd9
        constructor
        · intro hnotB
          have hθ_last : leClass4 (exactClass4 θ) last := by
            refine residual_class19 hR (hS_ge_le_cur 9 (by decide)) (hB_stage le_rfl)
              (Finset.mem_filter.mpr ⟨hθD, by omega⟩) ?_
            exact fun hb => hnotB (Finset.mem_filter.mp hb).2
          have hn : ¬ narrow θ := fun h => hnotB ⟨h, fun he => (Bool.noConfusion (hnotHi.symm.trans he))⟩
          have hbk_eq : Koala7000.Anchor25Q.tierBankLo M.overhead.toNat (exactClass4 θ).1.1 (exactClass4 θ).1.2.2.2 (exactClass4 θ).1.2.2.1 =
              tierABank W := by
            unfold Koala7000.Anchor25Q.tierBankLo Koala7000.Anchor25QCert.tierBankLo tierABank
            simp only [hnotHi, Bool.false_eq_true, ↓reduceIte]
            simp only [narrow, hvLo, Bool.false_eq_true, ↓reduceIte] at hn
            rw [if_neg (fun h => hn ⟨h.1, h.2.1, by omega⟩), if_neg hn]
          rw [hbk_eq] at hcapG
          have hcnt := hcut_tier (tierABank W) last G4 (Γ_θ θ)
            (by unfold tierABank; simp only [hnotHi, Bool.false_eq_true, ↓reduceIte]; decide)
            (by unfold tierABank; simp only [hnotHi, Bool.false_eq_true, ↓reduceIte]; have := hlastWidth; omega)
            hlastCh hθ_last hpA hndG hcapG (Subset.refl _)
            (fun γ hγ => hvanG γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1 (Finset.mem_filter.mp hγ).2)
          refine hcnt.trans (Finset.sum_le_sum fun i _ => ?_)
          have hle_ex : pairRatesNat kW last (tierPartnerCap (tierABank W) last) C0 B0 g0 C1 B1 g1 i ≤ c9 i + exA i := by
            dsimp only [exA, tp, termParams]; simp only [hnotHi, Bool.false_eq_true, ↓reduceIte]; rw [Nat.add_comm]; exact Nat.le_add_of_sub_le le_rfl
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle_ex) (Nat.cast_nonneg _)
        · intro hisB
          have hno : ¬ heavy θ := fun hh => Bool.noConfusion (hnotHi.symm.trans hh.1)
          have hzero : bonus θ = 0 := by simp [bonus, inc, increment20, hnotHi]
          rw [show charge θ = EB from ite_eq_right hno, hzero, add_zero]
          have hn := hisB.1
          simp only [narrow, hvLo, Bool.false_eq_true, ↓reduceIte] at hn
          obtain ⟨hw2, hu1, hd7⟩ := hn
          have ht2 : (exactClass4 θ).1.2.1 ≤ 2 := by have := (chamber4_exactClass4 θ).2.2.1; omega
          have ha398 : (exactClass4 θ).2 ≤ 398 := hθ_le9.2.trans h89_sel.2.2.2.2.2
          by_cases hd5 : (exactClass4 θ).1.1 ≤ 5
          · have hbk_eq : Koala7000.Anchor25Q.tierBankLo M.overhead.toNat (exactClass4 θ).1.1 (exactClass4 θ).1.2.2.2 (exactClass4 θ).1.2.2.1 =
                tierB1Bank W := by
              unfold Koala7000.Anchor25Q.tierBankLo Koala7000.Anchor25QCert.tierBankLo tierB1Bank
              simp only [hnotHi, Bool.false_eq_true, ↓reduceIte, hw2, hu1, hd5, and_self, e2110, e2280, e2450]
            rw [hbk_eq] at hcapG
            have hθ_m : leClass4 (exactClass4 θ) (tierB1Max W) := by
              unfold tierB1Max; rw [hnotHi]; exact leClass4_mk hd5 ht2 (le_of_eq hu1) (le_of_eq hw2) ha398
            have hcnt := hcut_tier (tierB1Bank W) (tierB1Max W) G4 (Γ_θ θ)
              (by unfold tierB1Bank; simp only [hnotHi, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> decide)
              (by unfold tierB1Bank tierB1Max; simp only [hnotHi, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> decide)
              (by unfold tierB1Max; rw [hnotHi]; unfold Chamber4; decide)
              hθ_m hpB1 hndG hcapG (Subset.refl _)
              (fun γ hγ => hvanG γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1 (Finset.mem_filter.mp hγ).2)
            set rB1 := pairRatesNat kW (tierB1Max W) (tierPartnerCap (tierB1Bank W) (tierB1Max W)) C0 B0 g0 C1 B1 g1
            have hstep1 : ∑ i : Fin 5, (rB1 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) ≤
                (∑ i : Fin 5, (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) +
                ∑ i : Fin 5, ((rB1 i - c9 i : ℕ) : ℚ) * (coord5 (tierB1Max W) i : ℚ) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 : (rB1 i : ℚ) ≤ (c9 i : ℚ) + ((rB1 i - c9 i : ℕ) : ℚ) := by exact_mod_cast (show rB1 i ≤ c9 i + (rB1 i - c9 i) by omega)
              have h2 : (coord5 (exactClass4 θ) i : ℚ) ≤ (coord5 (tierB1Max W) i : ℚ) := by
                fin_cases i <;> exact_mod_cast (by first | exact hθ_m.1.1 | exact hθ_m.1.2.1 | exact hθ_m.1.2.2.1 | exact hθ_m.1.2.2.2 | exact hθ_m.2)
              calc (rB1 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)
                  ≤ ((c9 i : ℚ) + ((rB1 i - c9 i : ℕ) : ℚ)) * (coord5 (exactClass4 θ) i : ℚ) :=
                    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
                _ = (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) + ((rB1 i - c9 i : ℕ) : ℚ) * (coord5 (exactClass4 θ) i : ℚ) :=
                    add_mul _ _ _
                _ ≤ (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) + ((rB1 i - c9 i : ℕ) : ℚ) * (coord5 (tierB1Max W) i : ℚ) :=
                    add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
            have hEB1 : ∑ i : Fin 5, ((rB1 i - c9 i : ℕ) : ℚ) * (coord5 (tierB1Max W) i : ℚ) ≤ (EB : ℚ) := by
              have hnat : (∑ i : Fin 5, (rB1 i - c9 i) * coord5 (tierB1Max W) i) ≤ EB := by
                dsimp only [EB, tp, termParams]
                simp only [hnotHi, Bool.false_eq_true, ↓reduceIte]
                exact (Nat.le_add_right _ _).trans (le_max_left _ _)
              exact_mod_cast hnat
            exact hcnt.trans (hstep1.trans (add_le_add le_rfl hEB1))
          · have hbk_eq : Koala7000.Anchor25Q.tierBankLo M.overhead.toNat (exactClass4 θ).1.1 (exactClass4 θ).1.2.2.2 (exactClass4 θ).1.2.2.1 =
                tierB2Bank W := by
              unfold Koala7000.Anchor25Q.tierBankLo Koala7000.Anchor25QCert.tierBankLo tierB2Bank
              simp only [hnotHi, Bool.false_eq_true, ↓reduceIte, hw2, hu1, hd5, hd7, and_self, and_false, e2110, e2280]
            rw [hbk_eq] at hcapG
            have hθ_m : leClass4 (exactClass4 θ) tierB2Max :=
              leClass4_mk hd7 ht2 (le_of_eq hu1) (le_of_eq hw2) ha398
            have hcnt := hcut_tier (tierB2Bank W) tierB2Max G4 (Γ_θ θ)
              (by unfold tierB2Bank; simp only [hnotHi, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> decide)
              (by unfold tierB2Bank tierB2Max; simp only [hnotHi, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> decide)
              (by unfold tierB2Max Chamber4; decide)
              hθ_m hpB2 hndG hcapG (Subset.refl _)
              (fun γ hγ => hvanG γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1 (Finset.mem_filter.mp hγ).2)
            set rB2 := pairRatesNat kW tierB2Max (tierPartnerCap (tierB2Bank W) tierB2Max) C0 B0 g0 C1 B1 g1
            have hstep1 : ∑ i : Fin 5, (rB2 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) ≤
                (∑ i : Fin 5, (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) +
                ∑ i : Fin 5, ((rB2 i - c9 i : ℕ) : ℚ) * (coord5 tierB2Max i : ℚ) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 : (rB2 i : ℚ) ≤ (c9 i : ℚ) + ((rB2 i - c9 i : ℕ) : ℚ) := by exact_mod_cast (show rB2 i ≤ c9 i + (rB2 i - c9 i) by omega)
              have h2 : (coord5 (exactClass4 θ) i : ℚ) ≤ (coord5 tierB2Max i : ℚ) := by
                fin_cases i <;> exact_mod_cast (by first | exact hθ_m.1.1 | exact hθ_m.1.2.1 | exact hθ_m.1.2.2.1 | exact hθ_m.1.2.2.2 | exact hθ_m.2)
              calc (rB2 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)
                  ≤ ((c9 i : ℚ) + ((rB2 i - c9 i : ℕ) : ℚ)) * (coord5 (exactClass4 θ) i : ℚ) :=
                    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
                _ = (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) + ((rB2 i - c9 i : ℕ) : ℚ) * (coord5 (exactClass4 θ) i : ℚ) :=
                    add_mul _ _ _
                _ ≤ (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) + ((rB2 i - c9 i : ℕ) : ℚ) * (coord5 tierB2Max i : ℚ) :=
                    add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
            have hEB2 : ∑ i : Fin 5, ((rB2 i - c9 i : ℕ) : ℚ) * (coord5 tierB2Max i : ℚ) ≤ (EB : ℚ) := by
              have hnat : (∑ i : Fin 5, (rB2 i - c9 i) * coord5 tierB2Max i) ≤ EB := by
                dsimp only [EB, tp, termParams]
                simp only [hnotHi, Bool.false_eq_true, ↓reduceIte]
                exact (Nat.le_add_right _ _).trans (le_max_right _ _)
              exact_mod_cast hnat
            exact hcnt.trans (hstep1.trans (add_le_add le_rfl hEB2))
      · -- HI band (`2551 ≤ M.overhead ≤ 3600`, `isHiWindow W = true`, `≤ 2` moving-value exceptions on `r=2,h=1,d≤5`!):
        have hM_lo_hi : 2551 ≤ M.overhead := by have := hW_lo; omega
        have hIsHi : isHiWindow W = true := by unfold isHiWindow; rw [decide_eq_true_iff]; exact hhi_win
        simp only [hIsHi, ↓reduceIte] at h89_sel hW8_le_hi hpA
        obtain ⟨Vs, G4, hVs_card, hVs_spec, hndG, hcapG, hvanG⟩ := anchor25q_partner_of_posE_prime_hi M F hM_lo_hi hhi
          (hP1_ne ⟨8, by decide⟩) (hP1_amb ⟨8, by decide⟩)
          (hP1_ne ⟨9, by decide⟩) (hP1_amb ⟨9, by decide⟩)
          h89_sel.1 h89_sel.2.1 h89_sel.2.2.1 h89_sel.2.2.2.1 (hW8_le_hi.trans (by decide))
          hθ_irr hu_pos ha1 hdvd8 hdvd9
        constructor
        · intro hnotB
          have hθ_last : leClass4 (exactClass4 θ) last := by
            refine residual_class19 hR (hS_ge_le_cur 9 (by decide)) (hB_stage le_rfl)
              (Finset.mem_filter.mpr ⟨hθD, by omega⟩) ?_
            exact fun hb => hnotB (Finset.mem_filter.mp hb).2
          by_cases hn : narrow θ
          · have hc : HasPartner M F cheap θ := by
              by_contra hc
              exact hnotB ⟨hn, fun _ => hc⟩
            obtain ⟨G, hG, hnd, hv⟩ := hc
            have heq : cheapBank = tierABank W := by
              unfold cheapBank tierABank
              rw [if_pos hIsHi]
              exact generic_cap21 _ _ _ _ (by decide)
            have hhi' : 2551 ≤ W.hi := by have := hW_hi'; omega
            have hfit : secondGuards W = true := he_second
            unfold secondGuards at hfit
            rw [if_pos hhi'] at hfit
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
            have hh : 22 ≤ last.1.1 ∧ 6 ≤ last.1.2.2.2 ∧ 2 ≤ last.1.2.2.1 ∧ u9.2 ≤ last.2 :=
              hfit.1.2
            have hle : leClass4 cheap (tierPartnerCap (tierABank W) last) := by
              unfold cheap
              rw [heq]
              exact ⟨⟨Nat.add_le_add_left hh.1 _, Nat.add_le_add_left hh.2.1 _,
                Nat.add_le_add_left hh.2.2.1 _, Nat.add_le_add_left hh.2.1 _⟩,
                Nat.add_le_add_left hh.2.2.2 _⟩
            have hvan : ∀ γ ∈ Γ_θ θ, MvPolynomial.eval (jetPoint M F γ) G = 0 := fun γ hγ =>
              hv γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1 (Finset.mem_filter.mp hγ).2
            have h1 : 2 * (tierABank W).2.2.1 ≤ (tierABank W).2.1 := by
              unfold tierABank; split_ifs <;> decide
            have h2 : (tierABank W).2.1 + last.1.2.2.2 ≤ (tierABank W).1 + last.1.1 := by
              unfold tierABank; split_ifs <;> dsimp only <;> omega
            have hpθ : θ.degreeOf 3 < p7000 :=
              (hθ_le9.2.trans h89_sel.2.2.2.2.2).trans_lt (by decide)
            have hcnt := charge_pair21 M F hlo hhi Dpole hres h22J W hk_le hsrc
              (chamber4_exactClass4 θ) hlastCh (chamber4_tierPartnerCap h1 h2 hlastCh) hθ_last
              hθ_irr hnd hu_pos ha1 hpθ (hasCap4_exactClass4 θ) (hasCap4_mono hle hG)
              hC0_ch hC1_ch hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap
              hpA (Γ_pair := Γ_θ θ)
              (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)
              (fun γ hγ => (Finset.mem_filter.mp hγ).2) hvan
              (fun γ hγ => hclean_H0 γ (Finset.mem_filter.mp hγ).1)
              (fun γ hγ => hclean_H1 γ (Finset.mem_filter.mp hγ).1)
            refine hcnt.trans (Finset.sum_le_sum fun i _ => ?_)
            have hi : rates21 W last (tierPartnerCap (tierABank W) last) i ≤ c9 i + exA i := by
              dsimp only [exA, tp, termParams]; rw [if_pos hIsHi, Nat.add_comm]; exact Nat.le_add_of_sub_le le_rfl
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (Nat.cast_nonneg _)
          have hvHi : isHiWindow V = true := hIsHi
          simp only [narrow, hvHi, ↓reduceIte] at hn
          have hn' : ¬ ((exactClass4 θ).1.2.2.2 ≤ 3 ∧ (exactClass4 θ).1.1 ≤ 11) := by
            have hc := (chamber4_exactClass4 θ).2.2.1
            omega
          have hVs_empty : Vs = ∅ := by
            have hcond : ¬ ((exactClass4 θ).1.2.2.2 = 2 ∧ (exactClass4 θ).1.2.2.1 = 1 ∧ (exactClass4 θ).1.1 ≤ 5) := by omega
            rw [if_neg hcond] at hVs_card
            exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hVs_card)
          have hbk_eq : Koala7000.Anchor25Q.tierBankHi M.overhead.toNat (exactClass4 θ).1.1 (exactClass4 θ).1.2.2.2 (exactClass4 θ).1.2.2.1 =
              tierABank W := by
            unfold tierABank
            rw [if_pos hIsHi]
            exact generic_cap21 _ _ _ _ hn'
          rw [hbk_eq] at hcapG
          have hvanG_all : ∀ γ ∈ Γ_θ θ, MvPolynomial.eval (jetPoint M F γ) G4 = 0 := fun γ hγ => by
            rcases hvanG γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1 (Finset.mem_filter.mp hγ).2 with ⟨V, hV, _⟩ | hG0
            · rw [hVs_empty] at hV; exact absurd hV (Finset.notMem_empty V)
            · exact hG0
          have h1 : 2 * (tierABank W).2.2.1 ≤ (tierABank W).2.1 := by
            unfold tierABank; split_ifs <;> decide
          have h2 : (tierABank W).2.1 + last.1.2.2.2 ≤ (tierABank W).1 + last.1.1 := by
            unfold tierABank; split_ifs <;> dsimp only <;> omega
          have hG_le : leClass4 (tierPartnerCap (tierABank W) (exactClass4 θ)) (tierPartnerCap (tierABank W) last) :=
            ⟨⟨Nat.add_le_add_left hθ_last.1.1 _, Nat.add_le_add_left hθ_last.1.2.2.2 _,
              Nat.add_le_add_left hθ_last.1.2.2.1 _, Nat.add_le_add_left hθ_last.1.2.2.2 _⟩,
             Nat.add_le_add_left hθ_last.2 _⟩
          have hpθ : θ.degreeOf 3 < p7000 :=
            (hθ_le9.2.trans h89_sel.2.2.2.2.2).trans_lt (by decide)
          have hcnt := charge_pair21 M F hlo hhi Dpole hres h22J W hk_le hsrc
            (chamber4_exactClass4 θ) hlastCh (chamber4_tierPartnerCap h1 h2 hlastCh) hθ_last
            hθ_irr hndG hu_pos ha1 hpθ (hasCap4_exactClass4 θ) (hasCap4_mono hG_le hcapG)
            hC0_ch hC1_ch hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap
            hpA (Γ_pair := Γ_θ θ)
            (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)
            (fun γ hγ => (Finset.mem_filter.mp hγ).2) hvanG_all
            (fun γ hγ => hclean_H0 γ (Finset.mem_filter.mp hγ).1)
            (fun γ hγ => hclean_H1 γ (Finset.mem_filter.mp hγ).1)
          refine hcnt.trans (Finset.sum_le_sum fun i _ => ?_)
          have hle_ex : rates21 W last (tierPartnerCap (tierABank W) last) i ≤ c9 i + exA i := by
            dsimp only [exA, tp, termParams]; rw [if_pos hIsHi, Nat.add_comm]; exact Nat.le_add_of_sub_le le_rfl
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle_ex) (Nat.cast_nonneg _)
        · intro hisB
          have hVhi : isHiWindow V = true := hIsHi
          have hn := hisB.1
          simp only [narrow, hVhi, ↓reduceIte] at hn
          obtain ⟨hw2, hw3, hu1, hd11⟩ := hn
          have ha398 : (exactClass4 θ).2 ≤ 398 := hθ_le9.2.trans h89_sel.2.2.2.2.2
          -- Split `Γ_θ θ` into moving-value exception shifts `Γ_V` (cost `≤ tierHiExc W`) and `Γ_G` (vanishing on `G4`)!
          let Γ_V : Finset K := (Γ_θ θ).filter fun γ => ∃ V ∈ Vs, MvPolynomial.eval (jetPoint M F γ) V = 0
          let Γ_G : Finset K := (Γ_θ θ).filter fun γ => MvPolynomial.eval (jetPoint M F γ) G4 = 0
          have hsplit_VG : ((Γ_θ θ).card : ℚ) ≤ (Γ_G.card : ℚ) + (Γ_V.card : ℚ) := by
            have hsub : Γ_θ θ ⊆ Γ_G ∪ Γ_V := fun γ hγ => by
              rcases hvanG γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1 (Finset.mem_filter.mp hγ).2 with hV | hG
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hV⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hG⟩)
            exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hV_cnt : (Γ_V.card : ℚ) ≤ (tierHiExc W : ℚ) := by
            simp only [tierHiExc, hIsHi, ↓reduceIte]
            by_cases hvcond : (exactClass4 θ).1.2.2.2 = 2 ∧ (exactClass4 θ).1.2.2.1 = 1 ∧ (exactClass4 θ).1.1 ≤ 5
            · have hd5 := hvcond.2.2
              rw [if_pos hvcond] at hVs_card
              have hbi : Γ_V.card ≤ ∑ V ∈ Vs, ((Γ_θ θ).filter fun γ => MvPolynomial.eval (jetPoint M F γ) V = 0).card := by
                have hsub : Γ_V ⊆ Vs.biUnion fun V => (Γ_θ θ).filter fun γ => MvPolynomial.eval (jetPoint M F γ) V = 0 := by
                  intro γ hγ; obtain ⟨hγθ, V, hV, hV0⟩ := Finset.mem_filter.mp hγ
                  exact Finset.mem_biUnion.mpr ⟨V, hV, Finset.mem_filter.mpr ⟨hγθ, hV0⟩⟩
                exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
              have hperV : ∀ V ∈ Vs, ((Γ_θ θ).filter fun γ => MvPolynomial.eval (jetPoint M F γ) V = 0).card ≤ 398 + 5 * p7000 := fun V hV => by
                obtain ⟨hVne, hVcap⟩ := hVs_spec V hV
                have hmv := moving_value_count M F (by omega) Dpole hres (show (exactClass4 θ).2 < p7000 by unfold p7000; omega)
                  hVne hVcap (Γ_R := (Γ_θ θ).filter fun γ => MvPolynomial.eval (jetPoint M F γ) V = 0)
                  (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
                  (fun γ hγ => (Finset.mem_filter.mp hγ).2)
                have hmul5 : p7000 * (exactClass4 θ).1.1 ≤ 5 * p7000 := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hd5
                omega
              have hnat : Γ_V.card ≤ 2 * (398 + 5 * p7000) := by
                calc Γ_V.card ≤ ∑ V ∈ Vs, (398 + 5 * p7000) := hbi.trans (Finset.sum_le_sum hperV)
                  _ = Vs.card * (398 + 5 * p7000) := Finset.sum_const_nat fun _ _ => rfl
                  _ ≤ 2 * (398 + 5 * p7000) := Nat.mul_le_mul_right _ hVs_card
              exact_mod_cast hnat
            · rw [if_neg hvcond] at hVs_card
              have hV_emp : Vs = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hVs_card)
              have hΓV_emp : Γ_V = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ ⟨V, hV, _⟩ => by rw [hV_emp] at hV; exact Finset.notMem_empty V hV
              rw [hΓV_emp, Finset.card_empty, Nat.cast_zero]; exact Nat.cast_nonneg _
          obtain ⟨d, hd3, hguard, he, hθ_m, hcap⟩ := narrow_price23 W M.overhead.toNat
            hW_lo' hW_hi' hIsHi hpB3 he_second (exactClass4 θ) (chamber4_exactClass4 θ) hw3 hu1 hd11 ha398
          have hcapG' := hasCap4_mono hcap hcapG
          have hcntG := charge_narrow20 M F hlo hhi Dpole hres h22J W d hd3 hk_le hsrc
            (chamber4_exactClass4 θ) hθ_m ha1 hθ_irr hndG rfl hu_pos (hasCap4_exactClass4 θ) hcapG'
            hC0_ch hC1_ch hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap
            hguard he (R := inc) (Γ_pair := Γ_G)
            (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
            (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
            (fun γ hγ => (Finset.mem_filter.mp hγ).2)
            (fun γ hγ => hclean_H0 γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
            (fun γ hγ => hclean_H1 γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
          have hcharge : charge θ = if 6 ≤ (exactClass4 θ).1.1 then EH else EB := by
            have hh : heavy θ ↔ 6 ≤ (exactClass4 θ).1.1 :=
              ⟨fun h => h.2.1, fun h => ⟨hVhi, h, hd11⟩⟩
            simp only [charge, hh]
          rw [hcharge, ← add_assoc]
          exact (hsplit_VG.trans (add_le_add le_rfl hV_cnt)).trans hcntG
  -- Step 7: Assemble the four-tier terminal excess `≤ termExcessNat W Xstar`!
  have hterm_excess :
      (bFee : ℚ) + ∑ θ ∈ P_termA, ∑ i : Fin 5, (exA i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) ≤
      (termExcessNat W Xstar : ℚ) := by
    as_aux_lemma =>
      have hP_term_eq : P_term = S_ge 9 := by
        ext θ; simp only [P_term, P_st, S_ge, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by have := (hstageOf_bd θ).2; omega⟩⟩
      have hdisj_AB : Disjoint P_termA P_termB := by
        rw [Finset.disjoint_left]; intro θ h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion_AB : P_termA ∪ P_termB = P_term := by
        ext θ; simp only [Finset.mem_union, P_termA, P_termB, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => if hb : isTierB θ then Or.inr ⟨h, hb⟩ else Or.inl ⟨h, hb⟩⟩
      have hsum_term_le : ∀ i : Fin 4,
          (∑ θ ∈ P_termA, coord5 (exactClass4 θ) i.castSucc) + (∑ θ ∈ P_termB, coord5 (exactClass4 θ) i.castSucc) ≤
          min (coord5 u9 i.castSucc) (coord5 (Xstar, 0) i.castSucc) := fun i => by
        rw [← Finset.sum_union hdisj_AB, hunion_AB]
        refine le_min ?_ ?_
        · rw [hP_term_eq]; exact hS_ge_le_cur 9 (by decide) i.castSucc
        · rw [← hXstar_sum i]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
      have hsum_term_a :
          (∑ θ ∈ P_termA, coord5 (exactClass4 θ) 4) + (∑ θ ∈ P_termB, coord5 (exactClass4 θ) 4) ≤ u9.2 := by
        rw [← Finset.sum_union hdisj_AB, hunion_AB, hP_term_eq]
        exact hS_ge_le_cur 9 (by decide) 4
      have hA0 : ∑ θ ∈ P_termA, coord5 (exactClass4 θ) 0 ≤ min u9.1.1 Xstar.1 - (uB + 5 * nh) := by
        have h := hsum_term_le 0
        change (∑ θ ∈ P_termA, coord5 (exactClass4 θ) 0) + (∑ θ ∈ P_termB, coord5 (exactClass4 θ) 0) ≤ min u9.1.1 Xstar.1 at h
        exact Nat.le_sub_of_add_le ((Nat.add_le_add_left hB_degrees _).trans h)
      have hA1 : ∑ θ ∈ P_termA, coord5 (exactClass4 θ) 1 ≤ min u9.1.2.1 Xstar.2.1 - uB := by
        have h := hsum_term_le 1
        change (∑ θ ∈ P_termA, coord5 (exactClass4 θ) 1) + (∑ θ ∈ P_termB, coord5 (exactClass4 θ) 1) ≤ min u9.1.2.1 Xstar.2.1 at h
        exact Nat.le_sub_of_add_le ((Nat.add_le_add_left hB_t _).trans h)
      have hA2 : ∑ θ ∈ P_termA, coord5 (exactClass4 θ) 2 ≤ min u9.1.2.2.1 Xstar.2.2.1 - uB := by
        have h := hsum_term_le 2
        change (∑ θ ∈ P_termA, coord5 (exactClass4 θ) 2) + (∑ θ ∈ P_termB, coord5 (exactClass4 θ) 2) ≤ min u9.1.2.2.1 Xstar.2.2.1 at h
        exact Nat.le_sub_of_add_le ((Nat.add_le_add_left hB_u.le _).trans h)
      have hA3 : ∑ θ ∈ P_termA, coord5 (exactClass4 θ) 3 ≤ min u9.1.2.2.2 Xstar.2.2.2 - 2 * uB := by
        have h := hsum_term_le 3
        change (∑ θ ∈ P_termA, coord5 (exactClass4 θ) 3) + (∑ θ ∈ P_termB, coord5 (exactClass4 θ) 3) ≤ min u9.1.2.2.2 Xstar.2.2.2 at h
        exact Nat.le_sub_of_add_le ((Nat.add_le_add_left hB_w _).trans h)
      have hA4 : ∑ θ ∈ P_termA, coord5 (exactClass4 θ) 4 ≤ u9.2 - uB :=
        Nat.le_sub_of_add_le ((Nat.add_le_add_left hB_a _).trans hsum_term_a)
      have huB_le : uB ≤ min u9.1.2.2.1 Xstar.2.2.1 := by
        have h := hsum_term_le 2
        change (∑ θ ∈ P_termA, coord5 (exactClass4 θ) 2) + (∑ θ ∈ P_termB, coord5 (exactClass4 θ) 2) ≤ min u9.1.2.2.1 Xstar.2.2.1 at h
        exact hB_u.le.trans ((Nat.le_add_left _ _).trans h)
      have hnat : bFee + ∑ i : Fin 5, exA i * ∑ θ ∈ P_termA, coord5 (exactClass4 θ) i ≤ termExcessNat W Xstar := by
        rw [Fin.sum_univ_five]
        dsimp only [bFee, termExcessNat, tp, EB, EH, exA]
        rw [show W.ones = V.ones from rfl]
        refine residual_joint19 W uB nh (min u9.1.1 Xstar.1) (min u9.1.2.1 Xstar.2.1)
          (min u9.1.2.2.1 Xstar.2.2.1) (min u9.1.2.2.2 Xstar.2.2.2) u9.2
          (exA 0) (exA 1) (exA 2) (exA 3) (exA 4) EB EH _ _ _ _ _ rfl hth heheavy hnh hnh0 hA0 hA1 hA2 hA3 hA4 huB_le ?_
        intro hall
        have hem : P_termA = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro θ hθ
          have hterm : θ ∈ P_term := (Finset.mem_filter.mp hθ).1
          have hst10 := (Finset.mem_filter.mp hterm).2
          have hu_pos : 1 ≤ (exactClass4 θ).1.2.2.1 := by
            by_contra h0
            dsimp only [stageOf] at hst10
            rw [ite_eq_left (by omega)] at hst10
            omega
          have hs : coord5 (exactClass4 θ) 2 ≤ ∑ ψ ∈ P_termA, coord5 (exactClass4 ψ) 2 :=
            Finset.single_le_sum (fun ψ _ => Nat.zero_le (coord5 (exactClass4 ψ) 2)) hθ
          change (exactClass4 θ).1.2.2.1 ≤ _ at hs
          rw [← hall, Nat.sub_self] at hA2
          exact Nat.not_succ_le_zero 0 ((hu_pos.trans hs).trans hA2)
        rw [hem]
        simp
      have hswap : ∑ θ ∈ P_termA, ∑ i : Fin 5, (exA i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) =
          ((∑ i : Fin 5, exA i * ∑ θ ∈ P_termA, coord5 (exactClass4 θ) i : ℕ) : ℚ) := by
        rw [Finset.sum_comm, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]; push_cast; rfl
      rw [hswap]
      exact_mod_cast hnat
  -- Step 8: Telescoping Abel identity on `P_st0 ∪ P_earlyMov ∪ D_set` -> `reverseExpr (priceAt W Xstar) Xstar ≤ budget`!
  let P_earlyAll : Finset Poly4 := P_st0 ∪ P_earlyMov
  have hdisj_st0_em : Disjoint P_st0 P_earlyMov := by
    rw [Finset.disjoint_left]; intro θ h1 h2
    have a1 := (Finset.mem_filter.mp h1).2.1
    have a2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2.1; omega
  have hdisj_eA_D : Disjoint P_earlyAll D_set := by
    rw [Finset.disjoint_left]; intro θ h1 h2
    rcases Finset.mem_union.mp h1 with hst | hem
    · have a1 := (Finset.mem_filter.mp hst).2.1
      have a2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1; omega
    · exact (Finset.mem_sdiff.mp hem).2 h2
  have hunion_eA_D_sub : P_earlyAll ∪ D_set ⊆ Primes :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
      ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))) hD_sub
  -- Cover `Γ_clean` by `P_zonly ∪ P_statLo ∪ P_movVal ∪ (early on P_st0 ∪ P_earlyMov) ∪ (late on D_set)`:
  have hclean_cov : Γ_clean ⊆ P_zonly.biUnion Γ_θ ∪ P_statLo.biUnion Γ_θ ∪ P_movVal.biUnion Γ_θ ∪
      P_st0.biUnion Γ_θ ∪ P_earlyMov.biUnion Γ_e ∪ D_set.biUnion Γ_θ := fun γ hγ => by
    by_cases hlate : γ ∈ Γ_late
    · obtain ⟨_, θ, hθD, hθ0⟩ := Finset.mem_filter.mp hlate
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨θ, hθD, Finset.mem_filter.mpr ⟨hγ, hθ0⟩⟩)
    · have hγe : γ ∈ Γ_early := Finset.mem_sdiff.mpr ⟨hγ, hlate⟩
      obtain ⟨θ, hθP, hθ0⟩ := hP_cov γ hγ
      have hγθ : γ ∈ Γ_θ θ := Finset.mem_filter.mpr ⟨hγ, hθ0⟩
      by_cases hd0 : (exactClass4 θ).1.1 = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨θ, Finset.mem_filter.mpr ⟨hθP, hd0⟩, hγθ⟩)))))
      · by_cases ha0 : (exactClass4 θ).2 = 0
        · by_cases hu0 : (exactClass4 θ).1.2.2.1 = 0
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨θ, Finset.mem_filter.mpr ⟨hθP, by omega, ha0, hu0⟩, hγθ⟩)))))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨θ, Finset.mem_filter.mpr ⟨hθP, ha0, by omega⟩, hγθ⟩)))
        · by_cases ht0 : (exactClass4 θ).1.2.1 = 0
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨θ, Finset.mem_filter.mpr ⟨hθP, by omega, by omega, ht0⟩, hγθ⟩))))
          · have hθM : θ ∈ P_movHi := Finset.mem_filter.mpr ⟨hθP, by omega, by omega⟩
            by_cases hθD : θ ∈ D_set
            · exact absurd (Finset.mem_filter.mpr ⟨hγ, θ, hθD, hθ0⟩) hlate
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨θ, Finset.mem_sdiff.mpr ⟨hθM, hθD⟩, Finset.mem_filter.mpr ⟨hγe, hθ0⟩⟩))
  -- Bound the early + late dynamic parts:
  let eCoord (i : Fin 5) : ℕ := ∑ θ ∈ P_earlyAll, coord5 (exactClass4 θ) i
  let sCoord (k : ℕ) (i : Fin 5) : ℕ := ∑ θ ∈ S_ge k, coord5 (exactClass4 θ) i
  have hS_ge_1_eq : S_ge 1 = D_set := by
    ext θ; simp only [S_ge, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, (hstageOf_bd θ).1⟩⟩
  let Ebad := P_earlyMov.filter bad
  have hEsub : Ebad ⊆ Primes := fun θ hθ =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hθ).1).1).1
  have hEcoords (i : Fin 5) :
      ∑ θ ∈ Ebad, coord5 (exactClass4 θ) i ≤ diffBound22 (priceAt W Xstar) i := by
    as_aux_lemma =>
      let d := eOrder22 W.hi + 1
      have hd : 0 < d := Nat.succ_pos _
      have hprod := hP_prod_dvd Ebad d Pearly hEsub (fun θ hθ => (Finset.mem_filter.mp hθ).2)
      have hle := leClass4_trans (exactClass4_le_of_dvd hene hprod)
        (leClass4_exactClass4_of_hasCap4 hecap)
      rw [exactClass4_prod Ebad (fun θ => θ ^ d)
        (fun θ hθ => pow_ne_zero _ (hP_irr θ (hEsub hθ)).ne_zero)] at hle
      have hsum : ∑ θ ∈ Ebad, coord5 (exactClass4 (θ ^ d)) i =
          d * ∑ θ ∈ Ebad, coord5 (exactClass4 θ) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        rw [exactClass4_pow (hP_irr θ (hEsub hθ)).ne_zero d]
        fin_cases i <;> rfl
      change _ ≤ coord5 (eClass22 W) i / d
      rw [Nat.le_div_iff_mul_le hd, mul_comm, ← hsum]
      fin_cases i
      · exact hle.1.1
      · exact hle.1.2.1
      · exact hle.1.2.2.1
      · exact hle.1.2.2.2
      · exact hle.2
  have hEfee : ∑ θ ∈ P_earlyMov, oldfee θ ≤ (earlyExtra22 (priceAt W Xstar) yHat : ℚ) := by
    as_aux_lemma =>
      simp only [oldfee, ← Finset.sum_filter]
      rw [Finset.sum_comm]
      unfold earlyExtra22
      rw [Int.cast_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum, Int.cast_mul, Int.cast_natCast, ← Nat.cast_sum]
      have hn : 0 ≤ diffRate22 (priceAt W Xstar) yHat i := le_max_left _ _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hEcoords i) (by exact_mod_cast hn)
  have hearly_tot : ((P_st0.biUnion Γ_θ).card : ℚ) + ((P_earlyMov.biUnion Γ_e).card : ℚ) ≤
      (∑ i : Fin 5, (ai i : ℚ) * (eCoord i : ℚ)) + (earlyExtra22 (priceAt W Xstar) yHat : ℚ) := by
    have h1 : ((P_st0.biUnion Γ_θ).card : ℚ) ≤ ∑ θ ∈ P_st0, ∑ i : Fin 5, (ai i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) := by
      refine (show ((P_st0.biUnion Γ_θ).card : ℚ) ≤ ∑ θ ∈ P_st0, ((Γ_θ θ).card : ℚ) from by exact_mod_cast Finset.card_biUnion_le).trans ?_
      refine Finset.sum_le_sum fun θ hθ => (hst0_per θ hθ).trans (Finset.sum_le_sum fun i _ => ?_)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left (b0 i : ℤ) _) (Nat.cast_nonneg _)
    have h2 : ((P_earlyMov.biUnion Γ_e).card : ℚ) ≤
        ∑ θ ∈ P_earlyMov, ((∑ i : Fin 5, (ai i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) + oldfee θ) :=
      (show ((P_earlyMov.biUnion Γ_e).card : ℚ) ≤ ∑ θ ∈ P_earlyMov, ((Γ_e θ).card : ℚ) from by exact_mod_cast Finset.card_biUnion_le).trans
        (Finset.sum_le_sum hearlyMov_per)
    rw [Finset.sum_add_distrib] at h2
    have h2' := h2.trans (add_le_add le_rfl hEfee)
    calc ((P_st0.biUnion Γ_θ).card : ℚ) + ((P_earlyMov.biUnion Γ_e).card : ℚ)
        ≤ (∑ θ ∈ P_st0, ∑ i : Fin 5, (ai i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) +
          ((∑ θ ∈ P_earlyMov, ∑ i : Fin 5, (ai i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) + (earlyExtra22 (priceAt W Xstar) yHat : ℚ)) := add_le_add h1 h2'
      _ = (∑ θ ∈ P_earlyAll, ∑ i : Fin 5, (ai i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) + (earlyExtra22 (priceAt W Xstar) yHat : ℚ) := by
          rw [← add_assoc, ← Finset.sum_union hdisj_st0_em]
      _ = (∑ i : Fin 5, (ai i : ℚ) * (eCoord i : ℚ)) + (earlyExtra22 (priceAt W Xstar) yHat : ℚ) := by
          apply congrArg (· + (earlyExtra22 (priceAt W Xstar) yHat : ℚ))
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]; dsimp only [eCoord]; rw [Nat.cast_sum]
  have hlate_tot : ((D_set.biUnion Γ_θ).card : ℚ) ≤
      (termExcessNat W Xstar : ℚ) +
      ∑ i : Fin 5, ((c1 i : ℚ) * (sCoord 1 i : ℚ) +
        ∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ i - c ⟨j.1 + 1, by omega⟩ i : ℕ) : ℚ) * (sCoord (j.1 + 1) i : ℚ)) := by
    as_aux_lemma =>
      have hbi : ((D_set.biUnion Γ_θ).card : ℚ) ≤ ∑ θ ∈ D_set, ((Γ_cut θ).card : ℚ) := by
        exact_mod_cast (Finset.card_le_card hΓ_sub).trans Finset.card_biUnion_le
      -- Fiber `D_set` by `stageOf θ ∈ Icc 2 10`:
      have hfib : ∑ θ ∈ D_set, ((Γ_cut θ).card : ℚ) =
          (∑ s ∈ Finset.Icc 2 9, ∑ θ ∈ P_st s, ((Γ_cut θ).card : ℚ)) + ∑ θ ∈ P_term, ((Γ_θ θ).card : ℚ) := by
        have he : ∑ θ ∈ P_term, ((Γ_θ θ).card : ℚ) = ∑ θ ∈ P_term, ((Γ_cut θ).card : ℚ) :=
          Finset.sum_congr rfl fun θ hθ => by rw [hΓ_term θ hθ]
        rw [he]
        have hI : Finset.Icc 2 10 = insert 10 (Finset.Icc 2 9) := by decide
        rw [← Finset.sum_fiberwise_of_maps_to (g := stageOf) (t := Finset.Icc 2 10)
          (fun θ _ => Finset.mem_Icc.mpr (hstageOf_bd θ)), hI, Finset.sum_insert (by decide), add_comm]
      have hdisj_AB : Disjoint P_termA P_termB := by
        rw [Finset.disjoint_left]; intro θ h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion_AB : P_termA ∪ P_termB = P_term := by
        ext θ; simp only [Finset.mem_union, P_termA, P_termB, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => if hb : isTierB θ then Or.inr ⟨h, hb⟩ else Or.inl ⟨h, hb⟩⟩
      have hterm_sum : ∑ θ ∈ P_term, ((Γ_θ θ).card : ℚ) ≤
          (∑ θ ∈ P_term, ∑ i : Fin 5, (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) + (termExcessNat W Xstar : ℚ) := by
        rw [← hunion_AB, Finset.sum_union hdisj_AB, Finset.sum_union hdisj_AB]
        have hA : ∑ θ ∈ P_termA, ((Γ_θ θ).card : ℚ) ≤
            (∑ θ ∈ P_termA, ∑ i : Fin 5, (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) +
            (∑ θ ∈ P_termA, ∑ i : Fin 5, (exA i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun θ hθ => ?_
          obtain ⟨hθT, hnotB⟩ := Finset.mem_filter.mp hθ
          refine ((hterm_per θ hθT).1 hnotB).trans_eq ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by push_cast; ring
        have hB : ∑ θ ∈ P_termB, ((Γ_θ θ).card : ℚ) ≤
            (∑ θ ∈ P_termB, ∑ i : Fin 5, (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) + (bFee : ℚ) := by
          calc ∑ θ ∈ P_termB, ((Γ_θ θ).card : ℚ)
              ≤ ∑ θ ∈ P_termB, ((∑ i : Fin 5, (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) + ((charge θ : ℚ) + bonus θ)) :=
                Finset.sum_le_sum fun θ hθ => (hterm_per θ (Finset.mem_filter.mp hθ).1).2 (Finset.mem_filter.mp hθ).2
            _ ≤ (∑ θ ∈ P_termB, ∑ i : Fin 5, (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) + (bFee : ℚ) := by
                rw [Finset.sum_add_distrib]
                exact add_le_add le_rfl hscharge
        linarith only [hA, hB, hterm_excess]
      have h29_sum : ∑ s ∈ Finset.Icc 2 9, ∑ θ ∈ P_st s, ((Γ_cut θ).card : ℚ) ≤
          ∑ s ∈ Finset.Icc 2 9, if hs : s < 10 then
            ∑ θ ∈ P_st s, ∑ i : Fin 5, (c ⟨s, hs⟩ i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) else 0 := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hsr := Finset.mem_Icc.mp hs
        rw [dite_eq_left (by omega : s < 10)]
        exact Finset.sum_le_sum fun θ hθ => hstage29_per s hsr.1 hsr.2 θ hθ
      -- Exact Abel telescoping per axis `i : Fin 5`:
      have htelesc : (∑ s ∈ Finset.Icc 2 9, if hs : s < 10 then
              ∑ θ ∈ P_st s, ∑ i : Fin 5, (c ⟨s, hs⟩ i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) else 0) +
            (∑ θ ∈ P_term, ∑ i : Fin 5, (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) =
          ∑ i : Fin 5, ((c1 i : ℚ) * (sCoord 1 i : ℚ) +
            ∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ i - c ⟨j.1 + 1, by omega⟩ i : ℕ) : ℚ) * (sCoord (j.1 + 1) i : ℚ)) := by
        have hdiff_S : ∀ (s : ℕ) (i : Fin 5), 2 ≤ s → s ≤ 8 →
            (∑ θ ∈ P_st s, coord5 (exactClass4 θ) i) + sCoord s i = sCoord (s - 1) i := fun s i hs2 hs8 => by
          dsimp only [P_st, sCoord, S_ge]
          rw [← Finset.sum_union]
          · congr 1; ext θ; simp only [Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => h.elim (fun ⟨hD, he⟩ => ⟨hD, by omega⟩) (fun ⟨hD, hl⟩ => ⟨hD, by omega⟩),
              fun ⟨hD, hl⟩ => if he : stageOf θ = s then Or.inl ⟨hD, he⟩ else Or.inr ⟨hD, by omega⟩⟩
          · rw [Finset.disjoint_left]; intro θ h1 h2
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
        have h9_S : ∀ i : Fin 5,
            (∑ θ ∈ P_st 9, coord5 (exactClass4 θ) i) + (∑ θ ∈ P_term, coord5 (exactClass4 θ) i) = sCoord 8 i := fun i => by
          dsimp only [P_st, P_term, sCoord, S_ge]
          rw [← Finset.sum_union]
          · congr 1; ext θ; simp only [Finset.mem_union, Finset.mem_filter]
            have hbd := hstageOf_bd θ
            exact ⟨fun h => h.elim (fun ⟨hD, he⟩ => ⟨hD, by omega⟩) (fun ⟨hD, he⟩ => ⟨hD, by omega⟩),
              fun ⟨hD, hl⟩ => if he : stageOf θ = 9 then Or.inl ⟨hD, he⟩ else Or.inr ⟨hD, by omega⟩⟩
          · rw [Finset.disjoint_left]; intro θ h1 h2
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
        have hI29 : Finset.Icc 2 9 = {2, 3, 4, 5, 6, 7, 8, 9} := by decide
        have hswap1 : (∑ s ∈ Finset.Icc 2 9, if hs : s < 10 then
              ∑ θ ∈ P_st s, ∑ i : Fin 5, (c ⟨s, hs⟩ i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) else 0) =
            ∑ i : Fin 5, ∑ s ∈ Finset.Icc 2 9, if hs : s < 10 then
              (c ⟨s, hs⟩ i : ℚ) * ((∑ θ ∈ P_st s, coord5 (exactClass4 θ) i : ℕ) : ℚ) else 0 := by
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs10 : s < 10 := by have := (Finset.mem_Icc.mp hs).2; omega
          simp only [dite_eq_left hs10]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]; push_cast; rfl
        have hswap2 : (∑ θ ∈ P_term, ∑ i : Fin 5, (c9 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ)) =
            ∑ i : Fin 5, (c9 i : ℚ) * ((∑ θ ∈ P_term, coord5 (exactClass4 θ) i : ℕ) : ℚ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]; push_cast; rfl
        rw [hswap1, hswap2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsum29 : ∀ f : ℕ → ℚ, ∑ s ∈ Finset.Icc 2 9, f s =
            f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := fun f => by
          rw [hI29]
          repeat (rw [Finset.sum_insert (by decide)])
          rw [Finset.sum_singleton]; ring
        have hfin8 : ∀ f : Fin 8 → ℚ, ∑ j : Fin 8, f j =
            f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
            f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ := fun f => by
          rw [Fin.sum_univ_eight]; rfl
        rw [hsum29, hfin8]
        dsimp only
        simp only [dite_eq_left (by decide : 2 < 10),
          dite_eq_left (by decide : 3 < 10), dite_eq_left (by decide : 4 < 10), dite_eq_left (by decide : 5 < 10),
          dite_eq_left (by decide : 6 < 10), dite_eq_left (by decide : 7 < 10), dite_eq_left (by decide : 8 < 10),
          dite_eq_left (by decide : 9 < 10)]
        have hc12 : c ⟨1, by decide⟩ i ≤ c ⟨2, by decide⟩ i := prefixMax_mono kW W.ones C0 B0 g0 C1 B1 g1 (reserve19 W) 1 (by decide) i
        have hc23 : c ⟨2, by decide⟩ i ≤ c ⟨3, by decide⟩ i := prefixMax_mono kW W.ones C0 B0 g0 C1 B1 g1 (reserve19 W) 2 (by decide) i
        have hc34 : c ⟨3, by decide⟩ i ≤ c ⟨4, by decide⟩ i := prefixMax_mono kW W.ones C0 B0 g0 C1 B1 g1 (reserve19 W) 3 (by decide) i
        have hc45 : c ⟨4, by decide⟩ i ≤ c ⟨5, by decide⟩ i := prefixMax_mono kW W.ones C0 B0 g0 C1 B1 g1 (reserve19 W) 4 (by decide) i
        have hc56 : c ⟨5, by decide⟩ i ≤ c ⟨6, by decide⟩ i := prefixMax_mono kW W.ones C0 B0 g0 C1 B1 g1 (reserve19 W) 5 (by decide) i
        have hc67 : c ⟨6, by decide⟩ i ≤ c ⟨7, by decide⟩ i := prefixMax_mono kW W.ones C0 B0 g0 C1 B1 g1 (reserve19 W) 6 (by decide) i
        have hc78 : c ⟨7, by decide⟩ i ≤ c ⟨8, by decide⟩ i := prefixMax_mono kW W.ones C0 B0 g0 C1 B1 g1 (reserve19 W) 7 (by decide) i
        have hc89 : c ⟨8, by decide⟩ i ≤ c ⟨9, by decide⟩ i := prefixMax_mono kW W.ones C0 B0 g0 C1 B1 g1 (reserve19 W) 8 (by decide) i
        rw [Nat.cast_sub hc12, Nat.cast_sub hc23, Nat.cast_sub hc34, Nat.cast_sub hc45,
          Nat.cast_sub hc56, Nat.cast_sub hc67, Nat.cast_sub hc78, Nat.cast_sub hc89]
        have hd2 : ((∑ θ ∈ P_st 2, coord5 (exactClass4 θ) i : ℕ) : ℚ) + (sCoord 2 i : ℚ) = (sCoord 1 i : ℚ) := by exact_mod_cast hdiff_S 2 i (by decide) (by decide)
        have hd3 : ((∑ θ ∈ P_st 3, coord5 (exactClass4 θ) i : ℕ) : ℚ) + (sCoord 3 i : ℚ) = (sCoord 2 i : ℚ) := by exact_mod_cast hdiff_S 3 i (by decide) (by decide)
        have hd4 : ((∑ θ ∈ P_st 4, coord5 (exactClass4 θ) i : ℕ) : ℚ) + (sCoord 4 i : ℚ) = (sCoord 3 i : ℚ) := by exact_mod_cast hdiff_S 4 i (by decide) (by decide)
        have hd5 : ((∑ θ ∈ P_st 5, coord5 (exactClass4 θ) i : ℕ) : ℚ) + (sCoord 5 i : ℚ) = (sCoord 4 i : ℚ) := by exact_mod_cast hdiff_S 5 i (by decide) (by decide)
        have hd6 : ((∑ θ ∈ P_st 6, coord5 (exactClass4 θ) i : ℕ) : ℚ) + (sCoord 6 i : ℚ) = (sCoord 5 i : ℚ) := by exact_mod_cast hdiff_S 6 i (by decide) (by decide)
        have hd7 : ((∑ θ ∈ P_st 7, coord5 (exactClass4 θ) i : ℕ) : ℚ) + (sCoord 7 i : ℚ) = (sCoord 6 i : ℚ) := by exact_mod_cast hdiff_S 7 i (by decide) (by decide)
        have hd8 : ((∑ θ ∈ P_st 8, coord5 (exactClass4 θ) i : ℕ) : ℚ) + (sCoord 8 i : ℚ) = (sCoord 7 i : ℚ) := by exact_mod_cast hdiff_S 8 i (by decide) (by decide)
        have hd9 : ((∑ θ ∈ P_st 9, coord5 (exactClass4 θ) i : ℕ) : ℚ) + ((∑ θ ∈ P_term, coord5 (exactClass4 θ) i : ℕ) : ℚ) = (sCoord 8 i : ℚ) := by exact_mod_cast h9_S i
        dsimp only [c1, c9]
        linear_combination (c ⟨2, by decide⟩ i : ℚ) * hd2 + (c ⟨3, by decide⟩ i : ℚ) * hd3 +
          (c ⟨4, by decide⟩ i : ℚ) * hd4 + (c ⟨5, by decide⟩ i : ℚ) * hd5 +
          (c ⟨6, by decide⟩ i : ℚ) * hd6 + (c ⟨7, by decide⟩ i : ℚ) * hd7 +
          (c ⟨8, by decide⟩ i : ℚ) * hd8 + (c ⟨9, by decide⟩ i : ℚ) * hd9
      linarith only [hbi, hfib, hterm_sum, h29_sum, htelesc]
  -- Compare axis-by-axis against `reverseExpr (priceAt W Xstar) Xstar`!
  have hsum_e_s1 : ∀ i : Fin 5, eCoord i + sCoord 1 i ≤ coord5 u0 i := fun i => by
    dsimp only [eCoord, sCoord]; rw [hS_ge_1_eq, ← Finset.sum_union hdisj_eA_D]
    exact hsum_sub_le (P_earlyAll ∪ D_set) hunion_eA_D_sub i
  have haxis03 : ∀ i : Fin 4,
      (ai i.castSucc : ℚ) * (eCoord i.castSucc : ℚ) + (c1 i.castSucc : ℚ) * (sCoord 1 i.castSucc : ℚ) +
        ∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ i.castSucc - c ⟨j.1 + 1, by omega⟩ i.castSucc : ℕ) : ℚ) *
          (sCoord (j.1 + 1) i.castSucc : ℚ) ≤
      (c1 i.castSucc : ℚ) * (coord5 u0 i.castSucc : ℚ) +
        (∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ i.castSucc - c ⟨j.1 + 1, by omega⟩ i.castSucc : ℕ) : ℚ) *
          (coord5 (cur ⟨j.1 + 1, by omega⟩) i.castSucc : ℚ)) -
        (penCoord W i (coord5 (Xstar, 0) i.castSucc) : ℚ) +
        ((ai i.castSucc : ℚ) - (c1 i.castSucc : ℚ)) * ((coord5 u0 i.castSucc - coord5 (Xstar, 0) i.castSucc : ℕ) : ℚ) := fun i => by
    as_aux_lemma =>
      have hx_eq : sCoord 1 i.castSucc = coord5 (Xstar, 0) i.castSucc := by
        dsimp only [sCoord]; rw [hS_ge_1_eq]; exact hXstar_sum i
      have he_le : eCoord i.castSucc ≤ coord5 u0 i.castSucc - coord5 (Xstar, 0) i.castSucc := by
        have := hsum_e_s1 i.castSucc; omega
      have hx_le_u0 : coord5 (Xstar, 0) i.castSucc ≤ coord5 u0 i.castSucc := by
        have := hsum_e_s1 i.castSucc; omega
      have hfirst : (ai i.castSucc : ℚ) * (eCoord i.castSucc : ℚ) + (c1 i.castSucc : ℚ) * (sCoord 1 i.castSucc : ℚ) ≤
          (c1 i.castSucc : ℚ) * (coord5 u0 i.castSucc : ℚ) +
          ((ai i.castSucc : ℚ) - (c1 i.castSucc : ℚ)) * ((coord5 u0 i.castSucc - coord5 (Xstar, 0) i.castSucc : ℕ) : ℚ) := by
        have hm : (ai i.castSucc : ℚ) * (eCoord i.castSucc : ℚ) ≤
            (ai i.castSucc : ℚ) * ((coord5 u0 i.castSucc - coord5 (Xstar, 0) i.castSucc : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast he_le) (by exact_mod_cast hai_nn i.castSucc)
        rw [hx_eq]
        rw [Nat.cast_sub hx_le_u0] at hm ⊢
        linarith only [hm]
      have hpen_step : ∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ i.castSucc - c ⟨j.1 + 1, by omega⟩ i.castSucc : ℕ) : ℚ) *
            (sCoord (j.1 + 1) i.castSucc : ℚ) ≤
          (∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ i.castSucc - c ⟨j.1 + 1, by omega⟩ i.castSucc : ℕ) : ℚ) *
            (coord5 (cur ⟨j.1 + 1, by omega⟩) i.castSucc : ℚ)) -
          (penCoord W i (coord5 (Xstar, 0) i.castSucc) : ℚ) := by
        unfold penCoord; rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hs_le_u : sCoord (j.1 + 1) i.castSucc ≤ coord5 (cur ⟨j.1 + 1, by omega⟩) i.castSucc :=
          hS_ge_le_cur (j.1 + 1) (by omega) i.castSucc
        have hs_le_x : sCoord (j.1 + 1) i.castSucc ≤ coord5 (Xstar, 0) i.castSucc := by
          rw [← hXstar_sum i]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
        have hsub_nat : sCoord (j.1 + 1) i.castSucc +
            (coord5 (cur ⟨j.1 + 1, by omega⟩) i.castSucc - coord5 (Xstar, 0) i.castSucc) ≤
            coord5 (cur ⟨j.1 + 1, by omega⟩) i.castSucc := by omega
        have hsub_Q : (sCoord (j.1 + 1) i.castSucc : ℚ) ≤
            (coord5 (cur ⟨j.1 + 1, by omega⟩) i.castSucc : ℚ) -
            ((coord5 (cur ⟨j.1 + 1, by omega⟩) i.castSucc - coord5 (Xstar, 0) i.castSucc : ℕ) : ℚ) := by
          have : ((sCoord (j.1 + 1) i.castSucc +
              (coord5 (cur ⟨j.1 + 1, by omega⟩) i.castSucc - coord5 (Xstar, 0) i.castSucc) : ℕ) : ℚ) ≤
              (coord5 (cur ⟨j.1 + 1, by omega⟩) i.castSucc : ℚ) := by exact_mod_cast hsub_nat
          push_cast at this; linarith only [this]
        have hm := mul_le_mul_of_nonneg_left hsub_Q
          (Nat.cast_nonneg (c ⟨j.1 + 2, by omega⟩ i.castSucc - c ⟨j.1 + 1, by omega⟩ i.castSucc))
        push_cast
        rw [mul_sub] at hm
        exact hm
      linarith only [hfirst, hpen_step]
  have haxis4 :
      (ai 4 : ℚ) * (eCoord 4 : ℚ) + (c1 4 : ℚ) * (sCoord 1 4 : ℚ) +
        ∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 4 - c ⟨j.1 + 1, by omega⟩ 4 : ℕ) : ℚ) * (sCoord (j.1 + 1) 4 : ℚ) ≤
      (c1 4 : ℚ) * (u0.2 : ℚ) +
        (∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 4 - c ⟨j.1 + 1, by omega⟩ 4 : ℕ) : ℚ) * (coord5 (cur ⟨j.1 + 1, by omega⟩) 4 : ℚ)) +
        ((max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) : ℤ) : ℚ) * (u0.2 : ℚ) := by
    as_aux_lemma =>
      have h4sum : (eCoord 4 : ℚ) + (sCoord 1 4 : ℚ) ≤ (u0.2 : ℚ) := by exact_mod_cast hsum_e_s1 4
      have hfirst4 : (ai 4 : ℚ) * (eCoord 4 : ℚ) + (c1 4 : ℚ) * (sCoord 1 4 : ℚ) ≤
          (c1 4 : ℚ) * (u0.2 : ℚ) + ((max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) : ℤ) : ℚ) * (u0.2 : ℚ) := by
        have hm1 : (ai 4 : ℚ) ≤ (c1 4 : ℚ) + ((max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) : ℤ) : ℚ) := by
          have : ai 4 ≤ (c1 4 : ℤ) + max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) := by
            have := le_max_right (0 : ℤ) (ai 4 - (c1 4 : ℤ)); omega
          exact_mod_cast this
        have hm2 : (c1 4 : ℚ) ≤ (c1 4 : ℚ) + ((max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) : ℤ) : ℚ) := by
          have : (0 : ℤ) ≤ max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) := le_max_left _ _
          have : (0 : ℚ) ≤ ((max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) : ℤ) : ℚ) := by exact_mod_cast this
          linarith only [this]
        have hnn : (0 : ℚ) ≤ (c1 4 : ℚ) + ((max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) : ℤ) : ℚ) :=
          le_trans (Nat.cast_nonneg _) hm2
        calc (ai 4 : ℚ) * (eCoord 4 : ℚ) + (c1 4 : ℚ) * (sCoord 1 4 : ℚ)
            ≤ ((c1 4 : ℚ) + ((max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) : ℤ) : ℚ)) * (eCoord 4 : ℚ) +
              ((c1 4 : ℚ) + ((max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) : ℤ) : ℚ)) * (sCoord 1 4 : ℚ) :=
              add_le_add (mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg _))
                (mul_le_mul_of_nonneg_right hm2 (Nat.cast_nonneg _))
          _ = ((c1 4 : ℚ) + ((max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) : ℤ) : ℚ)) * ((eCoord 4 : ℚ) + (sCoord 1 4 : ℚ)) := (mul_add _ _ _).symm
          _ ≤ ((c1 4 : ℚ) + ((max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) : ℤ) : ℚ)) * (u0.2 : ℚ) := mul_le_mul_of_nonneg_left h4sum hnn
          _ = (c1 4 : ℚ) * (u0.2 : ℚ) + ((max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) : ℤ) : ℚ) * (u0.2 : ℚ) := add_mul _ _ _
      have hrest4 : ∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 4 - c ⟨j.1 + 1, by omega⟩ 4 : ℕ) : ℚ) * (sCoord (j.1 + 1) 4 : ℚ) ≤
          ∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 4 - c ⟨j.1 + 1, by omega⟩ 4 : ℕ) : ℚ) * (coord5 (cur ⟨j.1 + 1, by omega⟩) 4 : ℚ) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast hS_ge_le_cur (j.1 + 1) (by omega) 4) (Nat.cast_nonneg _)
      linarith only [hfirst4, hrest4]
  -- Combine `Γ_s0 ∪ Γ_s1` + fixed groups + early + late ≤ `(reverseExpr (priceAt W Xstar) Xstar : ℚ)`!
  have hΓ_card : (Γ.card : ℚ) ≤
      ((Γ_s0 ∪ Γ_s1).card : ℚ) + ((P_zonly.biUnion Γ_θ).card : ℚ) +
      ((P_statLo.biUnion Γ_θ).card : ℚ) + ((P_movVal.biUnion Γ_θ).card : ℚ) +
      (((P_st0.biUnion Γ_θ).card : ℚ) + ((P_earlyMov.biUnion Γ_e).card : ℚ)) +
      ((D_set.biUnion Γ_θ).card : ℚ) := by
    have h1 : Γ ⊆ (Γ_s0 ∪ Γ_s1) ∪ Γ_clean := fun γ hγ => by
      by_cases h : γ ∈ Γ_s0 ∪ Γ_s1
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ, h⟩)
    have c1 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have c2 := (Finset.card_le_card hclean_cov).trans (Finset.card_union_le _ _)
    have c3 := Finset.card_union_le (P_zonly.biUnion Γ_θ ∪ P_statLo.biUnion Γ_θ ∪ P_movVal.biUnion Γ_θ ∪ P_st0.biUnion Γ_θ) (P_earlyMov.biUnion Γ_e)
    have c4 := Finset.card_union_le (P_zonly.biUnion Γ_θ ∪ P_statLo.biUnion Γ_θ ∪ P_movVal.biUnion Γ_θ) (P_st0.biUnion Γ_θ)
    have c5 := Finset.card_union_le (P_zonly.biUnion Γ_θ ∪ P_statLo.biUnion Γ_θ) (P_movVal.biUnion Γ_θ)
    have c6 := Finset.card_union_le (P_zonly.biUnion Γ_θ) (P_statLo.biUnion Γ_θ)
    have hnat : Γ.card ≤ (Γ_s0 ∪ Γ_s1).card + (P_zonly.biUnion Γ_θ).card + (P_statLo.biUnion Γ_θ).card +
        (P_movVal.biUnion Γ_θ).card + ((P_st0.biUnion Γ_θ).card + (P_earlyMov.biUnion Γ_e).card) +
        (D_set.biUnion Γ_θ).card := by omega
    exact_mod_cast hnat
  have hfixed_le : ((Γ_s0 ∪ Γ_s1).card : ℚ) + ((P_zonly.biUnion Γ_θ).card : ℚ) +
      ((P_statLo.biUnion Γ_θ).card : ℚ) + ((P_movVal.biUnion Γ_θ).card : ℚ) ≤
      (fixedCostNat kW V.ones S0 S1 : ℚ) := by
    unfold fixedCostNat
    have hJ0 : ((J4 S0).toNat : ℚ) = (J4 S0 : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (J4_nonneg hS0_ch)
    have hJ1 : ((J4 S1).toNat : ℚ) = (J4 S1 : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (J4_nonneg hS1_ch)
    have hu0d : (u0.1.1 : ℚ) = ((V.ones 0).D : ℚ) := rfl
    have hp_eq : (p7000 : ℚ) = 2130706433 := rfl
    dsimp only [cap4OfRow]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hJ0, hJ1]
    simp only [sq, hu0d, hp_eq] at hstat_union hstatLo_cnt hmovVal_cnt
    linarith only [hstat_union, hzonly_cnt, hstatLo_cnt, hmovVal_cnt]
  have hrev_leQ : (Γ.card : ℚ) ≤ (reverseExpr (priceAt W Xstar) Xstar : ℚ) := by
    as_aux_lemma =>
      have hrev_cast : (reverseExpr (priceAt W Xstar) Xstar : ℚ) =
          (fixedCostNat kW V.ones S0 S1 : ℚ) +
          ((∑ i : Fin 5, c1 i * coord5 u0 i : ℕ) : ℚ) +
          ((∑ j : Fin 8, ∑ i : Fin 5,
              (c ⟨j.1 + 2, by omega⟩ i - c ⟨j.1 + 1, by omega⟩ i) * coord5 (cur ⟨j.1 + 1, by omega⟩) i : ℕ) : ℚ) +
          (termExcessNat W Xstar : ℚ) -
          (penCoord W 0 Xstar.1 : ℚ) - (penCoord W 1 Xstar.2.1 : ℚ) -
          (penCoord W 2 Xstar.2.2.1 : ℚ) - (penCoord W 3 Xstar.2.2.2 : ℚ) +
          ((ai 0 : ℚ) - (c1 0 : ℚ)) * ((u0.1.1 - Xstar.1 : ℕ) : ℚ) +
          ((ai 1 : ℚ) - (c1 1 : ℚ)) * ((u0.1.2.1 - Xstar.2.1 : ℕ) : ℚ) +
          ((ai 2 : ℚ) - (c1 2 : ℚ)) * ((u0.1.2.2.1 - Xstar.2.2.1 : ℕ) : ℚ) +
          ((ai 3 : ℚ) - (c1 3 : ℚ)) * ((u0.1.2.2.2 - Xstar.2.2.2 : ℕ) : ℚ) +
          ((max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) : ℤ) : ℚ) * (u0.2 : ℚ) +
          (earlyExtra22 (priceAt W Xstar) yHat : ℚ) := by
        unfold reverseExpr provBaseNat
        simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_add]
        rfl
      have hsum_c1 : ((∑ i : Fin 5, c1 i * coord5 u0 i : ℕ) : ℚ) =
          (c1 0 : ℚ) * (u0.1.1 : ℚ) + (c1 1 : ℚ) * (u0.1.2.1 : ℚ) +
          (c1 2 : ℚ) * (u0.1.2.2.1 : ℚ) + (c1 3 : ℚ) * (u0.1.2.2.2 : ℚ) + (c1 4 : ℚ) * (u0.2 : ℚ) := by
        rw [Fin.sum_univ_five]; push_cast; rfl
      have hsum_j : ((∑ j : Fin 8, ∑ i : Fin 5,
            (c ⟨j.1 + 2, by omega⟩ i - c ⟨j.1 + 1, by omega⟩ i) * coord5 (cur ⟨j.1 + 1, by omega⟩) i : ℕ) : ℚ) =
          (∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 0 - c ⟨j.1 + 1, by omega⟩ 0 : ℕ) : ℚ) * (coord5 (cur ⟨j.1 + 1, by omega⟩) 0 : ℚ)) +
          (∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 1 - c ⟨j.1 + 1, by omega⟩ 1 : ℕ) : ℚ) * (coord5 (cur ⟨j.1 + 1, by omega⟩) 1 : ℚ)) +
          (∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 2 - c ⟨j.1 + 1, by omega⟩ 2 : ℕ) : ℚ) * (coord5 (cur ⟨j.1 + 1, by omega⟩) 2 : ℚ)) +
          (∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 3 - c ⟨j.1 + 1, by omega⟩ 3 : ℕ) : ℚ) * (coord5 (cur ⟨j.1 + 1, by omega⟩) 3 : ℚ)) +
          (∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 4 - c ⟨j.1 + 1, by omega⟩ 4 : ℕ) : ℚ) * (coord5 (cur ⟨j.1 + 1, by omega⟩) 4 : ℚ)) := by
        rw [Finset.sum_comm, Nat.cast_sum, Fin.sum_univ_five]
        simp only [Nat.cast_sum, Nat.cast_mul]
      have ha0 := haxis03 0; have ha1 := haxis03 1; have ha2 := haxis03 2; have ha3 := haxis03 3
      have hc0 : (0 : Fin 4).castSucc = 0 := rfl
      have hc1 : (1 : Fin 4).castSucc = 1 := rfl
      have hc2 : (2 : Fin 4).castSucc = 2 := rfl
      have hc3 : (3 : Fin 4).castSucc = 3 := rfl
      rw [hc0] at ha0; rw [hc1] at ha1; rw [hc2] at ha2; rw [hc3] at ha3
      change (ai 0 : ℚ) * (eCoord 0 : ℚ) + (c1 0 : ℚ) * (sCoord 1 0 : ℚ) +
          ∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 0 - c ⟨j.1 + 1, by omega⟩ 0 : ℕ) : ℚ) * (sCoord (j.1 + 1) 0 : ℚ) ≤
        (c1 0 : ℚ) * (u0.1.1 : ℚ) +
          (∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 0 - c ⟨j.1 + 1, by omega⟩ 0 : ℕ) : ℚ) * (coord5 (cur ⟨j.1 + 1, by omega⟩) 0 : ℚ)) -
          (penCoord W 0 Xstar.1 : ℚ) + ((ai 0 : ℚ) - (c1 0 : ℚ)) * ((u0.1.1 - Xstar.1 : ℕ) : ℚ) at ha0
      change (ai 1 : ℚ) * (eCoord 1 : ℚ) + (c1 1 : ℚ) * (sCoord 1 1 : ℚ) +
          ∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 1 - c ⟨j.1 + 1, by omega⟩ 1 : ℕ) : ℚ) * (sCoord (j.1 + 1) 1 : ℚ) ≤
        (c1 1 : ℚ) * (u0.1.2.1 : ℚ) +
          (∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 1 - c ⟨j.1 + 1, by omega⟩ 1 : ℕ) : ℚ) * (coord5 (cur ⟨j.1 + 1, by omega⟩) 1 : ℚ)) -
          (penCoord W 1 Xstar.2.1 : ℚ) + ((ai 1 : ℚ) - (c1 1 : ℚ)) * ((u0.1.2.1 - Xstar.2.1 : ℕ) : ℚ) at ha1
      change (ai 2 : ℚ) * (eCoord 2 : ℚ) + (c1 2 : ℚ) * (sCoord 1 2 : ℚ) +
          ∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 2 - c ⟨j.1 + 1, by omega⟩ 2 : ℕ) : ℚ) * (sCoord (j.1 + 1) 2 : ℚ) ≤
        (c1 2 : ℚ) * (u0.1.2.2.1 : ℚ) +
          (∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 2 - c ⟨j.1 + 1, by omega⟩ 2 : ℕ) : ℚ) * (coord5 (cur ⟨j.1 + 1, by omega⟩) 2 : ℚ)) -
          (penCoord W 2 Xstar.2.2.1 : ℚ) + ((ai 2 : ℚ) - (c1 2 : ℚ)) * ((u0.1.2.2.1 - Xstar.2.2.1 : ℕ) : ℚ) at ha2
      change (ai 3 : ℚ) * (eCoord 3 : ℚ) + (c1 3 : ℚ) * (sCoord 1 3 : ℚ) +
          ∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 3 - c ⟨j.1 + 1, by omega⟩ 3 : ℕ) : ℚ) * (sCoord (j.1 + 1) 3 : ℚ) ≤
        (c1 3 : ℚ) * (u0.1.2.2.2 : ℚ) +
          (∑ j : Fin 8, ((c ⟨j.1 + 2, by omega⟩ 3 - c ⟨j.1 + 1, by omega⟩ 3 : ℕ) : ℚ) * (coord5 (cur ⟨j.1 + 1, by omega⟩) 3 : ℚ)) -
          (penCoord W 3 Xstar.2.2.2 : ℚ) + ((ai 3 : ℚ) - (c1 3 : ℚ)) * ((u0.1.2.2.2 - Xstar.2.2.2 : ℕ) : ℚ) at ha3
      rw [Fin.sum_univ_five] at hearly_tot hlate_tot
      rw [hrev_cast, hsum_c1, hsum_j]
      linarith only [hΓ_card, hfixed_le, hearly_tot, hlate_tot, ha0, ha1, ha2, ha3, haxis4]
  have hrev_bud : (reverseExpr (priceAt W Xstar) Xstar : ℚ) ≤ (budget : ℚ) := by
    exact_mod_cast hrev hXstar_ch hRx hXstar_le_u1
  exact_mod_cast hrev_leQ.trans hrev_bud


/-- The two primitive donors vanish away from the static content. The first
position may reuse the second donor, because its vanishing is only required
where both static factors are nonzero. Each terminal count selects a checked
price for this choice of donors. -/
theorem cascade_reverse_bound {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1058 ≤ M.overhead) (hhi : M.overhead ≤ 3600)
    (h22J : IsolatedJet22JSpec7014)
    (banks : MiddleBanksData M F) (branch : Branch19)
    (hsrc : AsymSource21 M F (qRow21 (win banks.wIdx).hi))
    (hesrc : AsymSource22 M F (eRow22 (win banks.wIdx).hi) (eOrder22 (win banks.wIdx).hi))
    {S0_stat S1_stat : Poly4} {H0' H1' : Poly5} {budget : ℕ}
    (hS0_ne : S0_stat ≠ 0) (hS0_Z : IsZFree S0_stat)
    (hS0_cap : HasCap4 S0_stat (s0cap (splitW (win banks.wIdx) branch), 0))
    (hS0_wt : TrueWeightLT S0_stat (b7000 + M.overhead.toNat) p7000)
    (hS1_ne : S1_stat ≠ 0) (hS1_Z : IsZFree S1_stat)
    (hS1_cap : HasCap4 S1_stat (s1cap (splitW (win banks.wIdx) branch), 0))
    (hS1_wt : TrueWeightLT S1_stat (b7000 + M.overhead.toNat) p7000)
    (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ (splitW (win banks.wIdx) branch).h0.A)
    (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (cap4OfRow (splitW (win banks.wIdx) branch).h0.D (splitW (win banks.wIdx) branch).h0.w (splitW (win banks.wIdx) branch).h0.t (splitW (win banks.wIdx) branch).h0.u, (splitW (win banks.wIdx) branch).h0.A))
    (hH1'_deg : H1'.natDegree ≤ (splitW (win banks.wIdx) branch).h1.A)
    (hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) (cap4OfRow (splitW (win banks.wIdx) branch).h1.D (splitW (win banks.wIdx) branch).h1.w (splitW (win banks.wIdx) branch).h1.t (splitW (win banks.wIdx) branch).h1.u, (splitW (win banks.wIdx) branch).h1.A))
    (hH0_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S0_stat ≠ 0 →
      MvPolynomial.eval (jetPoint M F γ) S1_stat ≠ 0 →
      ∀ r0 ≤ (splitW (win banks.wIdx) branch).h0.g, ∀ r1 ≤ (splitW (win banks.wIdx) branch).h0.g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hH1_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S1_stat ≠ 0 →
      ∀ r0 ≤ (splitW (win banks.wIdx) branch).h1.g, ∀ r1 ≤ (splitW (win banks.wIdx) branch).h1.g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0)
    (hcheck : AllCharges19 (splitW (win banks.wIdx) branch) budget) :
    Γ.card ≤ budget :=
  cascade_reverse_bound_aux M F hlo hhi h22J (splitW (win banks.wIdx) branch) hsrc hesrc
    banks.hlo banks.hhi banks.Dpole banks.hres banks.P1 banks.P1_ne banks.P1_amb banks.P1_zero
    hS0_ne hS0_Z hS0_cap hS0_wt hS1_ne hS1_Z hS1_cap hS1_wt
    hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap
    hH0_van hH1_van hcheck

end
end Koala7000.Cascade26A
