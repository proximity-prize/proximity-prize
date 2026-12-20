import ProximityPrize.SubmissionLower.Anchor25QHighScope7040
import ProximityPrize.SubmissionLower.FactorBase7024
import ProximityPrize.SubmissionLower.Anchor25Q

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

/-- Common preparation for terminal `Anchor25Q` partner extraction: pulls `θ^(g8+1) ∣ P8` and `θ^(g9+1) ∣ P9`
to a primitive 1-pole `θ0 : Source2` matching `exactClass4 θ` on `(d, w, u, a)`. -/
private lemma prep_anchor25q_source2 {k : ℕ} (hk2 : 2 ≤ k)
    {D8 w8 t8 u8 A8 W8 D9 w9 t9 u9 A9 W9 g8 g9 : ℕ} {P8 P9 : Source2}
    (hP8_ne : P8 ≠ 0) (hP8_amb : P8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 t8 u8 A8 0 k W8)
    (hP9_ne : P9 ≠ 0) (hP9_amb : P9 ∈ Koala7000.Plucker.TriWeightedAmbient D9 w9 t9 u9 A9 0 k W9)
    {θ : Poly4} (hθne : θ ≠ 0) (hcan : CancelZ θ)
    (hdvd8 : θ ^ (g8+1) ∣ sourceToPoly4 P8) (hdvd9 : θ ^ (g9+1) ∣ sourceToPoly4 P9) :
    ∃ (θ0 : Source2) (c : BaseField),
      c ≠ 0 ∧ Koala7000.Anchor25Q.IsOnePole θ0 ∧ Koala7000.Anchor25Q.IsPrimitiveX θ0 ∧
      Koala7000.Anchor25Q.CancelSource θ0 ∧ sourceToPoly4 θ0 = MvPolynomial.C c * θ ∧
      (Koala7000.Anchor25Q.exactCaps k θ0).1 = (exactClass4 θ).1.1 ∧
      (Koala7000.Anchor25Q.exactCaps k θ0).2.1 = (exactClass4 θ).1.2.2.2 ∧
      (Koala7000.Anchor25Q.exactCaps k θ0).2.2.1 = (exactClass4 θ).1.2.2.1 ∧
      (Koala7000.Anchor25Q.exactCaps k θ0).2.2.2.1 = (exactClass4 θ).2 ∧
      (g8+1) * (Koala7000.Anchor25Q.exactCaps k θ0).1 ≤ D8 ∧
      (g8+1) * (Koala7000.Anchor25Q.exactCaps k θ0).2.1 ≤ w8 ∧
      (g8+1) * (Koala7000.Anchor25Q.exactCaps k θ0).2.2.1 ≤ u8 ∧
      (g9+1) * (Koala7000.Anchor25Q.exactCaps k θ0).2.2.2.1 ≤ A9 ∧
      (g8+1) * (Koala7000.Anchor25Q.exactCaps k θ0).2.2.2.2 < W8 := by
  obtain ⟨θ0, c, hc_ne, hθ0_1p, hθ0_prim, hθ0_eq⟩ := exists_primitive_source2_of_poly4 hθne
  have hP8_1p : Koala7000.Anchor25Q.IsOnePole P8 :=
    Koala7000.Anchor25Q.isOnePole_of_rect (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hP8_amb)
  have hP9_1p : Koala7000.Anchor25Q.IsOnePole P9 :=
    Koala7000.Anchor25Q.isOnePole_of_rect (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hP9_amb)
  have hθ0_map_ne : sourceToPoly4 θ0 ≠ 0 := by
    rw [hθ0_eq]
    exact mul_ne_zero ((map_ne_zero_iff MvPolynomial.C
      (MvPolynomial.C_injective (Fin 4) BaseField)).mpr hc_ne) hθne
  have hθ0_can : Koala7000.Anchor25Q.CancelSource θ0 := by
    intro lhs0 hd
    change sourceToPoly4 θ0 ∣ lhs0 * sourceToPoly4 (sourceHasse2 0 1 θ0) at hd
    change sourceToPoly4 θ0 ∣ lhs0
    rw [sourceToPoly4_sourceHasse2_zero hθ0_1p, hθ0_eq] at hd
    rw [hθ0_eq]
    exact cancelZ_scale hcan hc_ne lhs0 hd
  have hθ0_ne : θ0 ≠ 0 := fun h0 => hθ0_map_ne (by rw [h0]; simp [sourceToPoly4])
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
        exact ⟨q, mul_left_cancel₀ hθ0_map_ne hq⟩
      obtain ⟨Q2, hQ2_1p, hQ1_eq⟩ := ih Q1 hQ1_1p hdn
      exact ⟨Q2, hQ2_1p, by rw [hM0_eq, hQ1_eq, pow_succ', mul_assoc]⟩
  obtain ⟨Q8, hQ8_1p, hP8_fac⟩ := hpull (g8+1) P8 hP8_1p hdvd8
  obtain ⟨Q9, hQ9_1p, hP9_fac⟩ := hpull (g9+1) P9 hP9_1p hdvd9
  have hQ8_ne : Q8 ≠ 0 := fun h0 => hP8_ne (by rw [hP8_fac, h0, mul_zero])
  have hQ9_ne : Q9 ≠ 0 := fun h0 => hP9_ne (by rw [hP9_fac, h0, mul_zero])
  have hP8_amb' : θ0 ^ (g8+1) * Q8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 w8 u8 A8 0 k W8 := by
    intro e a s hcond; rw [← hP8_fac]
    exact hP8_amb e a s fun hc => hcond ⟨⟨hc.1.1, by have := hc.1.2.2.2; omega, hc.1.2.2.1, hc.1.2.2.2⟩, hc.2.1, hc.2.2⟩
  have hP9_amb' : θ0 ^ (g9+1) * Q9 ∈ Koala7000.Plucker.TriWeightedAmbient D9 w9 w9 u9 A9 0 k W9 := by
    intro e a s hcond; rw [← hP9_fac]
    exact hP9_amb e a s fun hc => hcond ⟨⟨hc.1.1, by have := hc.1.2.2.2; omega, hc.1.2.2.1, hc.1.2.2.2⟩, hc.2.1, hc.2.2⟩
  obtain ⟨h9d, h9r, h9h, _, h9H⟩ := cofactor_pow_bounds hk2 hθ0_1p hθ0_ne (g8+1) D8 w8 u8 A8 W8 Q8 hQ8_1p hQ8_ne hP8_amb'
  obtain ⟨_, _, _, h2a, _⟩ := cofactor_pow_bounds hk2 hθ0_1p hθ0_ne (g9+1) D9 w9 u9 A9 W9 Q9 hQ9_1p hQ9_ne hP9_amb'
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
  refine ⟨θ0, c, hc_ne, hθ0_1p, hθ0_prim, hθ0_can, hθ0_eq, ?_, ?_, ?_, ?_, h9d, h9r, h9h, h2a, h9H⟩
  · exact hsup_match (fun s => s 0 + s 1 + s 2) (fun s => s 0 + s 1 + s 2) (fun _ => rfl) (fun _ _ => rfl)
  · exact hsup_match (fun s => s 1 + 2 * s 2) (fun s => s 1 + 2 * s 2) (fun _ => rfl) (fun _ _ => rfl)
  · exact hsup_match (fun s => s 2) (fun s => s 2) (fun _ => rfl) (fun _ _ => rfl)
  · rw [exactClass4, MvPolynomial.degreeOf_eq_sup]
    exact hsup_match (fun s => s 3) (fun s => s 3) (fun _ => rfl) (fun _ _ => rfl)

/-- Transport the quotient factorization across the primitive representative.
The case with only the derivative uses 1 as the first factor. -/
def SplitPartner (θ G : Poly4) (bk : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ U V : Poly4, G = U * V ∧ HasCap4 U (bankCap bk) ∧ HasCap4 V (exactClass4 θ)

private lemma splitPartner_of_source {θ : Poly4} {θ0 G : Source2} {c : BaseField}
    {bk : ℕ × ℕ × ℕ × ℕ} (hne : θ ≠ 0) (hc : c ≠ 0)
    (h1p : Koala7000.Anchor25Q.IsOnePole θ0) (he : sourceToPoly4 θ0 = MvPolynomial.C c * θ)
    (hf : Koala7000.Anchor25Q.PartnerFactors θ0 G bk.1 bk.2.1 bk.2.2.1 bk.2.2.2) :
    SplitPartner θ (sourceToPoly4 G) bk := by
  have hdvd : sourceToPoly4 θ0 ∣ θ := by
    refine ⟨MvPolynomial.C c⁻¹, ?_⟩
    rw [he, mul_comm (MvPolynomial.C c) θ, mul_assoc, ← map_mul,
      mul_inv_cancel₀ hc, map_one, mul_one]
  have hθcap : HasCap4 (sourceToPoly4 θ0) (exactClass4 θ) :=
    hasCap4_mono (exactClass4_le_of_dvd hne hdvd) (hasCap4_exactClass4 _)
  have hder : HasCap4 (sourceToPoly4 (sourceHasse2 0 1 θ0)) (exactClass4 θ) := by
    rw [sourceToPoly4_sourceHasse2_zero h1p]
    exact hasCap4_mono (c1 := ((exactClass4 θ).1,(exactClass4 θ).2 - 1)) ⟨leCap4_refl _, Nat.sub_le _ _⟩ (hasCap4_hasseZ4 1 hθcap)
  rcases hf with rfl | ⟨B, hB, rfl⟩
  · refine ⟨1, _, (one_mul _).symm, ?_, hder⟩
    refine hasCap4_mono ?_ (hasCap4_exactClass4 (1 : Poly4))
    rw [exactClass4_one]
    exact ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩
  · refine ⟨sourceToPoly4 B, _, ?_, ?_, hder⟩
    · unfold sourceToPoly4
      rw [map_mul, map_mul]
    · refine hasCap4_mono ?_ (hasCap4_of_sourceToPoly4_tight hB)
      exact ⟨⟨le_rfl, min_le_left _ _, le_rfl, min_le_left _ _⟩, le_rfl⟩

/-- **Terminal Moving Positive-`E` Partner (LO Band `391 ≤ m ≤ 2600`):**
Wraps `Anchor25Q.anchor_25q_lo_7014`, returning `Vs` (at most `2` nonzero moving-value exception
polynomials of cap `((d, 0, 0, 0), a)` when `w = 2 ∧ u = 1 ∧ d ≤ 5`, else empty) and a coprime
4-cap partner `G4` with separate factor bounds. -/
theorem terminal_partner_lo {cap : Koala7000.Anchor25QCert.Ceiling} {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 349 ≤ M.overhead) (hhi : M.overhead ≤ 2600)
    {limit D8 w8 t8 u8 A8 W8 D9 w9 t9 u9 A9 W9 g8 g9 : ℕ} {P8 P9 : Source2}
    (hP8_ne : P8 ≠ 0) (hP8_amb : P8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 t8 u8 A8 0 (b7000 + M.overhead.toNat) W8)
    (hP9_ne : P9 ≠ 0) (hP9_amb : P9 ∈ Koala7000.Plucker.TriWeightedAmbient D9 w9 t9 u9 A9 0 (b7000 + M.overhead.toNat) W9)
    (hD8 : D8 / (g8+1) ≤ 41) (hw8 : w8 / (g8+1) ≤ 13) (hu8 : u8 / (g8+1) ≤ 6) (hA9 : A9 / (g9+1) ≤ 398) (hW8 : (W8 - 1) / (g8+1) ≤ limit)
    {θ : Poly4} (hθne : θ ≠ 0) (hcan : CancelZ θ)
    (hu_pos : 1 ≤ (exactClass4 θ).1.2.2.1) (ha_pos : 1 ≤ (exactClass4 θ).2)
    (hdvd8 : θ ^ (g8+1) ∣ sourceToPoly4 P8) (hdvd9 : θ ^ (g9+1) ∣ sourceToPoly4 P9)
    (qc : ∀ H ≤ limit, (exactClass4 θ).1.2.2.2 ≤ w8 / (g8+1) →
      (exactClass4 θ).1.2.2.1 ≤ u8 / (g8+1) →
      Koala7000.Anchor25QCert.QuoteWithin false M.overhead.toNat
      (exactClass4 θ).1.1 (exactClass4 θ).1.2.2.2 (exactClass4 θ).1.2.2.1 H cap) :
    let d := (exactClass4 θ).1.1
    let r := (exactClass4 θ).1.2.2.2
    let h := (exactClass4 θ).1.2.2.1
    let a := (exactClass4 θ).2
    let bk := cap
    ∃ (Vs : Finset Poly4) (G4 : Poly4),
      Vs.card ≤ (if r = 2 ∧ h = 1 ∧ d ≤ 5 then 2 else 0) ∧
      (∀ V ∈ Vs, V ≠ 0 ∧ HasCap4 V ((d, 0, 0, 0), a)) ∧
      ¬ (θ ∣ G4) ∧
      SplitPartner θ G4 bk ∧
      ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) θ = 0 →
        (∃ V ∈ Vs, MvPolynomial.eval (jetPoint M F γ) V = 0) ∨
        MvPolynomial.eval (jetPoint M F γ) G4 = 0 := by
  classical
  have hk2 : 2 ≤ b7000 + M.overhead.toNat := by unfold b7000; omega
  obtain ⟨θ0, c, hc_ne, hθ0_1p, hθ0_prim, hθ0_can, hθ0_eq, hsd, hsw, hsu, hsa, h9d, h9r, h9h, h2a, h9H⟩ :=
    prep_anchor25q_source2 hk2 hP8_ne hP8_amb hP9_ne hP9_amb hθne hcan hdvd8 hdvd9
  have hb_eq : Koala7000.Anchor25QCert.b7000 = b7000 := rfl
  have divBound {x a g : ℕ} (h : (g+1) * x ≤ a) : x ≤ a / (g+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos g)).mpr (by rwa [mul_comm])
  have hu8' := (divBound h9h).trans hu8
  have hw8' := (divBound h9r).trans hw8
  have hd8' := (divBound h9d).trans hD8
  have ha9' := (divBound h2a).trans hA9
  have hh8' := (divBound (a := W8 - 1) (g := g8) (Nat.le_sub_one_of_lt h9H)).trans hW8
  obtain ⟨Vs0, G, hVs_card, hVs_spec, _, hG_1p, hG_ndvd, hG_amb, hG_van⟩ :=
    Koala7000.Anchor25Q.anchor_25q_lo_scoped_7040 M F hlo hhi hθ0_1p hθ0_prim hθ0_can
      (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
      (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
      (by rw [hb_eq,hsd,hsw,hsu]; exact qc _ hh8' (hsw ▸ divBound h9r) (hsu ▸ divBound h9h))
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
  · have hs := splitPartner_of_source (bk := cap)
        hθne hc_ne hθ0_1p hθ0_eq hG_amb
    exact hs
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


/-- **Terminal Moving Positive-`E` Partner (HI Band `2601 ≤ m ≤ 3349`):**
Wraps `Anchor25Q.anchor_25q_hi_7014`, returning `Vs` (at most `2` nonzero moving-value exception
polynomials of cap `((d, 0, 0, 0), a)` when `w = 2 ∧ u = 1 ∧ d ≤ 5`, else empty) and a coprime
4-cap partner `G4` with separate factor bounds. -/
theorem terminal_partner_hi {cap : Koala7000.Anchor25QCert.Ceiling} {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 2601 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    {D8 w8 t8 u8 A8 W8 D9 w9 t9 u9 A9 W9 g8 g9 : ℕ} {P8 P9 : Source2}
    (hP8_ne : P8 ≠ 0) (hP8_amb : P8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 t8 u8 A8 0 (b7000 + M.overhead.toNat) W8)
    (hP9_ne : P9 ≠ 0) (hP9_amb : P9 ∈ Koala7000.Plucker.TriWeightedAmbient D9 w9 t9 u9 A9 0 (b7000 + M.overhead.toNat) W9)
    (hD8 : D8 / (g8+1) ≤ 46) (hw8 : w8 / (g8+1) ≤ 14) (hu8 : u8 / (g8+1) ≤ 7) (hA9 : A9 / (g9+1) ≤ 398) (hW8 : (W8 - 1) / (g8+1) ≤ 6560000)
    {θ : Poly4} (hθne : θ ≠ 0) (hcan : CancelZ θ)
    (hu_pos : 1 ≤ (exactClass4 θ).1.2.2.1) (ha_pos : 1 ≤ (exactClass4 θ).2)
    (hdvd8 : θ ^ (g8+1) ∣ sourceToPoly4 P8) (hdvd9 : θ ^ (g9+1) ∣ sourceToPoly4 P9)
    (qc : Koala7000.Anchor25QCert.Quote true M.overhead.toNat
      (exactClass4 θ).1.1 (exactClass4 θ).1.2.2.2 (exactClass4 θ).1.2.2.1 cap) :
    let d := (exactClass4 θ).1.1
    let r := (exactClass4 θ).1.2.2.2
    let h := (exactClass4 θ).1.2.2.1
    let a := (exactClass4 θ).2
    let bk := cap
    ∃ (Vs : Finset Poly4) (G4 : Poly4),
      Vs.card ≤ (if r = 2 ∧ h = 1 ∧ d ≤ 5 then 2 else 0) ∧
      (∀ V ∈ Vs, V ≠ 0 ∧ HasCap4 V ((d, 0, 0, 0), a)) ∧
      ¬ (θ ∣ G4) ∧
      SplitPartner θ G4 bk ∧
      ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) θ = 0 →
        (∃ V ∈ Vs, MvPolynomial.eval (jetPoint M F γ) V = 0) ∨
        MvPolynomial.eval (jetPoint M F γ) G4 = 0 := by
  classical
  have hk2 : 2 ≤ b7000 + M.overhead.toNat := by unfold b7000; omega
  obtain ⟨θ0, c, hc_ne, hθ0_1p, hθ0_prim, hθ0_can, hθ0_eq, hsd, hsw, hsu, hsa, h9d, h9r, h9h, h2a, h9H⟩ :=
    prep_anchor25q_source2 hk2 hP8_ne hP8_amb hP9_ne hP9_amb hθne hcan hdvd8 hdvd9
  have hb_eq : Koala7000.Anchor25QCert.b7000 = b7000 := rfl
  have divBound {x a g : ℕ} (h : (g+1) * x ≤ a) : x ≤ a / (g+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos g)).mpr (by rwa [mul_comm])
  have hu8' := (divBound h9h).trans hu8
  have hw8' := (divBound h9r).trans hw8
  have hd8' := (divBound h9d).trans hD8
  have ha9' := (divBound h2a).trans hA9
  have hh8' := (divBound (a := W8 - 1) (g := g8) (Nat.le_sub_one_of_lt h9H)).trans hW8
  obtain ⟨Vs0, G, hVs_card, hVs_spec, _, hG_1p, hG_ndvd, hG_amb, hG_van⟩ :=
    Koala7000.Anchor25Q.anchor_25q_hi_7014 M F hlo hhi hθ0_1p hθ0_prim hθ0_can
      (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
      (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
      (by rw [hb_eq,hsd,hsw,hsu]; exact qc)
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
  · have hs := splitPartner_of_source (bk := cap)
        hθne hc_ne hθ0_1p hθ0_eq hG_amb
    exact hs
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

theorem terminal_partner_lo_scoped {cap : Koala7000.Anchor25QCert.Ceiling} {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 349 ≤ M.overhead) (hhi : M.overhead ≤ 2600)
    {limit D8 w8 t8 u8 A8 W8 D9 w9 t9 u9 A9 W9 g8 g9 : ℕ} {P8 P9 : Source2}
    (hP8_ne : P8 ≠ 0) (hP8_amb : P8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 t8 u8 A8 0 (b7000 + M.overhead.toNat) W8)
    (hP9_ne : P9 ≠ 0) (hP9_amb : P9 ∈ Koala7000.Plucker.TriWeightedAmbient D9 w9 t9 u9 A9 0 (b7000 + M.overhead.toNat) W9)
    (hD8 : D8 / (g8+1) ≤ 41) (hw8 : w8 / (g8+1) ≤ 13) (hu8 : u8 / (g8+1) ≤ 6) (hA9 : A9 / (g9+1) ≤ 398) (hW8 : (W8 - 1) / (g8+1) ≤ limit)
    {θ : Poly4} (hθne : θ ≠ 0) (hcan : CancelZ θ)
    (hu_pos : 1 ≤ (exactClass4 θ).1.2.2.1) (ha_pos : 1 ≤ (exactClass4 θ).2)
    (hdvd8 : θ ^ (g8+1) ∣ sourceToPoly4 P8) (hdvd9 : θ ^ (g9+1) ∣ sourceToPoly4 P9)
    (qc : ∀ H ≤ limit, (exactClass4 θ).1.1 ≤ D8 / (g8+1) →
      (exactClass4 θ).1.2.2.2 ≤ w8 / (g8+1) →
      (exactClass4 θ).1.2.2.1 ≤ u8 / (g8+1) →
      Koala7000.Anchor25QCert.QuoteWithin false M.overhead.toNat
      (exactClass4 θ).1.1 (exactClass4 θ).1.2.2.2 (exactClass4 θ).1.2.2.1 H cap) :
    let d := (exactClass4 θ).1.1
    let r := (exactClass4 θ).1.2.2.2
    let h := (exactClass4 θ).1.2.2.1
    let a := (exactClass4 θ).2
    let bk := cap
    ∃ (Vs : Finset Poly4) (G4 : Poly4),
      Vs.card ≤ (if r = 2 ∧ h = 1 ∧ d ≤ 5 then 2 else 0) ∧
      (∀ V ∈ Vs, V ≠ 0 ∧ HasCap4 V ((d, 0, 0, 0), a)) ∧
      ¬ (θ ∣ G4) ∧
      SplitPartner θ G4 bk ∧
      ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) θ = 0 →
        (∃ V ∈ Vs, MvPolynomial.eval (jetPoint M F γ) V = 0) ∨
        MvPolynomial.eval (jetPoint M F γ) G4 = 0 := by
  classical
  have hk2 : 2 ≤ b7000 + M.overhead.toNat := by unfold b7000; omega
  obtain ⟨θ0, c, hc_ne, hθ0_1p, hθ0_prim, hθ0_can, hθ0_eq, hsd, hsw, hsu, hsa, h9d, h9r, h9h, h2a, h9H⟩ :=
    prep_anchor25q_source2 hk2 hP8_ne hP8_amb hP9_ne hP9_amb hθne hcan hdvd8 hdvd9
  have hb_eq : Koala7000.Anchor25QCert.b7000 = b7000 := rfl
  have divBound {x a g : ℕ} (h : (g+1) * x ≤ a) : x ≤ a / (g+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos g)).mpr (by rwa [mul_comm])
  have hu8' := (divBound h9h).trans hu8
  have hw8' := (divBound h9r).trans hw8
  have hd8' := (divBound h9d).trans hD8
  have ha9' := (divBound h2a).trans hA9
  have hh8' := (divBound (a := W8 - 1) (g := g8) (Nat.le_sub_one_of_lt h9H)).trans hW8
  obtain ⟨Vs0, G, hVs_card, hVs_spec, _, hG_1p, hG_ndvd, hG_amb, hG_van⟩ :=
    Koala7000.Anchor25Q.anchor_25q_lo_scoped_7040 M F hlo hhi hθ0_1p hθ0_prim hθ0_can
      (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
      (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
      (by rw [hb_eq,hsd,hsw,hsu]; exact qc _ hh8' (hsd ▸ divBound h9d) (hsw ▸ divBound h9r) (hsu ▸ divBound h9h))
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
  · have hs := splitPartner_of_source (bk := cap)
        hθne hc_ne hθ0_1p hθ0_eq hG_amb
    exact hs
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

theorem terminal_partner_hi_scoped {cap : Koala7000.Anchor25QCert.Ceiling} {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 2601 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    {limit D8 w8 t8 u8 A8 W8 D9 w9 t9 u9 A9 W9 g8 g9 : ℕ} {P8 P9 : Source2}
    (hP8_ne : P8 ≠ 0) (hP8_amb : P8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 t8 u8 A8 0 (b7000 + M.overhead.toNat) W8)
    (hP9_ne : P9 ≠ 0) (hP9_amb : P9 ∈ Koala7000.Plucker.TriWeightedAmbient D9 w9 t9 u9 A9 0 (b7000 + M.overhead.toNat) W9)
    (hD8 : D8 / (g8+1) ≤ 46) (hw8 : w8 / (g8+1) ≤ 14) (hu8 : u8 / (g8+1) ≤ 7) (hA9 : A9 / (g9+1) ≤ 398) (hW8 : (W8 - 1) / (g8+1) ≤ limit)
    {θ : Poly4} (hθne : θ ≠ 0) (hcan : CancelZ θ)
    (hu_pos : 1 ≤ (exactClass4 θ).1.2.2.1) (ha_pos : 1 ≤ (exactClass4 θ).2)
    (hdvd8 : θ ^ (g8+1) ∣ sourceToPoly4 P8) (hdvd9 : θ ^ (g9+1) ∣ sourceToPoly4 P9)
    (qc : ∀ H ≤ limit, (exactClass4 θ).1.1 ≤ D8 / (g8+1) →
      (exactClass4 θ).1.2.2.2 ≤ w8 / (g8+1) →
      (exactClass4 θ).1.2.2.1 ≤ u8 / (g8+1) →
      Koala7000.Anchor25QCert.QuoteWithin true M.overhead.toNat
      (exactClass4 θ).1.1 (exactClass4 θ).1.2.2.2 (exactClass4 θ).1.2.2.1 H cap) :
    let d := (exactClass4 θ).1.1
    let r := (exactClass4 θ).1.2.2.2
    let h := (exactClass4 θ).1.2.2.1
    let a := (exactClass4 θ).2
    let bk := cap
    ∃ (Vs : Finset Poly4) (G4 : Poly4),
      Vs.card ≤ (if r = 2 ∧ h = 1 ∧ d ≤ 5 then 2 else 0) ∧
      (∀ V ∈ Vs, V ≠ 0 ∧ HasCap4 V ((d, 0, 0, 0), a)) ∧
      ¬ (θ ∣ G4) ∧
      SplitPartner θ G4 bk ∧
      ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) θ = 0 →
        (∃ V ∈ Vs, MvPolynomial.eval (jetPoint M F γ) V = 0) ∨
        MvPolynomial.eval (jetPoint M F γ) G4 = 0 := by
  classical
  have hk2 : 2 ≤ b7000 + M.overhead.toNat := by unfold b7000; omega
  obtain ⟨θ0, c, hc_ne, hθ0_1p, hθ0_prim, hθ0_can, hθ0_eq, hsd, hsw, hsu, hsa, h9d, h9r, h9h, h2a, h9H⟩ :=
    prep_anchor25q_source2 hk2 hP8_ne hP8_amb hP9_ne hP9_amb hθne hcan hdvd8 hdvd9
  have hb_eq : Koala7000.Anchor25QCert.b7000 = b7000 := rfl
  have divBound {x a g : ℕ} (h : (g+1) * x ≤ a) : x ≤ a / (g+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos g)).mpr (by rwa [mul_comm])
  have hu8' := (divBound h9h).trans hu8
  have hw8' := (divBound h9r).trans hw8
  have hd8' := (divBound h9d).trans hD8
  have ha9' := (divBound h2a).trans hA9
  have hh8' := (divBound (a := W8 - 1) (g := g8) (Nat.le_sub_one_of_lt h9H)).trans hW8
  obtain ⟨Vs0, G, hVs_card, hVs_spec, _, hG_1p, hG_ndvd, hG_amb, hG_van⟩ :=
    Koala7000.Anchor25Q.anchor_25q_hi_scoped_7040 M F hlo hhi hθ0_1p hθ0_prim hθ0_can
      (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
      (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
      (by
        rw [hb_eq,hsd,hsw,hsu]
        exact qc _ hh8' (hsd ▸ divBound h9d) (hsw ▸ divBound h9r) (hsu ▸ divBound h9h))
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
  · have hs := splitPartner_of_source (bk := cap)
        hθne hc_ne hθ0_1p hθ0_eq hG_amb
    exact hs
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

#print axioms terminal_partner_lo_scoped
#print axioms terminal_partner_hi_scoped

end
end Koala7000.Cascade26A
