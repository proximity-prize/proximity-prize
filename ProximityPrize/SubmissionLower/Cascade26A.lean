import ProximityPrize.SubmissionLower.QuotientOracle7024
import ProximityPrize.SubmissionLower.SourcePrices7024

/-! Middle-range bound using a fourth-order first row. Each positive
multiplicity is charged once in the degree budget. The two static
factors are stripped before applying the per-prime estimates. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6500000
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
open Koala7000.MiddleBanks (BankRow WindowCert)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7014.CascadePair (eAxis coord5 Cstat_mono_mid cpConst_mono_mid)
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Polynomial BigOperators Pointwise

noncomputable section

theorem cascade_reverse_bound (cov : Koala7000.Anchor25QCert.Coverage) {u del} (M : P1.ModelAt 34805 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 976 ≤ M.overhead) (hhi : M.overhead ≤ 3623)
    (h22J : IsolatedJet22JSpec7014)
    (W : WindowCert)
    (hW_lo : W.lo ≤ M.overhead.toNat) (hW_hi : M.overhead.toNat ≤ W.hi)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (P1 : Fin 10 → Source2) (hP1_ne : ∀ idx, P1 idx ≠ 0)
    (hP1_amb : ∀ idx, let r := W.ones idx;
      P1 idx ∈ Koala7000.Plucker.TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
        (r.S * T7000 + M.overhead.toNat * (r.D + r.w)))
    (hP1_zero : ∀ idx (γ : K), γ ∈ Γ → ∀ s ≤ (W.ones idx).g,
      evalAt2 (sourceHasse2 0 s (P1 idx)) (M.label γ) (F.scalar γ) = 0)
    {S0_stat S1_stat : Poly4} {H0' H1' : Poly5} {budget limit : ℕ}
    {F0 F1 : Cap4} (hF0_ch : Chamber4 F0) (hF1_ch : Chamber4 F1)
    (hF0_lt : F0.1 < p7000) (hF1_lt : F1.1 < p7000)
    (hprice : staticFee (b7000 + W.hi) F0 F1 + limit ≤ budget)
    (hS0_ne : S0_stat ≠ 0) (hS0_Z : IsZFree S0_stat)
    (hS0_cap : HasCap4 S0_stat (F0, 0))
    (hS0_wt : TrueWeightLT S0_stat (b7000 + M.overhead.toNat) p7000)
    (hS1_ne : S1_stat ≠ 0) (hS1_Z : IsZFree S1_stat)
    (hS1_cap : HasCap4 S1_stat (F1, 0))
    (hS1_wt : TrueWeightLT S1_stat (b7000 + M.overhead.toNat) p7000)
    (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ W.h0.A)
    (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u, W.h0.A))
    (hH1'_deg : H1'.natDegree ≤ W.h1.A)
    (hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) (cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u, W.h1.A))
    (hH0_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S0_stat ≠ 0 →
      MvPolynomial.eval (jetPoint M F γ) S1_stat ≠ 0 →
      ∀ r0 ≤ W.h0.g, ∀ r1 ≤ W.h0.g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hH1_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S1_stat ≠ 0 →
      ∀ r0 ≤ W.h1.g, ∀ r1 ≤ W.h1.g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0)
    (hguards : common W) (hrev : allChecks W limit) :
    Γ.card ≤ budget := by
  classical
  set kM := b7000 + M.overhead.toNat
  set kW := b7000 + W.hi
  set C0 := cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u
  set C1 := cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u
  set B0 := W.h0.A
  set g0 := W.h0.g
  set B1 := W.h1.A
  set g1 := W.h1.g
  have hk_le : kM ≤ kW := Nat.add_le_add_left hW_hi b7000
  have hkM_lo : 131071 ≤ kM := by dsimp only [kM, b7000]; omega
  have hkM_hi : kM ≤ 134694 := by dsimp only [kM, b7000]; omega
  have hcs_mono : csConst kM ≤ csConst kW := by
    unfold csConst
    exact Nat.mul_le_mul (Nat.add_le_add_right hk_le 1) (Cstat_mono_mid hkM_lo hkM_hi hk_le)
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
  have hstat_s0 : (Γ_s0.card : ℚ) ≤ (cpConst kW : ℚ) * (F0.1 : ℚ) ^ 2 + (csConst kW : ℚ) * (J4 F0 : ℚ) := by
    have h1 := static_surface_product_count M F hlo hhi hF0_ch hF0_lt hS0_ne hS0_cap hS0_wt
      (Finset.filter_subset _ _) (fun γ hγ => by rw [eval_staticJetPoint_eq_jetPoint M F γ hS0_Z]; exact (Finset.mem_filter.mp hγ).2)
    have hJnn : (0 : ℚ) ≤ (J4 F0 : ℚ) := by exact_mod_cast J4_nonneg hF0_ch
    have hcsQ : (csConst kM : ℚ) ≤ (csConst kW : ℚ) := by exact_mod_cast hcs_mono
    have hcpQ : (cpConst kM : ℚ) ≤ (cpConst kW : ℚ) := by exact_mod_cast hcp_mono
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right hcpQ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hcsQ hJnn))
  have hstat_s1 : (Γ_s1.card : ℚ) ≤ (cpConst kW : ℚ) * (F1.1 : ℚ) ^ 2 + (csConst kW : ℚ) * (J4 F1 : ℚ) := by
    have h1 := static_surface_product_count M F hlo hhi hF1_ch hF1_lt hS1_ne hS1_cap hS1_wt
      (Finset.filter_subset _ _) (fun γ hγ => by rw [eval_staticJetPoint_eq_jetPoint M F γ hS1_Z]; exact (Finset.mem_filter.mp hγ).2)
    have hJnn : (0 : ℚ) ≤ (J4 F1 : ℚ) := by exact_mod_cast J4_nonneg hF1_ch
    have hcsQ : (csConst kM : ℚ) ≤ (csConst kW : ℚ) := by exact_mod_cast hcs_mono
    have hcpQ : (cpConst kM : ℚ) ≤ (cpConst kW : ℚ) := by exact_mod_cast hcp_mono
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right hcpQ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hcsQ hJnn))
  have hstat_union : ((Γ_s0 ∪ Γ_s1).card : ℚ) ≤
      (cpConst kW : ℚ) * ((F0.1 : ℚ) ^ 2 + (F1.1 : ℚ) ^ 2) +
      (csConst kW : ℚ) * ((J4 F0 : ℚ) + (J4 F1 : ℚ)) := by
    have hu : ((Γ_s0 ∪ Γ_s1).card : ℚ) ≤ (Γ_s0.card : ℚ) + (Γ_s1.card : ℚ) := by exact_mod_cast Finset.card_union_le _ _
    linarith only [hu, hstat_s0, hstat_s1]
  -- Step 3: Lift all 10 one-pole donors `P1 0..9` to `Poly4` and factor `F_one 4`.
  let F_one (j : Fin 10) : Poly4 := sourceToPoly4 (P1 j)
  have h1p_one : ∀ j : Fin 10, Koala7000.Anchor25Q.IsOnePole (P1 j) := fun j =>
    Koala7000.Anchor25Q.isOnePole_of_rect (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (hP1_amb j))
  have hcap_one : ∀ j : Fin 10, HasCap4 (F_one j) (rowClass4 (W.ones j)) := fun j => by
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
  have hvan_one : ∀ (j : Fin 10) (r : ℕ), r ≤ (W.ones j).g → ∀ γ ∈ Γ,
      MvPolynomial.eval (jetPoint M F γ) (hasseZ4 r (F_one j)) = 0 := fun j r hr γ hγ => by
    rw [← sourceToPoly4_sourceHasse2_zero (h1p_one j) r]
    change MvPolynomial.aeval (jetPoint M F γ) _ = 0
    rw [aeval_jetPoint_sourceToPoly4 M F γ (Koala7000.Anchor25Q.isOnePole_sourceHasse2_zero r (h1p_one j))]
    rw [hP1_zero j γ hγ r hr, map_zero]
  have hclean : Γ_clean ⊆ Γ := Finset.sdiff_subset
  let J : Marks := fun γ => pointKer4 (jetPoint M F γ)
  have hest : Estimates (pricing W) Γ_clean J :=
    estimates M F hlo hhi Dpole hres h22J (R := pricing W) hk_le
      (ch_row hguards.1) (ch_row hguards.2.1) hH0'_ne hH1'_ne hH0'_prim hH1'_prim
      hH0'_deg hH0'_cap hH1'_deg hH1'_cap hclean hclean_H0 hclean_H1
  let D : Donors W Γ_clean J := {
    G := F_one
    ne := hne_one
    cap := hcap_one
    van := fun j r hr γ hγ => RingHom.mem_ker.mpr (hvan_one j r hr γ (hclean hγ))
    slope := by
      intro p hi ht hlt hu
      obtain ⟨hc,hn,hv⟩ := D2_partner_of_slope_prime M F hi ht hlt hu
      exact ⟨D2 p,hn,hc,fun γ hγ hp => RingHom.mem_ker.mpr
        (hv γ (hclean hγ) (RingHom.mem_ker.mp hp))⟩
    good := hguards }
  obtain ⟨f⟩ := factors_exist (D.ne 4)
  have ho := quotient_oracle cov M F hlo hhi W hW_lo hW_hi Dpole hres P1 hP1_ne hP1_amb
    hclean D (fun _ => rfl)
  obtain ⟨hb,hf⟩ := source_prices M F hlo hhi W hW_lo hW_hi Dpole hres P1 hP1_ne hP1_amb
    hclean D rfl f
  have hresidual := clean_count D f hest ho hb hf hrev
  have hstatic : (Γ_s0 ∪ Γ_s1).card ≤ staticFee kW F0 F1 := by
    have hj0 : ((J4 F0).toNat : ℚ) = (J4 F0 : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (J4_nonneg hF0_ch)
    have hj1 : ((J4 F1).toNat : ℚ) = (J4 F1 : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (J4_nonneg hF1_ch)
    rw [← Nat.cast_le (α := ℚ)]
    unfold staticFee
    push_cast
    rw [hj0,hj1,add_comm]
    simpa only [sq] using hstat_union
  have hu : Γ ⊆ (Γ_s0 ∪ Γ_s1) ∪ Γ_clean := by
    intro γ hγ
    by_cases h : γ ∈ Γ_s0 ∪ Γ_s1
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ,h⟩)
  exact (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add hstatic hresidual).trans hprice))

end
end Koala7000.Cascade26A
