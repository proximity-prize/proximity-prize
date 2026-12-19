import ProximityPrize.SubmissionLower.QuotientOracle7024
import ProximityPrize.SubmissionLower.HelperSources7029

/-! Lift the rectangular interpolants and apply the partition on the
complement of the static part of the common isolator. -/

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

open Koala7014.CascadePair (lastCut_of_symmetric)

def wt2 (h : ℕ) (r : BankRow) := r.S * T7000 + 2 * h * (r.D + r.w)

def sizeOK (W : WindowCert) : Prop :=
  wt2 W.hi W.h0 ≤ p7000 ∧
  (W.ones 4).S * T7000 + W.hi * ((W.ones 4).D + (W.ones 4).w) < p7000 ∧
  wt2 W.hi W.skI < p7000 ∧ wt2 W.hi W.skT < p7000

instance (W : WindowCert) : Decidable (sizeOK W) := by unfold sizeOK; infer_instance

lemma wt2_mono (r : BankRow) {h H : ℕ} (hle : h ≤ H) : wt2 h r ≤ wt2 H r :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hle)) _

theorem cascade_reverse_bound (cov : Koala7000.Anchor25QCert.Coverage) {u del} (M : P1.ModelAt 34901 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 901 ≤ M.overhead) (hhi : M.overhead ≤ 3726)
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
    {HI : Source2} (hHI : HI ≠ 0)
    (hHI_amb : let r := W.skI; HI ∈ Koala7000.Plucker.TriWeightedAmbient
      r.D r.w r.t r.u 25000 r.A (b7000 + M.overhead.toNat) (wt2 M.overhead.toNat r))
    (hHI_zero : ∀ γ ∈ Γ, ∀ i ≤ W.mI, ∀ k ≤ W.skI.g,
      evalAt2 (sourceHasse2 1 k (sourceHasse2 0 i HI)) (M.label γ) (F.scalar γ) = 0)
    {HT : Source2} (hHT : HT ≠ 0)
    (hHT_amb : let r := W.skT; HT ∈ Koala7000.Plucker.TriWeightedAmbient
      r.D r.w r.t r.u 25000 r.A (b7000 + M.overhead.toNat) (wt2 M.overhead.toNat r))
    (hHT_zero : ∀ γ ∈ Γ, ∀ i ≤ W.mT, ∀ k ≤ W.skT.g,
      evalAt2 (sourceHasse2 1 k (sourceHasse2 0 i HT)) (M.label γ) (F.scalar γ) = 0)
    {HU : Source2} (hHU : HU ≠ 0)
    (hHU_amb : let r := W.skU; HU ∈ Koala7000.Plucker.TriWeightedAmbient
      r.D r.w r.t r.u 25000 r.A (b7000 + M.overhead.toNat) (wt2 M.overhead.toNat r))
    (hHU_zero : ∀ γ ∈ Γ, ∀ i ≤ W.mU, ∀ k ≤ W.skU.g,
      evalAt2 (sourceHasse2 1 k (sourceHasse2 0 i HU)) (M.label γ) (F.scalar γ) = 0)
    {S0_stat : Poly4} {H0' : Poly5}
    (hS0_ne : S0_stat ≠ 0) (hS0_Z : IsZFree S0_stat)
    (hS0_cap : HasCap4 S0_stat ((rowClass4 W.h0).1, 0))
    (hS0_wt : TrueWeightLT S0_stat (b7000 + M.overhead.toNat) p7000)
    (hH0'_ne : H0' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ W.h0.A)
    (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (rowClass4 W.h0))
    (hH0_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S0_stat ≠ 0 →
      ∀ r0 ≤ W.h0.g, ∀ r1 ≤ W.h0.g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hsz : sizeOK W) (b : Budget W) : Γ.card ≤ middleCap := by
  classical
  obtain ⟨hrow,hA0,_,hx,hy,ht,hi,hup,_⟩ := b.plain
  let F0 := (rowClass4 W.h0).1
  have hF0_ch : Chamber4 F0 := ch_row hx.1
  have hF0_lt : F0.1 < p7000 := hx.1.2.2.2.2
  set kM := b7000 + M.overhead.toNat
  set kW := b7000 + W.hi
  set g0 := W.h0.g
  have hk_le : kM ≤ kW := Nat.add_le_add_left hW_hi b7000
  have hkM_lo : 131071 ≤ kM := by dsimp only [kM, b7000]; omega
  have hkM_hi : kM ≤ 134797 := by dsimp only [kM, b7000]; omega
  have hcs_mono : csConst kM ≤ csConst kW := by
    unfold csConst
    exact Nat.mul_le_mul (Nat.add_le_add_right hk_le 1) (Cstat_mono_mid hkM_lo hkM_hi hk_le)
  have hcp_mono : cpConst kM ≤ cpConst kW := cpConst_mono_mid hkM_hi
  let Γ_s0 : Finset K := Γ.filter fun γ => MvPolynomial.eval (jetPoint M F γ) S0_stat = 0
  let Γ_clean : Finset K := Γ \ Γ_s0
  have hclean_H0 : ∀ γ ∈ Γ_clean, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0 := fun γ hγ => by
    have hmem := Finset.mem_sdiff.mp hγ
    exact hH0_van γ hmem.1
      (fun h0 => hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, h0⟩))
  have hstat_s0 : (Γ_s0.card : ℚ) ≤ (cpConst kW : ℚ) * (F0.1 : ℚ) ^ 2 + (csConst kW : ℚ) * (J4 F0 : ℚ) := by
    have h1 := static_surface_product_count M F hlo hhi hF0_ch hF0_lt hS0_ne hS0_cap hS0_wt
      (Finset.filter_subset _ _) (fun γ hγ => by rw [eval_staticJetPoint_eq_jetPoint M F γ hS0_Z]; exact (Finset.mem_filter.mp hγ).2)
    have hJnn : (0 : ℚ) ≤ (J4 F0 : ℚ) := by exact_mod_cast J4_nonneg hF0_ch
    have hcsQ : (csConst kM : ℚ) ≤ (csConst kW : ℚ) := by exact_mod_cast hcs_mono
    have hcpQ : (cpConst kM : ℚ) ≤ (cpConst kW : ℚ) := by exact_mod_cast hcp_mono
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right hcpQ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hcsQ hJnn))
  have hstatic : Γ_s0.card ≤ staticPrice W := by
    have hj0 : ((J4 F0).toNat : ℚ) = (J4 F0 : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (J4_nonneg hF0_ch)
    change Γ_s0.card ≤ csConst kW * (J4 F0).toNat + cpConst kW * (F0.1 * F0.1)
    rw [← Nat.cast_le (α := ℚ)]
    push_cast
    rw [hj0,add_comm]
    simpa only [sq] using hstat_s0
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
  let ix (j : Fin 10) : Fin 10 := if j = 5 then 4 else j
  have hir : ∀ j : Fin 10, W.ones (ix j) = W.ones j := by
    intro j
    by_cases hj : j = 5
    · subst j; exact hrow
    · simp only [ix,ite_eq_right hj]
  let D : Donors (xPlan W) Γ_clean J := {
    G := fun j => F_one (ix j)
    ne := fun j => hne_one (ix j)
    cap := fun j => by
      change HasCap4 _ (rowClass4 (W.ones j))
      rw [← hir j]
      exact hcap_one (ix j)
    van := fun j r hr γ hγ => RingHom.mem_ker.mpr
      (hvan_one (ix j) r (by rw [hir j]; exact hr) γ (hclean hγ))
    slope := by
      intro p hi ht hlt hu
      obtain ⟨hc,hn,hv⟩ := D2_partner_of_slope_prime M F hi ht hlt hu
      exact ⟨D2 p,hn,hc,fun γ hγ hp => RingHom.mem_ker.mpr
        (hv γ (hclean hγ) (RingHom.mem_ker.mp hp))⟩
    good := hx }
  have ho := quotient_oracle cov M F hlo hhi (xPlan W) hW_lo hW_hi Dpole hres P1 hP1_ne hP1_amb
    hclean D rfl rfl
  have hstart : startingPrice W Γ_clean J (D.G 4) := by
    change startingPrice W Γ_clean J (sourceToPoly4 (P1 4))
    rw [← sourceToPoly5_coeff_zero]
    exact price_source (F := F) hlo hhi hW_lo hW_hi Dpole hres (hP1_amb 4)
      (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hW_hi) _) hsz.2.1) hclean
  obtain ⟨aI,jI,hqI,hvI⟩ := helper_source (F := F) (r := W.skI) (n := W.mI)
    hHI hHI_amb hHI_zero
  have hpriceI : startingPrice W Γ_clean J aI.q := by
    rw [hqI]
    exact price_source (F := F) hlo hhi hW_lo hW_hi Dpole hres hHI_amb
      (lt_of_le_of_lt (wt2_mono _ hW_hi) hsz.2.2.1) hclean
  obtain ⟨aT,jT,hqT,hvT⟩ := helper_source (F := F) (r := W.skT) (n := W.mT)
    hHT hHT_amb hHT_zero
  have hpriceT : startingPrice W Γ_clean J aT.q := by
    rw [hqT]
    exact price_source (F := F) hlo hhi hW_lo hW_hi Dpole hres hHT_amb
      (lt_of_le_of_lt (wt2_mono _ hW_hi) hsz.2.2.2) hclean
  obtain ⟨aU,jU,hqU,hvU⟩ := helper_source (F := F) (r := W.skU) (n := W.mU)
    hHU hHU_amb hHU_zero
  have hsymmetric := lastCut_of_symmetric (F := F) hclean hA0 hH0'_ne hH0'_prim
    hH0'_deg hH0'_cap hclean_H0
  have hresidual : staticPrice W + Γ_clean.card ≤ middleCap := by
    refine partition_count (A := Γ_clean) (J := J)
      ⟨D,rfl,ho,aI,aT,aU,hstart,hpriceI,hpriceT,?_,?_,?_,?_,?_⟩ b
    · intro B hs hsv
      exact estimates M F hlo hhi Dpole hres h22J (R := pricing (xPlan W))
        hx.2.2.2.1 hk_le (ch_row hx.1) (ch_row hx.2.1)
        hH0'_ne hH0'_prim hH0'_deg hH0'_cap (hs.trans hclean)
        (fun γ hγ => hclean_H0 γ (hs hγ)) (hvI B (hs.trans hclean) hsv)
    · intro B hs hsv
      exact estimates M F hlo hhi Dpole hres h22J (R := pricing (yPlan W))
        hy.2.2.2.1 hk_le (ch_row hy.1) (ch_row hy.2.1)
        hH0'_ne hH0'_prim hH0'_deg hH0'_cap (hs.trans hclean)
        (fun γ hγ => hclean_H0 γ (hs hγ)) (hvT B (hs.trans hclean) hsv)
    · intro B hs hsv
      exact estimates M F hlo hhi Dpole hres h22J (R := pricing (uPlan W))
        hup.2.2.2.1 hk_le (ch_row hup.1) (ch_row hup.2.1)
        hH0'_ne hH0'_prim hH0'_deg hH0'_cap (hs.trans hclean)
        (fun γ hγ => hclean_H0 γ (hs hγ)) (hvU B (hs.trans hclean) hsv)
    · intro B hs
      exact estimates M F hlo hhi Dpole hres h22J (R := pricing (tPlan W))
        ht.2.2.2.1 hk_le (ch_row ht.1) (ch_row ht.2.1)
        hH0'_ne hH0'_prim hH0'_deg hH0'_cap (hs.trans hclean)
        (fun γ hγ => hclean_H0 γ (hs hγ)) (hsymmetric.subset hs)
    · intro B hs
      exact estimates M F hlo hhi Dpole hres h22J (R := pricing (iPlan W))
        hi.2.2.2.1 hk_le (ch_row hi.1) (ch_row hi.2.1)
        hH0'_ne hH0'_prim hH0'_deg hH0'_cap (hs.trans hclean)
        (fun γ hγ => hclean_H0 γ (hs hγ)) (hsymmetric.subset hs)
  have hu : Γ ⊆ Γ_s0 ∪ Γ_clean := by
    intro γ hγ
    by_cases h : γ ∈ Γ_s0
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ,h⟩)
  exact (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_right hstatic _).trans hresidual))

end
end Koala7000.Cascade26A
