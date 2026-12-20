import ProximityPrize.SubmissionLower.Mount7039
import ProximityPrize.SubmissionLower.ScopedComplete7045
import ProximityPrize.SubmissionLower.QuotientOracle7024
import ProximityPrize.SubmissionLower.Supply7039
import ProximityPrize.SubmissionLower.Remainder7039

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
open Koala7024 Koala7039 Koala7014.CascadePair
open Koala7024.Contact
open scoped Polynomial BigOperators Pointwise

noncomputable section

open Koala7014.CascadePair (lastCut_of_symmetric)


def scopedReady (W : WindowCert) (s : Stage) : Prop :=
  ready W s ∧ Chamber4 (rowClass4 s.r).1

def scopedFeasible (W : WindowCert) (e : Reserve) (k : ℕ) : Prop :=
  ∃ ss, (∀ s ∈ ss, scopedReady W s) ∧ scopedListOK W e W.skI.A ss ∧ checks (xPlan W) e ∧
    scopedPayTotal W e ss + k ≤ middleCap

structure ScopedCarrier {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (W : WindowCert) (A : Finset K)
    (D : Donors (xPlan W) A (kernels M F)) : Prop where
  init : StartData D
  menu : Menu D M.overhead.toNat
  dataP : ScopedPackage M F A W []
  offer : ∀ s, scopedReady W s → Detected M F A W s ∧ Chamber4 (rowClass4 s.r).1

theorem scoped_offer_paid {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7000 M Γ} {W : WindowCert} {A : Finset K}
    (base : ScopedPackage M F A W [])
    (offer : ∀ s, scopedReady W s → Detected M F A W s ∧ Chamber4 (rowClass4 s.r).1)
    {e : Reserve} {k : ℕ} (h : scopedFeasible W e k) :
    ScopedPayable M F A W e k := by
  obtain ⟨ss,h1,h2,h3,h4⟩ := h
  exact ⟨ss,⟨base.last,base.headChamber,fun s hs => offer s (h1 s hs),base.quote⟩,h2,h3,h4⟩

theorem ScopedCarrier.paid {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7000 M Γ} {W : WindowCert} {A : Finset K}
    {D : Donors (xPlan W) A (kernels M F)} (b : ScopedCarrier M F W A D)
    {e : Reserve} {k : ℕ} (h : scopedFeasible W e k) :
    ScopedPayable M F A W e k := scoped_offer_paid b.dataP b.offer h

theorem ScopedCarrier.toCarrier {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7000 M Γ} {W : WindowCert} {A : Finset K}
    {D : Donors (xPlan W) A (kernels M F)} (b : ScopedCarrier M F W A D)
    (readyStage : ∀ s, ready W s → Chamber4 (rowClass4 s.r).1) :
    Carrier M F W A D := by
  refine ⟨b.init,b.menu,⟨b.dataP.last,by simp,?_⟩,?_⟩
  · intro B hs σ n d hd hv
    simpa only [pricing,xPlan] using b.dataP.quote B hs σ n d (rowClass4 W.skI).1
      hd (ch_row D.good.2.1) hv
  · intro s hs
    exact (b.offer s ⟨hs,readyStage s hs⟩).1

structure ScopedBudget39 (W : WindowCert) : Prop where
  sizes : sizeOK W
  copy : W.ones 4 = W.ones 5
  init : common (xPlan W)
  hA : W.h0.A ≤ 25000
  plain : scopedFeasible W .plain 50000000000
  hard : ∀ {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (A : Finset K) (D : Donors (xPlan W) A (kernels M F)),
    122 ≤ M.overhead → M.overhead ≤ 3439 → W.lo ≤ M.overhead.toNat → M.overhead.toNat ≤ W.hi →
    A ⊆ Γ → ScopedCarrier M F W A D →
    ∀ p, Irreducible p → Terminal D p →
      ¬ordinaryCert (xPlan W) A (kernels M F) p → exceptional (exactClass4 p) →
      ScopedSettled M F A W p

def ScopedCompletion7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (W : WindowCert) (P1 : Fin 10 → Source2) : Prop :=
  ∀ {A : Finset K} {D : Donors (xPlan W) A (kernels M F)},
    A ⊆ Γ → D.G 8 = sourceToPoly4 (P1 8) → D.G 9 = sourceToPoly4 (P1 9) →
    D.G 5 = D.G 4 → startingPrice W A (kernels M F) (D.G 4) →
    ScopedPackage M F A W [] →
    (∀ s, scopedReady W s → Detected M F A W s ∧ Chamber4 (rowClass4 s.r).1) →
    staticPrice W + A.card ≤ middleCap

theorem scoped_cascade_with_completion {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 122 ≤ M.overhead) (hmid : M.overhead ≤ 3439)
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
    (src : Koala7000.MiddleBanks.Tested M F W)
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
    (sizes : sizeOK W) (hrow : W.ones 4 = W.ones 5) (hx : common (xPlan W))
    (hA0 : W.h0.A ≤ 25000) (finish : ScopedCompletion7045 F W P1) : Γ.card ≤ middleCap := by
  classical
  have hhi : M.overhead ≤ 4059 := by omega
  let F0 := (rowClass4 W.h0).1
  have hF0_ch : Chamber4 F0 := ch_row hx.1
  have hF0_lt : F0.1 < p7000 := hx.1.2.2.2.2
  set kM := b7000 + M.overhead.toNat
  set kW := b7000 + W.hi
  set g0 := W.h0.g
  have hk_le : kM ≤ kW := Nat.add_le_add_left hW_hi b7000
  have hkM_lo : 131071 ≤ kM := by dsimp only [kM, b7000]; omega
  have hkM_hi : kM ≤ 135130 := by dsimp only [kM, b7000]; omega
  have hcs_mono : csConst kM ≤ csConst kW := by
    unfold csConst
    exact Nat.mul_le_mul (Nat.add_le_add_right hk_le 1) (Cstat_mono_mid hkM_lo (by omega) hk_le)
  have hcp_mono : cpConst kM ≤ cpConst kW := cpConst_mono_mid (by omega)
  let Γ_s0 : Finset K := Γ.filter fun γ => MvPolynomial.eval (jetPoint M F γ) S0_stat = 0
  let Γ_clean : Finset K := Γ \ Γ_s0
  have hclean_H0 : ∀ γ ∈ Γ_clean, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0 := fun γ hγ => by
    have hmem := Finset.mem_sdiff.mp hγ
    exact hH0_van γ hmem.1
      (fun h0 => hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, h0⟩))
  have hstat_s0 : (Γ_s0.card : ℚ) ≤ (cpConst kW : ℚ) * (F0.1 : ℚ) ^ 2 + (csConst kW : ℚ) * (J4 F0 : ℚ) := by
    have h1 := static_surface_product_count M F hlo (by omega) hF0_ch hF0_lt hS0_ne hS0_cap hS0_wt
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
  have hstart : startingPrice W Γ_clean J (D.G 4) := by
    change startingPrice W Γ_clean J (sourceToPoly4 (P1 4))
    rw [← sourceToPoly5_coeff_zero]
    exact price_source (F := F) hlo hhi hW_lo hW_hi Dpole hres (hP1_amb 4)
      (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hW_hi) _) sizes.2) hclean
  have hsymmetric := lastCut_of_symmetric (F := F) hclean hA0 hH0'_ne hH0'_prim
    hH0'_deg hH0'_cap hclean_H0
  have hresidual : staticPrice W + Γ_clean.card ≤ middleCap := by

    refine finish (D := D) hclean rfl rfl rfl hstart ⟨hsymmetric,hF0_ch,by simp,?_⟩ ?_
    · intro B hs σ n d C hd hC hv
      exact estimates M F hlo hhi Dpole hres h22J
        (R := {pricing (xPlan W) with C1 := C, fl := n, depth := d})
        hd hk_le (ch_row hx.1) hC
        hH0'_ne hH0'_prim hH0'_deg hH0'_cap (hs.trans hclean)
        (fun γ hγ => hclean_H0 γ (hs hγ)) hv
    · intro s h
      exact ⟨detected_of_tested (F := F) hlo hhi hW_lo hW_hi Dpole hres hclean src h.1.1 h.1.2, h.2⟩
  have hu : Γ ⊆ Γ_s0 ∪ Γ_clean := by
    intro γ hγ
    by_cases h : γ ∈ Γ_s0
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ,h⟩)
  exact (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_right hstatic _).trans hresidual))

theorem scoped_completion_of_budget {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (cov : Coverage44 M.overhead.toNat) (hlo : 122 ≤ M.overhead) (hmid : M.overhead ≤ 3439)
    (W : WindowCert)
    (hW_lo : W.lo ≤ M.overhead.toNat) (hW_hi : M.overhead.toNat ≤ W.hi)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (P1 : Fin 10 → Source2) (hP1_ne : ∀ idx, P1 idx ≠ 0)
    (hP1_amb : ∀ idx, let r := W.ones idx;
      P1 idx ∈ Koala7000.Plucker.TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
        (r.S * T7000 + M.overhead.toNat * (r.D + r.w)))
    (b : ScopedBudget39 W) : ScopedCompletion7045 F W P1 := by
  intro A D hA hG8 hG9 copy initial dataP offer
  obtain ⟨oracle,menu⟩ := quotient_oracle M F cov hlo hmid (xPlan W) hW_lo hW_hi Dpole hres P1
    hP1_ne hP1_amb hA D hG8 hG9
  let carrier : ScopedCarrier M F W A D := ⟨⟨copy,b.copy,initial,oracle⟩,menu,dataP,offer⟩
  exact scopedCompleteCount carrier.init (carrier.paid b.plain)
    (b.hard M F A D hlo hmid hW_lo hW_hi hA carrier)

end
end Koala7000.Cascade26A
