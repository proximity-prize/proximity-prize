import ProximityPrize.SubmissionLower.AdaptiveMiddle
import ProximityPrize.SubmissionLower.Cascade26A
import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.MiddleWindow7014W1
import ProximityPrize.SubmissionLower.MiddleWindow7014W2
import ProximityPrize.SubmissionLower.MiddleWindow7014W3
import ProximityPrize.SubmissionLower.MiddleWindow7014W4
import ProximityPrize.SubmissionLower.MiddleWindow7014W5
import ProximityPrize.SubmissionLower.MiddleWindow7014W6
import ProximityPrize.SubmissionLower.MiddleWindow7014W7
import ProximityPrize.SubmissionLower.MiddleWindow7014W8
import ProximityPrize.SubmissionLower.MiddleWindow7014W9
import ProximityPrize.SubmissionLower.MiddleWindow7014W10
import ProximityPrize.SubmissionLower.MiddleWindow7014W11
import ProximityPrize.SubmissionLower.MiddleWindow7014W12
import ProximityPrize.SubmissionLower.MiddleWindow7014W13
import ProximityPrize.SubmissionLower.MiddleWindow7014W14
import ProximityPrize.SubmissionLower.MiddleWindow7014W15
import ProximityPrize.SubmissionLower.MiddleWindow7014W16
import ProximityPrize.SubmissionLower.MiddleWindow7014W17
import ProximityPrize.SubmissionLower.MiddleWindow7014W18
import ProximityPrize.SubmissionLower.MiddleWindow7014W19
import ProximityPrize.SubmissionLower.MiddleWindow7014W20

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.20 cover separately
budgets static content and the remaining moving degrees. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

/-!
# Middle Window Assembly (`[1401, 3539]`) for KoalaBear `70.20` Bits

Instantiates `MiddleBanks7000.middle_banks_7000` across all 20 middle windows `win1`..`win20`
covering every overhead `1401 ≤ M.overhead ≤ 3539`, strips static content from the two-pole
donors `(H0, H1)` via `FloorBeforeFrob7000.stripStaticContent5`, applies the 14 kernel-verified
4-cap reverse-assignment + 3-tier terminal certificates `MiddleWindow7014W1`..`W14` (splitting the static degree of H0 in LO and the static degree and width of H1 in HI), and exports `middle_window_3215 : IsolatedJet22JSpec7014 → MiddleWindow3215`.
-/

namespace Koala7000.MiddleWindow7000

open Koala7000.Protocol
open Koala7000.MiddleBanks (WindowCert MiddleBanksData middle_banks_7000 win)
open Koala7014.Bezout4Cap (Cap4 Chamber4 addCap4 leCap4 cap4OfRow HasCap4 hasCap4_mono)
open Koala7000.StaticDiff (IsZFree zCoeff T7000 b7000)
open Koala7000.StaticSurface (TrueWeightLT exactCap4 hasCap4_exactCap4 chamber4_exactCap4)
open Koala7000.FloorBeforeFrob (Poly5 hasseZ5 sourceToPoly5 specFrob stripStaticContent5
  cap4OfPoly5 chamber4_cap4OfPoly5 hasseZ5_C_mul_of_isZFree sourceToPoly5_hasseZ sourceToPoly5_hasseV aeval_jetPoint_specFrob)
open Koala7000.Cascade26A (cascade_reverse_bound)
open Koala7000.IsolatedJet22J (p7000 Poly4 jetPoint)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.ReverseCheck (PriceCover AdaptiveCover reuseWindow movingWindow rowClass4)
open Koala7014.MiddleWindowCerts
open Koala7000.Closing (MiddleWindow3215 midBudget7000)
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)

noncomputable section

abbrev K := K1.K
abbrev L := K1_14.L

private lemma trueWeightLT_mono {R : Poly4} {k M1 M2 : ℕ}
    (h1 : TrueWeightLT R k M1) (hle : M1 ≤ M2) : TrueWeightLT R k M2 := by
  rcases h1 with ⟨R0, c, hc, hR, hwt⟩
  exact ⟨R0, c, hc, hR, fun m hm => lt_of_lt_of_le (hwt m hm) hle⟩

private lemma hasseDeriv_C_mul_poly5 (r : ℕ) (S : Poly4) (H : Poly5) :
    Polynomial.hasseDeriv r (Polynomial.C S * H) = Polynomial.C S * Polynomial.hasseDeriv r H := by
  rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, map_smul]

private lemma specFrob_C_mul (S : Poly4) (H : Poly5) :
    specFrob (Polynomial.C S * H) = S * specFrob H := by
  rw [map_mul]; congr 1; simp [specFrob]

private lemma stripped_hasse_vanishing {u del} (M : P1.ModelAt 34727 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) {H : Source2} {S_stat : Poly4} {H' : Poly5} {g : ℕ}
    (hSZ : IsZFree S_stat) (hfac : sourceToPoly5 H = Polynomial.C S_stat * H')
    (hzero : ∀ γ ∈ Γ, ∀ r0 ≤ g, ∀ r1 ≤ g,
      evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 H)) (M.label γ) (F.scalar γ) = 0) :
    ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S_stat ≠ 0 →
      ∀ r0 ≤ g, ∀ r1 ≤ g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H'))) = 0 := by
  intro γ hγ hS_nz r0 hr0 r1 hr1
  have hprod0 : MvPolynomial.eval (jetPoint M F γ) S_stat *
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H'))) = 0 := by
    rw [← map_mul, ← specFrob_C_mul, ← hasseDeriv_C_mul_poly5, ← hasseZ5_C_mul_of_isZFree r0 hSZ,
      ← hfac, ← sourceToPoly5_hasseZ, ← sourceToPoly5_hasseV]
    change MvPolynomial.aeval (jetPoint M F γ)
      (specFrob (sourceToPoly5 (sourceHasse2 1 r1 (sourceHasse2 0 r0 H)))) = 0
    rw [aeval_jetPoint_specFrob, hzero γ hγ r0 hr0 r1 hr1, map_zero]
  exact (mul_eq_zero.mp hprod0).resolve_left hS_nz

private lemma all_win_prices (wIdx : Fin 20) : AdaptiveCover (win wIdx) midBudget7000 := by
  fin_cases wIdx
  · exact price_w1
  · exact price_w2
  · exact price_w3
  · exact price_w4
  · exact price_w5
  · exact price_w6
  · exact price_w7
  · exact price_w8
  · exact price_w9
  · exact price_w10
  · exact price_w11
  · exact price_w12
  · exact price_w13
  · exact price_w14
  · exact price_w15
  · exact price_w16
  · exact price_w17
  · exact price_w18
  · exact price_w19
  · exact price_w20

private lemma all_win_weights (wIdx : Fin 20) :
    let W := win wIdx
    W.h0.S * T7000 + 2 * W.hi * (W.h0.D + W.h0.w) ≤ p7000 ∧
    W.h1.S * T7000 + 2 * W.hi * (W.h1.D + W.h1.w) ≤ p7000 := by
  fin_cases wIdx <;> decide +kernel

/-- **Middle-Band Closure Theorem (`middle_window_3215`):**
Assuming `IsolatedJet22JSpec7014`, every anchored KoalaBear `70.20`-bit family with pole
overhead `1401 ≤ M.overhead ≤ 3539` has cardinality at most `midBudget7000 = 274,453,460,353,445,415`. -/
theorem middle_window_3215 (h22J : IsolatedJet22JSpec7014) : MiddleWindow3215 := by
  intro u D M Γ hFam hlo hhi
  obtain ⟨banks⟩ := middle_banks_7000 M hFam hlo hhi
  set W := win banks.wIdx
  have hk2 : 2 ≤ b7000 + M.overhead.toNat := by unfold b7000; omega
  obtain ⟨S0_stat, H0', hS0_ne, hS0_Z, hH0'_ne, hfac0, hH0'_prim, hcap0_le, hH0'_deg, hH0'_cap0, hS0_wt0⟩ :=
    stripStaticContent5 hk2 banks.H0_ne banks.H0_amb
  obtain ⟨S1_stat, H1', hS1_ne, hS1_Z, hH1'_ne, hfac1, hH1'_prim, hcap1_le, hH1'_deg, hH1'_cap0, hS1_wt0⟩ :=
    stripStaticContent5 hk2 banks.H1_ne banks.H1_amb
  have hH0_van := stripped_hasse_vanishing M hFam hS0_Z hfac0 banks.H0_zero
  have hH1_van := stripped_hasse_vanishing M hFam hS1_Z hfac1 banks.H1_zero
  have hwt_hi := all_win_weights banks.wIdx
  have hS0_wt : TrueWeightLT S0_stat (b7000 + M.overhead.toNat) p7000 :=
    trueWeightLT_mono hS0_wt0 <|
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 banks.hhi)) _).trans hwt_hi.1
  have hS1_wt : TrueWeightLT S1_stat (b7000 + M.overhead.toNat) p7000 :=
    trueWeightLT_mono hS1_wt0 <|
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 banks.hhi)) _).trans hwt_hi.2
  rcases
    all_win_prices banks.wIdx (exactCap4 S0_stat) (cap4OfPoly5 H0') (exactCap4 S1_stat) (cap4OfPoly5 H1')
      (chamber4_exactCap4 _) (chamber4_cap4OfPoly5 _) (chamber4_exactCap4 _) (chamber4_cap4OfPoly5 _)
      hcap0_le hcap1_le with h | h
  · obtain ⟨a, b, f, g, limit, hs0, hs1, hm0, hm1, hf, hg, hf_lt, hg_lt, hp, guards, rev⟩ := h
    let V := movingWindow W a b
    have hS0_cap : HasCap4 S0_stat (f, 0) :=
      hasCap4_mono (c1 := (exactCap4 S0_stat, 0)) ⟨hs0, le_rfl⟩ (hasCap4_exactCap4 hS0_Z)
    have hS1_cap : HasCap4 S1_stat (g, 0) :=
      hasCap4_mono (c1 := (exactCap4 S1_stat, 0)) ⟨hs1, le_rfl⟩ (hasCap4_exactCap4 hS1_Z)
    have hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (rowClass4 V.h0) :=
      fun j => hasCap4_mono (c1 := (cap4OfPoly5 H0', W.h0.A)) ⟨hm0, le_rfl⟩ (hH0'_cap0 j)
    have hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) (rowClass4 V.h1) :=
      fun j => hasCap4_mono (c1 := (cap4OfPoly5 H1', W.h1.A)) ⟨hm1, le_rfl⟩ (hH1'_cap0 j)
    exact cascade_reverse_bound M hFam hlo hhi h22J V
      banks.hlo banks.hhi banks.Dpole banks.hres banks.P1 banks.P1_ne banks.P1_amb banks.P1_zero
      hf hg hf_lt hg_lt hp
      hS0_ne hS0_Z hS0_cap hS0_wt hS1_ne hS1_Z hS1_cap hS1_wt
      hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap
      (fun γ hγ h0 _ => hH0_van γ hγ h0) hH1_van guards rev
  · obtain ⟨a, b, f, g, limit, hs0, hs1, hm0, hm1, hf, hg, hf_lt, hg_lt, hp, guards, rev⟩ := h
    let V := movingWindow (reuseWindow W) a b
    have hS0_cap : HasCap4 (1 : Poly4) (f, 0) := by
      simpa using Koala7014.Bezout4Cap.hasCap4_C (f, 0) 1
    have hS0_Z' : IsZFree (1 : Poly4) := by simp [IsZFree]
    have hS0_wt' : TrueWeightLT (1 : Poly4) (b7000 + M.overhead.toNat) p7000 := by
      refine ⟨1, 1, one_ne_zero, by simp, ?_⟩
      simp [p7000]
    have hS1_cap : HasCap4 S1_stat (g, 0) :=
      hasCap4_mono (c1 := (exactCap4 S1_stat, 0)) ⟨hs1, le_rfl⟩ (hasCap4_exactCap4 hS1_Z)
    have hH0'_cap : ∀ j, HasCap4 (H1'.coeff j) (rowClass4 V.h0) :=
      fun j => hasCap4_mono (c1 := (cap4OfPoly5 H1', W.h1.A)) ⟨hm0, le_rfl⟩ (hH1'_cap0 j)
    have hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) (rowClass4 V.h1) :=
      fun j => hasCap4_mono (c1 := (cap4OfPoly5 H1', W.h1.A)) ⟨hm1, le_rfl⟩ (hH1'_cap0 j)
    exact cascade_reverse_bound M hFam hlo hhi h22J V
      banks.hlo banks.hhi banks.Dpole banks.hres banks.P1 banks.P1_ne banks.P1_amb banks.P1_zero
      hf hg hf_lt hg_lt hp
      one_ne_zero hS0_Z' hS0_cap hS0_wt' hS1_ne hS1_Z hS1_cap hS1_wt
      hH1'_ne hH1'_ne hH1'_prim hH1'_prim hH1'_deg hH0'_cap hH1'_deg hH1'_cap
      (fun γ hγ _ h1 => hH1_van γ hγ h1) hH1_van guards rev

end

end Koala7000.MiddleWindow7000
