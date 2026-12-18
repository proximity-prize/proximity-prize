import ProximityPrize.SubmissionLower.Cascade26A
import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.MiddleWindow7014W0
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
import ProximityPrize.SubmissionLower.MiddleWindow7014W21
import ProximityPrize.SubmissionLower.MiddleWindow7014W22
import ProximityPrize.SubmissionLower.MiddleWindow7014W23
import ProximityPrize.SubmissionLower.MiddleWindow7014W24
import ProximityPrize.SubmissionLower.AsymBanks7021

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

/-!
# Middle Window Assembly (`[1058, 3600]`) for KoalaBear `70.23` Bits

Instantiates `MiddleBanks7000.middle_banks_7000` across all 25 middle windows `win0`..`win24`
covering every overhead `1058 ≤ M.overhead ≤ 3600`, strips static content from the two-pole
donors `(H0, H1)` via `FloorBeforeFrob7000.stripStaticContent5`, checks the
static degree and width against the priced rectangles in each window,
and exports `middle_window_3215 : IsolatedJet22JSpec7014 → MiddleWindow3215`.
-/

namespace Koala7000.MiddleWindow7000

open Koala7000.Protocol
open Koala7000.MiddleBanks (WindowCert BankRow MiddleBanksData middle_banks_7000 win)
open Koala7014.Bezout4Cap (Cap4 Chamber4 addCap4 leCap4 cap4OfRow HasCap4 hasCap4_mono)
open Koala7000.StaticDiff (IsZFree zCoeff T7000 b7000)
open Koala7000.StaticSurface (TrueWeightLT exactCap4 hasCap4_exactCap4 chamber4_exactCap4)
open Koala7000.FloorBeforeFrob (Poly5 hasseZ5 sourceToPoly5 specFrob stripStaticContent5
  chamber4_cap4OfPoly5 cap4OfPoly5 hasseZ5_C_mul_of_isZFree sourceToPoly5_hasseZ sourceToPoly5_hasseV aeval_jetPoint_specFrob)
open Koala7000.Cascade26A (cascade_reverse_bound)
open Koala7000.IsolatedJet22J (p7000 Poly4 jetPoint)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.ReverseCheck (curOfOnes reverseExpr reverseGuardsBool priceAt isHiWindow Branch19 switch19 AllBranches20 contains20 prim0 prim1 splitW s0cap s1cap AllCharges19)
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

private lemma stripped_hasse_vanishing {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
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


private lemma all_win_prices (wIdx : Fin 25) :
    AllBranches20 (win wIdx) midBudget7000 := by
  fin_cases wIdx
  · exact prices_w0
  · exact prices_w1
  · exact prices_w2
  · exact prices_w3
  · exact prices_w4
  · exact prices_w5
  · exact prices_w6
  · exact prices_w7
  · exact prices_w8
  · exact prices_w9
  · exact prices_w10
  · exact prices_w11
  · exact prices_w12
  · exact prices_w13
  · exact prices_w14
  · exact prices_w15
  · exact prices_w16
  · exact prices_w17
  · exact prices_w18
  · exact prices_w19
  · exact prices_w20
  · exact prices_w21
  · exact prices_w22
  · exact prices_w23
  · exact prices_w24

private lemma static_weights20 (i : Fin 25) :
    let W := win i
    W.h0.S * T7000 + 2 * W.hi * (W.h0.D + W.h0.w) ≤ p7000 ∧
    W.h1.S * T7000 + 2 * W.hi * (W.h1.D + W.h1.w) ≤ p7000 := by
  fin_cases i <;> decide +kernel

private def row4 (r : BankRow) : Cap4 := cap4OfRow r.D r.w r.t r.u

/-- The two factors share each of the original four degree bounds. A large
static width costs at least half that many units of ordinary degree. -/
private lemma choose19 (W : WindowCert) (hprices : AllBranches20 W midBudget7000) {s0 s1 c0 c1 : Cap4}
    (hs0 : Chamber4 s0) (hs1 : Chamber4 s1) (hc0 : Chamber4 c0) (hc1 : Chamber4 c1)
    (h0 : leCap4 (addCap4 s0 c0) (row4 W.h0))
    (h1 : leCap4 (addCap4 s1 c1) (row4 W.h1)) :
    ∃ b : Branch19, (b.reuse ≠ true → leCap4 s0 (s0cap (splitW W b))) ∧ leCap4 s1 (s1cap (splitW W b)) ∧
      leCap4 c0 (row4 (prim0 W b)) ∧ leCap4 c1 (row4 (prim1 W b)) ∧
      AllCharges19 (splitW W b) midBudget7000 := by
  simp only [leCap4, addCap4, row4, cap4OfRow, Chamber4] at hs0 hs1 hc0 hc1 h0 h1
  obtain ⟨b, ⟨hd, hD, hw, hW, hv1, hv2⟩, hp⟩ :=
    hprices s1.1 s1.2.2.2 s0.2.2.2 (by omega) (by omega) (by omega)
  refine ⟨b, ?_, ?_, ?_, ?_, hp⟩
  · intro hn
    by_cases h : b.first = 1 <;>
      simp [leCap4, s0cap, cap4OfRow, splitW, switch19, h, hn] <;> omega
  · simp only [leCap4, s1cap, cap4OfRow, splitW, switch19]; omega
  · by_cases h : b.first = 2 <;>
      simp [leCap4, row4, cap4OfRow, prim0, switch19, h] <;> omega
  · simp only [leCap4, row4, cap4OfRow, prim1, switch19]; omega

private lemma prim0_A (W : WindowCert) (b : Branch19) : (prim0 W b).A = W.h0.A := by
  unfold prim0; split <;> rfl
private lemma prim0_g (W : WindowCert) (b : Branch19) : (prim0 W b).g = W.h0.g := by
  unfold prim0; split <;> rfl
private lemma prim1_A (W : WindowCert) (b : Branch19) : (prim1 W b).A = W.h1.A := by
  rfl
private lemma prim1_g (W : WindowCert) (b : Branch19) : (prim1 W b).g = W.h1.g := by
  rfl

/-- **Middle-Band Closure Theorem (`middle_window_3215`):**
Assuming `IsolatedJet22JSpec7014`, every anchored KoalaBear `70.23`-bit family with pole
overhead `1058 ≤ M.overhead ≤ 3600` has cardinality at most `midBudget7000 = 274,364,872,276,545,120`. -/
theorem middle_window_3215 (h22J : IsolatedJet22JSpec7014) : MiddleWindow3215 := by
  intro u D M Γ hFam hlo hhi
  obtain ⟨banks⟩ := middle_banks_7000 M hFam hlo hhi
  set W := win banks.wIdx
  have hsrc := Koala7000.Cascade26A.asym_source21 M hFam
    (Koala7000.MiddleBanks.qRow21 W.hi) (Koala7000.MiddleBanks.asym_banks_7021 M hFam banks)
  have hesrc := Koala7000.Cascade26A.asym_source22 M hFam
    (Koala7000.MiddleBanks.eRow22 W.hi) (Koala7000.MiddleBanks.eOrder22 W.hi)
    (Koala7000.MiddleBanks.early_banks_7022 M hFam banks)
  have hk2 : 2 ≤ b7000 + M.overhead.toNat := by unfold b7000; omega
  obtain ⟨S0_stat, H0', hS0_ne, hS0_Z, hH0'_ne, hfac0, hH0'_prim, hcap0_le, hH0'_deg, hH0'_cap0, hS0_wt0⟩ :=
    stripStaticContent5 hk2 banks.H0_ne banks.H0_amb
  obtain ⟨S1_stat, H1', hS1_ne, hS1_Z, hH1'_ne, hfac1, hH1'_prim, hcap1_le, hH1'_deg, hH1'_cap0, hS1_wt0⟩ :=
    stripStaticContent5 hk2 banks.H1_ne banks.H1_amb
  have hH0_van := stripped_hasse_vanishing M hFam hS0_Z hfac0 banks.H0_zero
  have hH1_van := stripped_hasse_vanishing M hFam hS1_Z hfac1 banks.H1_zero
  have hwt_hi := static_weights20 banks.wIdx
  have hS0_wt : TrueWeightLT S0_stat (b7000 + M.overhead.toNat) p7000 :=
    trueWeightLT_mono hS0_wt0 <|
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 banks.hhi)) _).trans hwt_hi.1
  have hS1_wt : TrueWeightLT S1_stat (b7000 + M.overhead.toNat) p7000 :=
    trueWeightLT_mono hS1_wt0 <|
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 banks.hhi)) _).trans hwt_hi.2
  obtain ⟨b, hs0, hs1, hp0, hp1, hprices⟩ := choose19 W (all_win_prices banks.wIdx)
    (chamber4_exactCap4 S0_stat) (chamber4_exactCap4 S1_stat)
    (chamber4_cap4OfPoly5 H0') (chamber4_cap4OfPoly5 H1') hcap0_le hcap1_le
  let V := splitW W b
  have hS1_cap : HasCap4 S1_stat (s1cap V, 0) :=
    hasCap4_mono (c1 := (exactCap4 S1_stat, 0)) ⟨hs1, le_rfl⟩ (hasCap4_exactCap4 hS1_Z)
  have hd0 : H0'.natDegree ≤ (prim0 W b).A := by rw [prim0_A]; exact hH0'_deg
  have hd1 : H1'.natDegree ≤ (prim1 W b).A := by rw [prim1_A]; exact hH1'_deg
  have hC0 : ∀ j, HasCap4 (H0'.coeff j) (row4 (prim0 W b), (prim0 W b).A) := by
    intro j; rw [prim0_A]
    exact hasCap4_mono (c1 := (cap4OfPoly5 H0', W.h0.A)) ⟨hp0, le_rfl⟩ (hH0'_cap0 j)
  have hC1 : ∀ j, HasCap4 (H1'.coeff j) (row4 (prim1 W b), (prim1 W b).A) := by
    intro j; rw [prim1_A]
    exact hasCap4_mono (c1 := (cap4OfPoly5 H1', W.h1.A)) ⟨hp1, le_rfl⟩ (hH1'_cap0 j)
  have hvan1 : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M hFam γ) S1_stat ≠ 0 →
      ∀ r0 ≤ (prim1 W b).g, ∀ r1 ≤ (prim1 W b).g,
        MvPolynomial.eval (jetPoint M hFam γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0 := by
    rw [prim1_g]; exact hH1_van
  by_cases swap : b.reuse = true
  · have he : (splitW (win banks.wIdx) b).h0 = prim1 W b := by
      simp [splitW, swap, W]
    have hS0_cap : HasCap4 (1 : Poly4) (s0cap V, 0) := by
      simpa using Koala7014.Bezout4Cap.hasCap4_C (s0cap V, 0) 1
    have hS0_Z' : IsZFree (1 : Poly4) := by simp [IsZFree]
    have hS0_wt' : TrueWeightLT (1 : Poly4) (b7000 + M.overhead.toNat) p7000 := by
      refine ⟨1, 1, one_ne_zero, by simp, ?_⟩
      simp [p7000]
    refine cascade_reverse_bound M hFam hlo hhi h22J banks b hsrc hesrc
      one_ne_zero hS0_Z' hS0_cap hS0_wt' hS1_ne hS1_Z hS1_cap hS1_wt
      hH1'_ne hH1'_ne hH1'_prim hH1'_prim ?_ ?_ hd1 hC1 ?_ hvan1
      hprices
    · rw [he]; exact hd1
    · rw [he]; exact hC1
    · rw [he]; exact fun γ hγ _ => hvan1 γ hγ
  · have he : (splitW (win banks.wIdx) b).h0 = prim0 W b := by
      simp [splitW, swap, W]
    have hS0_cap : HasCap4 S0_stat (s0cap V, 0) :=
      hasCap4_mono (c1 := (exactCap4 S0_stat, 0)) ⟨hs0 swap, le_rfl⟩ (hasCap4_exactCap4 hS0_Z)
    refine cascade_reverse_bound M hFam hlo hhi h22J banks b hsrc hesrc
      hS0_ne hS0_Z hS0_cap hS0_wt hS1_ne hS1_Z hS1_cap hS1_wt
      hH0'_ne hH1'_ne hH0'_prim hH1'_prim ?_ ?_ hd1 hC1 ?_ hvan1
      hprices
    · rw [he]; exact hd0
    · rw [he]; exact hC0
    · rw [he, prim0_g]; exact fun γ hγ h0 _ => hH0_van γ hγ h0

end

end Koala7000.MiddleWindow7000
