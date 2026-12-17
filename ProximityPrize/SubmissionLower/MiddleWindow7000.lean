import ProximityPrize.SubmissionLower.MiddleWindow7000W0
import ProximityPrize.SubmissionLower.MiddleWindow7000W1
import ProximityPrize.SubmissionLower.MiddleWindow7000W2
import ProximityPrize.SubmissionLower.MiddleWindow7000W3
import ProximityPrize.SubmissionLower.MiddleWindow7000W4
import ProximityPrize.SubmissionLower.MiddleWindow7000W5
import ProximityPrize.SubmissionLower.MiddleWindow7000W6
import ProximityPrize.SubmissionLower.MiddleWindow7000W7
import ProximityPrize.SubmissionLower.MiddleWindow7000W8
import ProximityPrize.SubmissionLower.MiddleWindow7000W9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleWindow7000

open Koala7000.Protocol
open Koala7000.MiddleBanks (WindowCert MiddleBanksData middle_banks_7000 win win0 win1 win2 win3 win4 win5 win6 win7 win8 win9)
open Koala7000.Bezout3Cap
open Koala7000.StaticDiff (IsZFree zCoeff T7000 b7000 hasCap3_mono)
open Koala7000.StaticSurface
open Koala7000.FloorBeforeFrob
open Koala7000.Cascade26A
open Koala7000.IsolatedJet22J
open Koala7000.Closing
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)

noncomputable section

private theorem cover_window (i : Fin 10) (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) ((win i).h1.D, (win i).h1.t, (win i).h1.u)) :
    CoverAt (win i) S H := by
  fin_cases i
  · exact cover_win0 S H hs hm hc
  · exact cover_win1 S H hs hm hc
  · exact cover_win2 S H hs hm hc
  · exact cover_win3 S H hs hm hc
  · exact cover_win4 S H hs hm hc
  · exact cover_win5 S H hs hm hc
  · exact cover_win6 S H hs hm hc
  · exact cover_win7 S H hs hm hc
  · exact cover_win8 S H hs hm hc
  · exact cover_win9 S H hs hm hc

private lemma leClass3_mk {c1 : Cap3} {a1 d2 t2 u2 a2 : ℕ}
    (hd : c1.1 ≤ d2) (ht : c1.2.1 ≤ t2) (hu : c1.2.2 ≤ u2) (ha : a1 ≤ a2) :
    leClass3 (c1, a1) ((d2, t2, u2), a2) :=
  ⟨⟨hd, ht, hu⟩, ha⟩

private lemma trueWeightLT_mono {R : Poly4} {k M1 M2 : ℕ}
    (h1 : TrueWeightLT R k M1) (hle : M1 ≤ M2) : TrueWeightLT R k M2 := by
  rcases h1 with ⟨R0, c, hc, hR, hwt⟩
  exact ⟨R0, c, hc, hR, fun m hm => lt_of_lt_of_le (hwt m hm) hle⟩

private lemma hasseDeriv_C_mul_poly5 (r : ℕ) (S : Poly4) (H : Poly5) :
    Polynomial.hasseDeriv r (Polynomial.C S * H) = Polynomial.C S * Polynomial.hasseDeriv r H := by
  rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, map_smul]

private lemma specFrob_C_mul (S : Poly4) (H : Poly5) :
    specFrob (Polynomial.C S * H) = S * specFrob H := by
  rw [map_mul]
  congr 1
  simp [specFrob]

/-- Off the zero locus of the stripped static content `S_stat`, mixed Hasse vanishing of `H`
transfers verbatim to the static-free quotient `H'`. -/
private lemma stripped_hasse_vanishing {u del} (M : P1.ModelAt 34571 u del) {Γ : Finset K}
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

private lemma apply_box_cert {u del} (M : P1.ModelAt 34571 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1609 ≤ M.overhead) (hhi : M.overhead ≤ 3375)
    (h22J : IsolatedJet22JSpec) (banks : MiddleBanksData M F)
    {C0 C1 C0_stat C1_stat : Cap3} {B0 g0 B1 g1 : ℕ} {selfCascade : Bool}
    {S0_stat S1_stat : Poly4} {H0' H1' : Poly5}
    (hcert : boxCertOK (win banks.wIdx) C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade = true)
    (hS0_ne : S0_stat ≠ 0) (hS0_Z : IsZFree S0_stat) (hS0_cap : HasCap3 (C0_stat, 0) S0_stat)
    (hS0_wt : TrueWeightLT S0_stat (b7000 + M.overhead.toNat) p7000)
    (hS1_ne : S1_stat ≠ 0) (hS1_Z : IsZFree S1_stat) (hS1_cap : HasCap3 (C1_stat, 0) S1_stat)
    (hS1_wt : TrueWeightLT S1_stat (b7000 + M.overhead.toNat) p7000)
    (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap3 (C0, B0) (H0'.coeff j))
    (hH1'_deg : H1'.natDegree ≤ B1) (hH1'_cap : ∀ j, HasCap3 (C1, B1) (H1'.coeff j))
    (hH0_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S0_stat ≠ 0 →
      ∀ r0 ≤ g0, ∀ r1 ≤ g0, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hH1_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S1_stat ≠ 0 →
      ∀ r0 ≤ g1, ∀ r1 ≤ g1, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0)
    (hself : selfCascade = true → S0_stat = S1_stat) :
    Γ.card ≤ midBudget7000 := by
  unfold boxCertOK at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨_, _⟩, hguards⟩, hbud⟩
  exact (cascade_ladder_bound M F hlo hhi h22J banks
    hS0_ne hS0_Z hS0_cap hS0_wt hS1_ne hS1_Z hS1_cap hS1_wt
    hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap
    hH0_van hH1_van hself hguards).trans hbud

/-- **Middle-Band Closure Theorem (`middle_window_3215`):**
Assuming `IsolatedJet22JSpec`, every anchored KoalaBear `70.12`-bit family with pole
overhead `1609 ≤ M.overhead ≤ 3375` has cardinality at most `midBudget7000`. -/
theorem middle_window_3215 (h22J : IsolatedJet22JSpec) : MiddleWindow3215 := by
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
  have hW_eq : win banks.wIdx = W := rfl
  rw [hW_eq] at hcap0_le hcap1_le hH0'_deg hH0'_cap0 hH1'_deg hH1'_cap0 hS0_wt0 hS1_wt0 hH0_van hH1_van
  have hS0_le : leCap3 (exactCap3 S0_stat) (W.h0.D, W.h0.t, W.h0.u) :=
    ⟨by have := hcap0_le.1; dsimp [addCap3] at this ⊢; omega,
     by have := hcap0_le.2.1; dsimp [addCap3] at this ⊢; omega,
     by have := hcap0_le.2.2; dsimp [addCap3] at this ⊢; omega⟩
  have hH0'_le : leCap3 (cap3OfPoly5 H0') (W.h0.D, W.h0.t, W.h0.u) :=
    ⟨by have := hcap0_le.1; dsimp [addCap3] at this ⊢; omega,
     by have := hcap0_le.2.1; dsimp [addCap3] at this ⊢; omega,
     by have := hcap0_le.2.2; dsimp [addCap3] at this ⊢; omega⟩
  have hS0_cap_full : HasCap3 ((W.h0.D, W.h0.t, W.h0.u), 0) S0_stat :=
    hasCap3_mono (hasCap3_exactCap3 hS0_Z) ⟨hS0_le, le_rfl⟩
  have hH0'_cap_full : ∀ j, HasCap3 ((W.h0.D, W.h0.t, W.h0.u), W.h0.A) (H0'.coeff j) :=
    fun j => hasCap3_mono (hH0'_cap0 j) ⟨hH0'_le, le_rfl⟩
  -- Helper to lift `boxCertOK` weight checks to `TrueWeightLT _ _ p7000`:
  have hwt_of_cert : ∀ {C0 C1 C0_stat C1_stat : Cap3} {B0 g0 B1 g1 : ℕ} {selfCascade : Bool},
      boxCertOK W C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade = true →
      TrueWeightLT S0_stat (b7000 + M.overhead.toNat) p7000 ∧
      TrueWeightLT S1_stat (b7000 + M.overhead.toNat) p7000 := fun hcert => by
    unfold boxCertOK at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨⟨⟨hw0, hw1⟩, _⟩, _⟩
    have hm0 : W.h0.S * T7000 + 2 * M.overhead.toNat * (W.h0.D + W.h0.w) ≤ p7000 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 banks.hhi)) _).trans hw0
    have hm1 : W.h1.S * T7000 + 2 * M.overhead.toNat * (W.h1.D + W.h1.w) ≤ p7000 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 banks.hhi)) _).trans hw1
    exact ⟨trueWeightLT_mono hS0_wt0 hm0, trueWeightLT_mono hS1_wt0 hm1⟩
  obtain ⟨s, m, hs, hm, hbox⟩ :=
    cover_window banks.wIdx (exactCap3 S1_stat) (cap3OfPoly5 H1')
      (chamber3_exactCap3 S1_stat) (chamber3_cap3OfPoly5 H1') hcap1_le
  have hS1_cap : HasCap3 (s, 0) S1_stat :=
    hasCap3_mono (hasCap3_exactCap3 hS1_Z) ⟨hs, le_rfl⟩
  have hH1_cap : ∀ j, HasCap3 (m, W.h1.A) (H1'.coeff j) :=
    fun j => hasCap3_mono (hH1'_cap0 j) ⟨hm, le_rfl⟩
  rcases hbox with hbox | hbox
  · have ⟨hw0, hw1⟩ := hwt_of_cert hbox
    exact apply_box_cert M hFam hlo hhi h22J banks hbox
      hS0_ne hS0_Z hS0_cap_full hw0
      hS1_ne hS1_Z hS1_cap hw1
      hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap_full
      hH1'_deg hH1_cap hH0_van hH1_van (fun h => by cases h)
  · have hw1 := (hwt_of_cert hbox).2
    exact apply_box_cert M hFam hlo hhi h22J banks hbox
      hS1_ne hS1_Z hS1_cap hw1
      hS1_ne hS1_Z hS1_cap hw1
      hH1'_ne hH1'_ne hH1'_prim hH1'_prim hH1'_deg hH1_cap
      hH1'_deg hH1_cap hH1_van hH1_van (fun _ => rfl)

end

end Koala7000.MiddleWindow7000
