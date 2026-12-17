import ProximityPrize.SubmissionLower.Cascade26A
import ProximityPrize.SubmissionLower.MasterBridge7000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

/-!
# Middle Window Assembly (`[1641, 3215]`) for KoalaBear `70.00` Bits

Instantiates `MiddleBanks7000.middle_banks_7000` across the six middle windows
`win0`..`win5` covering every overhead `1641 ≤ M.overhead ≤ 3215`, strips static
content from the two-pole donors `(H0, H1)` via `FloorBeforeFrob7000.stripStaticContent5`,
splits `win5` into four exhaustive boxes on `exactCap3 S1_stat` (with self-cascade in
Box 4), verifies all 9 certificate boxes in the Lean kernel (`decide +kernel`), and
exports `middle_window_3215 : IsolatedJet22JSpec → MiddleWindow3215`.
-/

namespace Koala7000.MiddleWindow7000

open Koala7000.Protocol
open Koala7000.MiddleBanks (WindowCert MiddleBanksData middle_banks_7000 win win0 win1 win2 win3 win4 win5)
open Koala7000.Bezout3Cap
open Koala7000.StaticDiff (IsZFree zCoeff T7000 b7000 hasCap3_mono)
open Koala7000.StaticSurface
open Koala7000.FloorBeforeFrob
open Koala7000.Cascade26A
open Koala7000.IsolatedJet22J
open Koala7000.Closing
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)

noncomputable section

abbrev K := K1.K
abbrev L := K1_14.L

/-- Pure-`Nat` verifier for one certificate box: checks static-weight bounds `< p7000`,
all 10-stage ladder guards (`ladderGuardsBool`), and `ladderBoundNat ≤ midBudget7000`. -/
def boxCertOK (W : WindowCert) (C0 C1 C0_stat C1_stat : Cap3)
    (B0 g0 B1 g1 : ℕ) (selfCascade : Bool) : Bool :=
  decide (W.h0.S * T7000 + 2 * W.hi * (W.h0.D + W.h0.w) ≤ p7000) &&
  decide (W.h1.S * T7000 + 2 * W.hi * (W.h1.D + W.h1.w) ≤ p7000) &&
  ladderGuardsBool W.hi W.ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 &&
  decide (ladderBoundNat (b7000 + W.hi) W.ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade ≤ midBudget7000)

/-- Standard (non-split) window certificate for `win0`..`win4`. -/
def stdWinCertOK (W : WindowCert) : Bool :=
  let C0 : Cap3 := (W.h0.D, W.h0.t, W.h0.u)
  let C1 : Cap3 := (W.h1.D, W.h1.t, W.h1.u)
  boxCertOK W C0 C1 C0 C1 W.h0.A W.h0.g W.h1.A W.h1.g false

private theorem cert_win0_ok : stdWinCertOK win0 = true := by decide +kernel
private theorem cert_win1_ok : stdWinCertOK win1 = true := by decide +kernel
private theorem cert_win2_ok : stdWinCertOK win2 = true := by decide +kernel
private theorem cert_win3_ok : stdWinCertOK win3 = true := by decide +kernel
private theorem cert_win4_ok : stdWinCertOK win4 = true := by decide +kernel

private theorem cert_win5_box1_ok :
    boxCertOK win5 (49, 14, 6) (125, 38, 16) (49, 14, 6) (125, 38, 10) 62 1 139 13 false = true := by
  decide +kernel

private theorem cert_win5_box2_ok :
    boxCertOK win5 (49, 14, 6) (125, 38, 5) (49, 14, 6) (125, 29, 16) 62 1 139 13 false = true := by
  decide +kernel

private theorem cert_win5_box3_ok :
    boxCertOK win5 (49, 14, 6) (125, 8, 5) (49, 14, 6) (90, 38, 16) 62 1 139 13 false = true := by
  decide +kernel

private theorem cert_win5_box4_ok :
    boxCertOK win5 (34, 8, 5) (34, 8, 5) (125, 38, 16) (125, 38, 16) 139 13 139 13 true = true := by
  decide +kernel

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
private lemma stripped_hasse_vanishing {u del} (M : P1.ModelAt 34339 u del) {Γ : Finset K}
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

private lemma apply_box_cert {u del} (M : P1.ModelAt 34339 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1641 ≤ M.overhead) (hhi : M.overhead ≤ 3215)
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
Assuming `IsolatedJet22JSpec`, every anchored KoalaBear `70.00`-bit family with pole
overhead `1641 ≤ M.overhead ≤ 3215` has cardinality at most `midBudget7000 = 274,709,100,369,626,732`. -/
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
  have hS1_le : leCap3 (exactCap3 S1_stat) (W.h1.D, W.h1.t, W.h1.u) :=
    ⟨by have := hcap1_le.1; dsimp [addCap3] at this ⊢; omega,
     by have := hcap1_le.2.1; dsimp [addCap3] at this ⊢; omega,
     by have := hcap1_le.2.2; dsimp [addCap3] at this ⊢; omega⟩
  have hH1'_le : leCap3 (cap3OfPoly5 H1') (W.h1.D, W.h1.t, W.h1.u) :=
    ⟨by have := hcap1_le.1; dsimp [addCap3] at this ⊢; omega,
     by have := hcap1_le.2.1; dsimp [addCap3] at this ⊢; omega,
     by have := hcap1_le.2.2; dsimp [addCap3] at this ⊢; omega⟩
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
  -- Helper for standard (non-split) windows `win0`..`win4`:
  have hstd : stdWinCertOK W = true → Γ.card ≤ midBudget7000 := fun hcert => by
    have ⟨hS0_wt, hS1_wt⟩ := hwt_of_cert hcert
    exact apply_box_cert M hFam hlo hhi h22J banks hcert
      hS0_ne hS0_Z hS0_cap_full hS0_wt
      hS1_ne hS1_Z (hasCap3_mono (hasCap3_exactCap3 hS1_Z) ⟨hS1_le, le_rfl⟩) hS1_wt
      hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap_full
      hH1'_deg (fun j => hasCap3_mono (hH1'_cap0 j) ⟨hH1'_le, le_rfl⟩)
      hH0_van hH1_van (fun h => by cases h)
  -- Dispatch by active window `banks.wIdx : Fin 6`:
  have hwIdx_cases : banks.wIdx = 0 ∨ banks.wIdx = 1 ∨ banks.wIdx = 2 ∨
      banks.wIdx = 3 ∨ banks.wIdx = 4 ∨ banks.wIdx = 5 := by
    generalize banks.wIdx = idx
    fin_cases idx <;> simp
  rcases hwIdx_cases with h0 | h1 | h2 | h3 | h4 | h5
  · exact hstd (by dsimp only [W]; rw [h0]; exact cert_win0_ok)
  · exact hstd (by dsimp only [W]; rw [h1]; exact cert_win1_ok)
  · exact hstd (by dsimp only [W]; rw [h2]; exact cert_win2_ok)
  · exact hstd (by dsimp only [W]; rw [h3]; exact cert_win3_ok)
  · exact hstd (by dsimp only [W]; rw [h4]; exact cert_win4_ok)
  · -- Window 5 (`[3051, 3215]`): 4 exhaustive boxes on `exactCap3 S1_stat = (sd, st, su)`!
    have hW5 : W = win5 := by dsimp only [W]; rw [h5]; rfl
    have hcert1 : boxCertOK W (49, 14, 6) (125, 38, 16) (49, 14, 6) (125, 38, 10) 62 1 139 13 false = true :=
      hW5 ▸ cert_win5_box1_ok
    have hcert2 : boxCertOK W (49, 14, 6) (125, 38, 5) (49, 14, 6) (125, 29, 16) 62 1 139 13 false = true :=
      hW5 ▸ cert_win5_box2_ok
    have hcert3 : boxCertOK W (49, 14, 6) (125, 8, 5) (49, 14, 6) (90, 38, 16) 62 1 139 13 false = true :=
      hW5 ▸ cert_win5_box3_ok
    have hcert4 : boxCertOK W (34, 8, 5) (34, 8, 5) (125, 38, 16) (125, 38, 16) 139 13 139 13 true = true :=
      hW5 ▸ cert_win5_box4_ok
    have ⟨hS0_wt, hS1_wt⟩ := hwt_of_cert hcert1
    have h0D : W.h0.D = 49 := by rw [hW5]; rfl
    have h0t : W.h0.t = 14 := by rw [hW5]; rfl
    have h0u : W.h0.u = 6 := by rw [hW5]; rfl
    have h0A : W.h0.A = 62 := by rw [hW5]; rfl
    have h0g : W.h0.g = 1 := by rw [hW5]; rfl
    have h1D : W.h1.D = 125 := by rw [hW5]; rfl
    have h1t : W.h1.t = 38 := by rw [hW5]; rfl
    have h1u : W.h1.u = 16 := by rw [hW5]; rfl
    have h1A : W.h1.A = 139 := by rw [hW5]; rfl
    have h1g : W.h1.g = 13 := by rw [hW5]; rfl
    have hS0_cap5 : HasCap3 ((49, 14, 6), 0) S0_stat := by simpa [h0D, h0t, h0u] using hS0_cap_full
    have hH0'_deg5 : H0'.natDegree ≤ 62 := by simpa [h0A] using hH0'_deg
    have hH0'_cap5 : ∀ j, HasCap3 ((49, 14, 6), 62) (H0'.coeff j) := by
      simpa [h0D, h0t, h0u, h0A] using hH0'_cap_full
    have hH0_van5 : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M hFam γ) S0_stat ≠ 0 →
        ∀ r0 ≤ 1, ∀ r1 ≤ 1, MvPolynomial.eval (jetPoint M hFam γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0 := by
      simpa [h0g] using hH0_van
    have hH1'_deg5 : H1'.natDegree ≤ 139 := by simpa [h1A] using hH1'_deg
    have hH1_van5 : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M hFam γ) S1_stat ≠ 0 →
        ∀ r0 ≤ 13, ∀ r1 ≤ 13, MvPolynomial.eval (jetPoint M hFam γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0 := by
      simpa [h1g] using hH1_van
    have hcap1_d : (exactCap3 S1_stat).1 + (cap3OfPoly5 H1').1 ≤ 125 := by
      simpa [addCap3, h1D] using hcap1_le.1
    have hcap1_t : (exactCap3 S1_stat).2.1 + (cap3OfPoly5 H1').2.1 ≤ 38 := by
      simpa [addCap3, h1t] using hcap1_le.2.1
    have hcap1_u : (exactCap3 S1_stat).2.2 + (cap3OfPoly5 H1').2.2 ≤ 16 := by
      simpa [addCap3, h1u] using hcap1_le.2.2
    have hH1'_cap5 : ∀ j, HasCap3 (cap3OfPoly5 H1', 139) (H1'.coeff j) :=
      fun j => by simpa [h1A] using hH1'_cap0 j
    by_cases hsu : (exactCap3 S1_stat).2.2 ≤ 10
    · -- Box 1: `su ≤ 10`
      exact apply_box_cert M hFam hlo hhi h22J banks hcert1
        hS0_ne hS0_Z hS0_cap5 hS0_wt
        hS1_ne hS1_Z (hasCap3_mono (hasCap3_exactCap3 hS1_Z) (leClass3_mk (by omega) (by omega) hsu le_rfl)) hS1_wt
        hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg5 hH0'_cap5
        hH1'_deg5 (fun j => hasCap3_mono (hH1'_cap5 j) (leClass3_mk (by omega) (by omega) (by omega) le_rfl))
        hH0_van5 hH1_van5 (fun h => by cases h)
    · by_cases hst : (exactCap3 S1_stat).2.1 ≤ 29
      · -- Box 2: `su ≥ 11, st ≤ 29`
        exact apply_box_cert M hFam hlo hhi h22J banks hcert2
          hS0_ne hS0_Z hS0_cap5 hS0_wt
          hS1_ne hS1_Z (hasCap3_mono (hasCap3_exactCap3 hS1_Z) (leClass3_mk (by omega) hst (by omega) le_rfl)) hS1_wt
          hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg5 hH0'_cap5
          hH1'_deg5 (fun j => hasCap3_mono (hH1'_cap5 j) (leClass3_mk (by omega) (by omega) (by omega) le_rfl))
          hH0_van5 hH1_van5 (fun h => by cases h)
      · by_cases hsd : (exactCap3 S1_stat).1 ≤ 90
        · -- Box 3: `su ≥ 11, st ≥ 30, sd ≤ 90`
          exact apply_box_cert M hFam hlo hhi h22J banks hcert3
            hS0_ne hS0_Z hS0_cap5 hS0_wt
            hS1_ne hS1_Z (hasCap3_mono (hasCap3_exactCap3 hS1_Z) (leClass3_mk hsd (by omega) (by omega) le_rfl)) hS1_wt
            hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg5 hH0'_cap5
            hH1'_deg5 (fun j => hasCap3_mono (hH1'_cap5 j) (leClass3_mk (by omega) (by omega) (by omega) le_rfl))
            hH0_van5 hH1_van5 (fun h => by cases h)
        · -- Box 4: `su ≥ 11, st ≥ 30, sd ≥ 91` (self-cascade on `H1'`)
          have hS1_cap4 : HasCap3 ((125, 38, 16), 0) S1_stat :=
            hasCap3_mono (hasCap3_exactCap3 hS1_Z) (leClass3_mk (by omega) (by omega) (by omega) le_rfl)
          have hH1'_cap4 : ∀ j, HasCap3 ((34, 8, 5), 139) (H1'.coeff j) :=
            fun j => hasCap3_mono (hH1'_cap5 j) (leClass3_mk (by omega) (by omega) (by omega) le_rfl)
          exact apply_box_cert M hFam hlo hhi h22J banks hcert4
            hS1_ne hS1_Z hS1_cap4 hS1_wt
            hS1_ne hS1_Z hS1_cap4 hS1_wt
            hH1'_ne hH1'_ne hH1'_prim hH1'_prim hH1'_deg5 hH1'_cap4
            hH1'_deg5 hH1'_cap4
            hH1_van5 hH1_van5 (fun _ => rfl)

end

end Koala7000.MiddleWindow7000
