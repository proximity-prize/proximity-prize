import ProximityPrize.SubmissionLower.Close7039
import ProximityPrize.SubmissionLower.ScopedMount7045
import ProximityPrize.SubmissionLower.MasterBridge7000
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleWindow7000

open Koala7000.Protocol
open Koala7000.MiddleBanks (WindowCert MiddleBanksData)
open Koala7014.Bezout4Cap (Cap4 Chamber4 addCap4 leCap4 cap4OfRow HasCap4 hasCap4_mono)
open Koala7000.StaticDiff (IsZFree zCoeff T7000 b7000)
open Koala7000.StaticSurface (TrueWeightLT exactCap4 hasCap4_exactCap4 chamber4_exactCap4)
open Koala7000.FloorBeforeFrob (Poly5 hasseZ5 sourceToPoly5 specFrob stripStaticContent5
  cap4OfPoly5 chamber4_cap4OfPoly5 hasseZ5_C_mul_of_isZFree sourceToPoly5_hasseZ sourceToPoly5_hasseV aeval_jetPoint_specFrob)
open Koala7000.Cascade26A (ScopedBudget39 ScopedCompletion7045 scoped_cascade_with_completion
  scoped_completion_of_budget sizeOK wt2_mono)
open Koala7000.IsolatedJet22J (p7000 Poly4 jetPoint)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.ReverseCheck (rowClass4)
open Koala7014.ReverseCheck
open Koala7000.Closing (MiddleWindow3215 midBudget7000)
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)

noncomputable section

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

private lemma stripped_hasse_vanishing {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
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

private lemma separate {a b c : Cap4} (h : leCap4 (addCap4 a b) c) :
    leCap4 a c ∧ leCap4 b c := by
  unfold leCap4 addCap4 at *
  dsimp only at *
  omega

theorem scoped_middle_with_completion (h22J : IsolatedJet22JSpec7014) {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (hFam : P1.FamilyAt T7000 M Γ) (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (W : WindowCert) (banks : MiddleBanksData M hFam W)
    (sizes : sizeOK W) (hrow : W.ones 4 = W.ones 5) (hcommon : common (xPlan W))
    (hA0 : W.h0.A ≤ 25000) (finish : ScopedCompletion7045 hFam W banks.P1) : Γ.card ≤ midBudget7000 := by
  have hk2 : 2 ≤ b7000 + M.overhead.toNat := by unfold b7000; omega
  obtain ⟨S0_stat, H0', hS0_ne, hS0_Z, hH0'_ne, hfac0, hH0'_prim, hcap0_le, hH0'_deg, hH0'_cap0, hS0_wt0⟩ :=
    stripStaticContent5 hk2 banks.H0_ne banks.H0_amb
  have hH0_van := stripped_hasse_vanishing M hFam hS0_Z hfac0 banks.H0_zero
  have hS0_wt : TrueWeightLT S0_stat (b7000 + M.overhead.toNat) p7000 :=
    trueWeightLT_mono hS0_wt0 ((wt2_mono W.h0 banks.hhi).trans sizes.1)
  obtain ⟨hs,hm⟩ := separate hcap0_le
  have hS0_cap : HasCap4 S0_stat ((rowClass4 W.h0).1, 0) :=
    hasCap4_mono (c1 := (exactCap4 S0_stat, 0)) ⟨hs, le_rfl⟩ (hasCap4_exactCap4 hS0_Z)
  have hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (rowClass4 W.h0) :=
    fun j => hasCap4_mono (c1 := (cap4OfPoly5 H0', W.h0.A)) ⟨hm, le_rfl⟩ (hH0'_cap0 j)
  exact scoped_cascade_with_completion M hFam hlo hhi h22J W
    banks.hlo banks.hhi banks.Dpole banks.hres banks.P1 banks.P1_ne banks.P1_amb banks.P1_zero
    banks.tests
    hS0_ne hS0_Z hS0_cap hS0_wt hH0'_ne hH0'_prim hH0'_deg hH0'_cap
    hH0_van sizes hrow hcommon hA0 finish

theorem scoped_middle_from_banks (h22J : IsolatedJet22JSpec7014) {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (hFam : P1.FamilyAt T7000 M Γ) (cov : Koala7000.Cascade26A.Coverage44 M.overhead.toNat)
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439) (W : WindowCert)
    (banks : MiddleBanksData M hFam W) (b : ScopedBudget39 W) : Γ.card ≤ midBudget7000 :=
  scoped_middle_with_completion h22J M hFam hlo hhi W banks b.sizes b.copy b.init b.hA
    (scoped_completion_of_budget M hFam cov hlo hhi W banks.hlo banks.hhi banks.Dpole banks.hres
      banks.P1 banks.P1_ne banks.P1_amb b)

end
end Koala7000.MiddleWindow7000
