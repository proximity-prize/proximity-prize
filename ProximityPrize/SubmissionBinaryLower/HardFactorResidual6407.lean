import ProximityPrize.SubmissionBinaryLower.LargeGap6407
import ProximityPrize.SubmissionBinaryLower.HighFactor6407
import ProximityPrize.SubmissionBinaryLower.FrobeniusCase6407
import ProximityPrize.SubmissionBinaryLower.B6401PointSurplus
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HardFactorResidual
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401PointSurplus
open B6402HardFactor B6402PrimarySystem B6402MixedDegree
open B6407HybridP64 (A BadOn6407 linePow)
open B6407FrobeniusCase (linearPrice)
open B6401FactorBound (G_val wdegBiDom_coeff_le_of_wdeg wdegBiDom_ge_natDegree_mul)
open BinaryWeightedMultiplicity (slotBudget)

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The 6407 hard-linear interface used by the original factor split. -/
def HardLinear : Prop :=
  ∀ (u₀ u₁ : I → K) (q : ℕ), (q=1 ∨ q=2) → ∀ (F : ContactPoly (Polynomial K)),
    Irreducible F → contactDeriv F=0 → F.natDegree=1 → (F.coeff 1).natDegree=4 →
    (F.coeff 0).natDegree≤5 → (wdeg wY F:ℚ)/wY<28/5 → wYZ q F≤1755 →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) → (∀ z∈S,evalContact (evalZContact F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) → (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) → (S.card:ℚ)≤linearPrice q

/-- The remaining original-label bound for a low-height, low-gap family. -/
def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I → K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1755 → mixed q f.F<106*q →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,G_val f.WF f.k (Az z)<20972) →
      S.card≤q*6000000000000000000

private theorem budgets {q : ℕ} (hq : q=1 ∨ q=2) :
    q*6000000000000000000+slotBudget q≤linearPrice q ∧
      1000000000000000≤linearPrice q := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem of_remaining (remaining : RemainingLabels) : HardLinear := by
  intro u₀ u₁ q hq F irr inv sl quart ord hi seed S P Az deg van many agree bad
  classical
  let WF := wdeg wY F
  have wf1 : F.coeff 1≠0 := by
    rw [←sl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr irr.ne_zero
  have lower : 5242874≤WF := by
    have hw := wdegBiDom_coeff_le_of_wdeg (show wdeg wY F≤WF from le_rfl) 1 wf1
    have hy := wdegBiDom_ge_natDegree_mul wY (F.coeff 1) wf1
    rw [quart] at hy
    change 4*1048575≤_ at hy
    change _+1*(1048575-1)≤WF at hw
    omega
  have upper : WF<5872020 := by
    have h : (WF:ℚ)<(28/5:ℚ)*(wY:ℚ) := (div_lt_iff₀ (by decide : (0:ℚ)<wY)).mp hi
    norm_num [wY] at h
    exact_mod_cast h
  obtain ⟨fc,repr,_⟩ := (mem_kerD_iff_exists_unique_coords (wY:=wY) (W:=WF) (s:=1) (by decide) F).mp
    ⟨inv,sl.le,le_rfl⟩
  let loc (i : I) := localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc
  have nz i : loc i≠0 :=
    localShift_ne_zero (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q i) fc (repr ▸ irr.ne_zero)
  let f : Model u₀ u₁ q := {
    WF := WF
    fc := fc
    F := F
    eq := repr
    fw := rfl
    qz := seed.trans (by decide)
    slope := sl
    invariant := inv
    irreducible := irr
    lifted := B6401Main.irreducible_liftCRat_of_irred irr (by omega)
    degree := by
      intro j
      rcases j with _ | (_ | j)
      · exact ord
      · rw [quart]; decide
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree<j+2),natDegree_zero]; omega
    quartic := quart
    lower := by exact (by decide : wY-1≤5242874).trans lower
    k := fun i => exactTwOrd (loc i)
    ord := fun i => twOrdGE_exactTwOrd (nz i)
    exactOrd := fun i => exists_twCoeff_exactTwOrd (nz i) }
  have price := budgets hq
  by_cases high : 106*q≤mixed q f.F
  · have bound := BinaryHighFactor.high_factor_6407 hq f seed lower upper.le high S P Az
      deg many (fun z hz i hi => (agree z hz i).mp hi) van bad
    exact_mod_cast bound.le.trans price.2
  · let L := S.filter fun z => G_val f.WF f.k (Az z)<20972
    let U := S.filter fun z => 20972≤G_val f.WF f.k (Az z)
    have passL {z : K} (hz : z∈L) : z∈S := (Finset.mem_filter.mp hz).1
    have passU {z : K} (hz : z∈U) : z∈S := (Finset.mem_filter.mp hz).1
    have low := remaining hq f lower upper seed (lt_of_not_ge high) L P Az
      (fun z hz => deg z (passL hz)) (fun z hz => van z (passL hz)) (fun z hz => many z (passL hz))
      (fun z hz => agree z (passL hz)) (fun z hz => bad z (passL hz)) (fun z hz => (Finset.mem_filter.mp hz).2)
    have cl : (5242874:ℚ)/1048575≤(f.WF:ℚ)/wY := by
      change (5242874:ℚ)/1048575≤(WF:ℚ)/1048575
      exact div_le_div_of_nonneg_right (by exact_mod_cast lower) (by decide)
    have cu : (f.WF:ℚ)/wY≤28/5 := hi.le
    have large := BinaryLargeGap.large_gap_6407 hq f seed cl cu U P Az
      (fun z hz => deg z (passU hz)) (fun z hz => many z (passU hz)) (fun z hz => agree z (passU hz))
      (fun z hz => van z (passU hz)) (fun z hz => bad z (passU hz)) (fun z hz => (Finset.mem_filter.mp hz).2)
    have sub : S⊆L∪U := by
      intro z hz
      rcases lt_or_ge (G_val f.WF f.k (Az z)) 20972 with h | h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hz,h⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hz,h⟩))
    have all := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add low large).trans price.1))
    exact_mod_cast all

end ProximityPrize.SubmissionBinaryLower.B6407HardFactorResidual
