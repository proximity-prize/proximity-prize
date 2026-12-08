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
open BinaryLargeGap (band1Budget band2Budget)

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The 6408 hard-linear interface used by the original factor split. -/
def HardLinear : Prop :=
  ∀ (u₀ u₁ : I → K) (q : ℕ), (q=1 ∨ q=2) → ∀ (F : ContactPoly (Polynomial K)),
    Irreducible F → contactDeriv F=0 → F.natDegree=1 → (F.coeff 1).natDegree=4 →
    (F.coeff 0).natDegree≤5 → (wdeg wY F:ℚ)/wY<28/5 → wYZ q F≤1902 →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) → (∀ z∈S,evalContact (evalZContact F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) → (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) → (S.card:ℚ)≤linearPrice q

/-- The remaining original-label bound for a low-height, low-gap family. -/
def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I → K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1902 → mixed q f.F<106*q →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,G_val f.WF f.k (Az z)<20972) →
      S.card≤q*6000000000000000000

/-- The band1b complement (WF > 5512000, 5*(n0+n1) < 2*N, G <= 26999) handled by
H16Total P64 + GradedTail above the label alphabet layer. -/
def Band1bLabels : Prop :=
  ∀ {u₀ u₁ : I → K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5512000<f.WF → f.WF<5872020 → wYZ q f.F≤1902 → mixed q f.F<106*q →
    5*(B6402OrderProfile.count f.k 0+B6402OrderProfile.count f.k 1)<2*2097152 →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,20972≤G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z)≤26999) →
      S.card≤band1Budget q

private theorem budgets {q : ℕ} (hq : q=1 ∨ q=2) :
    q*6000000000000000000+band1Budget q+band2Budget q≤linearPrice q ∧
      5100000000000000000*q+band2Budget q≤linearPrice q ∧
      q*6000000000000000000≤linearPrice q ∧
      2000000000000000≤linearPrice q := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem wYZ_le_mixed (q : ℕ) (F : ContactPoly (Polynomial K)) : wYZ q F≤mixed q F := by
  rw [wYZ_le_iff]
  intro j a b hne
  have h := (mixed_le_iff q (mixed q F) F).mp le_rfl j a b hne
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.le_add_right a j)) _).trans h

theorem of_remaining (remaining : RemainingLabels) (band1b : Band1bLabels) : HardLinear := by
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
  have degF : ∀ j, (F.coeff j).natDegree≤5 := by
    intro j
    rcases j with _ | (_ | j)
    · exact ord
    · rw [quart]; decide
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree<j+2),natDegree_zero]; omega
  have price := budgets hq
  by_cases high : 106*q≤mixed q F
  · have bound := BinaryHighFactor.high_factor_6408_raw hq WF fc F repr rfl sl inv irr
      (B6401Main.irreducible_liftCRat_of_irred irr (by omega)) degF
      (fun i => exactTwOrd (loc i)) (fun i => twOrdGE_exactTwOrd (nz i))
      (fun i => exists_twCoeff_exactTwOrd (nz i))
      seed lower upper.le high S P Az deg many (fun z hz i hi => (agree z hz i).mp hi) van bad
    exact_mod_cast bound.le.trans price.2.2.2
  · have qz_le : wYZ q F≤1811 := by
      have hm := wYZ_le_mixed q F
      rcases hq with rfl | rfl <;> omega
    let f : Model u₀ u₁ q := {
      WF := WF
      fc := fc
      F := F
      eq := repr
      fw := rfl
      qz := qz_le
      slope := sl
      invariant := inv
      irreducible := irr
      lifted := B6401Main.irreducible_liftCRat_of_irred irr (by omega)
      degree := degF
      quartic := quart
      lower := by exact (by decide : wY-1≤5242874).trans lower
      k := fun i => exactTwOrd (loc i)
      ord := fun i => twOrdGE_exactTwOrd (nz i)
      exactOrd := fun i => exists_twCoeff_exactTwOrd (nz i) }
    let L := S.filter fun z => G_val f.WF f.k (Az z)<20972
    let U1 := S.filter fun z => 20972≤G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z)≤26999
    let U2 := S.filter fun z => 27000≤G_val f.WF f.k (Az z)
    have passL {z : K} (hz : z∈L) : z∈S := (Finset.mem_filter.mp hz).1
    have passU1 {z : K} (hz : z∈U1) : z∈S := (Finset.mem_filter.mp hz).1
    have passU2 {z : K} (hz : z∈U2) : z∈S := (Finset.mem_filter.mp hz).1
    have cl : (5242874:ℚ)/1048575≤(f.WF:ℚ)/wY := by
      change (5242874:ℚ)/1048575≤(WF:ℚ)/1048575
      exact div_le_div_of_nonneg_right (by exact_mod_cast lower) (by decide)
    have cu : (f.WF:ℚ)/wY≤28/5 := hi.le
    have large2 := BinaryLargeGap.large_gap_band2_6407 hq f seed cl cu U2 P Az
      (fun z hz => deg z (passU2 hz)) (fun z hz => many z (passU2 hz))
      (fun z hz => agree z (passU2 hz)) (fun z hz => van z (passU2 hz))
      (fun z hz => bad z (passU2 hz)) (fun z hz => (Finset.mem_filter.mp hz).2)
    have hsplit : S⊆L∪(U1∪U2) := by
      intro z hz
      by_cases h1 : G_val f.WF f.k (Az z)<20972
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h1⟩)
      · by_cases h2 : G_val f.WF f.k (Az z)≤26999
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,by omega,h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,by omega⟩))
    by_cases hWF : f.WF≤5512000
    · have low := remaining hq f lower upper seed (lt_of_not_ge high) L P Az
        (fun z hz => deg z (passL hz)) (fun z hz => van z (passL hz)) (fun z hz => many z (passL hz))
        (fun z hz => agree z (passL hz)) (fun z hz => bad z (passL hz)) (fun z hz => (Finset.mem_filter.mp hz).2)
      have cu1a : (f.WF:ℚ)/wY≤5512000/1048575 := by
        change (WF:ℚ)/1048575≤5512000/1048575
        exact div_le_div_of_nonneg_right (by exact_mod_cast hWF) (by decide)
      have large1 := BinaryLargeGap.large_gap_band1a_6407 hq f seed cl cu1a U1 P Az
        (fun z hz => deg z (passU1 hz)) (fun z hz => many z (passU1 hz))
        (fun z hz => agree z (passU1 hz)) (fun z hz => van z (passU1 hz))
        (fun z hz => bad z (passU1 hz))
        (fun z hz => (Finset.mem_filter.mp hz).2.1) (fun z hz => (Finset.mem_filter.mp hz).2.2)
      have all : S.card≤linearPrice q := by
        have h1 := (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add low ((Finset.card_union_le _ _).trans (Nat.add_le_add large1 large2))))
        have h2 := price.1
        omega
      exact_mod_cast all
    · by_cases hd : 2*2097152≤5*(B6402OrderProfile.count f.k 0+B6402OrderProfile.count f.k 1)
      · have low := remaining hq f lower upper seed (lt_of_not_ge high) L P Az
          (fun z hz => deg z (passL hz)) (fun z hz => van z (passL hz)) (fun z hz => many z (passL hz))
          (fun z hz => agree z (passL hz)) (fun z hz => bad z (passL hz)) (fun z hz => (Finset.mem_filter.mp hz).2)
        have cl1b : (5512000:ℚ)/1048575≤(f.WF:ℚ)/wY := by
          change (5512000:ℚ)/1048575≤(WF:ℚ)/1048575
          exact div_le_div_of_nonneg_right (by exact_mod_cast (show 5512000≤f.WF by omega)) (by decide)
        have large1 := BinaryLargeGap.large_gap_band1b_6407 hq f seed cl1b cu hd U1 P Az
          (fun z hz => deg z (passU1 hz)) (fun z hz => many z (passU1 hz))
          (fun z hz => agree z (passU1 hz)) (fun z hz => van z (passU1 hz))
          (fun z hz => bad z (passU1 hz))
          (fun z hz => (Finset.mem_filter.mp hz).2.1) (fun z hz => (Finset.mem_filter.mp hz).2.2)
        have all : S.card≤linearPrice q := by
          have h1 := (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add low ((Finset.card_union_le _ _).trans (Nat.add_le_add large1 large2))))
          have h2 := price.1
          omega
        exact_mod_cast all
      · -- Band 1b complement: WF > 5512000 and 5*(n0+n1) < 2*N -> U1 handled by band1b (<= band1Budget q)!
        have low := remaining hq f lower upper seed (lt_of_not_ge high) L P Az
          (fun z hz => deg z (passL hz)) (fun z hz => van z (passL hz)) (fun z hz => many z (passL hz))
          (fun z hz => agree z (passL hz)) (fun z hz => bad z (passL hz)) (fun z hz => (Finset.mem_filter.mp hz).2)
        have large1 := band1b hq f (by omega) upper seed (lt_of_not_ge high) (by omega) U1 P Az
          (fun z hz => deg z (passU1 hz)) (fun z hz => van z (passU1 hz))
          (fun z hz => many z (passU1 hz)) (fun z hz => agree z (passU1 hz))
          (fun z hz => bad z (passU1 hz)) (fun z hz => (Finset.mem_filter.mp hz).2)
        have all : S.card≤linearPrice q := by
          have h1 := (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add low ((Finset.card_union_le _ _).trans (Nat.add_le_add large1 large2))))
          have h2 := price.1
          omega
        exact_mod_cast all

end ProximityPrize.SubmissionBinaryLower.B6407HardFactorResidual
