import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.MiddleBanks7000W0
import ProximityPrize.SubmissionLower.MiddleBanks7000W1
import ProximityPrize.SubmissionLower.MiddleBanks7000W2
import ProximityPrize.SubmissionLower.MiddleBanks7000W3
import ProximityPrize.SubmissionLower.MiddleBanks7000W4
import ProximityPrize.SubmissionLower.MiddleBanks7000W5
import ProximityPrize.SubmissionLower.MiddleBanks7000W6
import ProximityPrize.SubmissionLower.MiddleBanks7000W7
import ProximityPrize.SubmissionLower.MiddleBanks7000W8
import ProximityPrize.SubmissionLower.MiddleBanks7000W9
import ProximityPrize.SubmissionLower.MiddleBanks7000W10
import ProximityPrize.SubmissionLower.MiddleBanks7000W11
import ProximityPrize.SubmissionLower.MiddleBanks7000W12
import ProximityPrize.SubmissionLower.MiddleBanks7000W13
import ProximityPrize.SubmissionLower.MiddleBanks7000W14
import ProximityPrize.SubmissionLower.MiddleBanks7000W15
import ProximityPrize.SubmissionLower.MiddleBanks7000W16
import ProximityPrize.SubmissionLower.MiddleBanks7000W17
import ProximityPrize.SubmissionLower.MiddleBanks7000W18
import ProximityPrize.SubmissionLower.MiddleBanks7000W19
import ProximityPrize.SubmissionLower.MiddleBanks7000W20
import ProximityPrize.SubmissionLower.MiddleBanks7000W21
import ProximityPrize.SubmissionLower.MiddleBanks7000W22
import ProximityPrize.SubmissionLower.MiddleBanks7000W23
import ProximityPrize.SubmissionLower.MiddleBanks7000W24

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.MiddleBanks

open Polynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open Koala6971.Order2 (Source2 physical2 sourceHasse2 evalAt2)
open Koala7000.TriNodeRank (TriRectAmbient triLayerCount triLayerIndex triCount triDegreeSum triIndexSum
  triLayerRank triRank triLayerFast triRankFast triRank_eq_fast)
open Koala7000.Plucker (cCount rCount uCount gradeU gradeNum gradeG pluckerU pluckerG
  triSum cCountNat rCountNat uCountNat gradeUNat gradeNumNat gradeGNat pluckerUNat pluckerGNat
  cCount_eq_nat rCount_eq_nat pluckerU_eq_nat pluckerG_eq_nat greedyFill greedyFillGo
  TriWeightedAmbient singleBlockPoleSliceSpace triWeightedAmbient_le_rect
  exists_one_pole_donor exists_two_pole_donor evalAt2_zero_of_one_pole evalAt2_zero_of_two_pole
  postgraph2 postgraph2_ne_zero)
open scoped Polynomial BigOperators

theorem win_ok (wIdx : Fin 25) : windowCheck (win wIdx) = true := by
  fin_cases wIdx
  · exact win0_ok
  · exact win1_ok
  · exact win2_ok
  · exact win3_ok
  · exact win4_ok
  · exact win5_ok
  · exact win6_ok
  · exact win7_ok
  · exact win8_ok
  · exact win9_ok
  · exact win10_ok
  · exact win11_ok
  · exact win12_ok
  · exact win13_ok
  · exact win14_ok
  · exact win15_ok
  · exact win16_ok
  · exact win17_ok
  · exact win18_ok
  · exact win19_ok
  · exact win20_ok
  · exact win21_ok
  · exact win22_ok
  · exact win23_ok
  · exact win24_ok

private lemma rowCheck_implies {lo hi l h : ℕ} {r : BankRow}
    (hok : rowCheck lo hi l r = true) (hlo : lo ≤ h) (hhi : h ≤ hi) :
    r.A < K1.p ∧
    0 < r.S * T7000 + l * h * (r.D + r.w) ∧
    r.S * T7000 + l * h * (r.D + r.w) < K1.p ∧
    0 < ((r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
          ((b7000 + h : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
          triIndexSum r.D r.w r.t r.u - (Fintype.card I : ℤ) * triRank r.S r.D r.w r.t r.u) +
        (l : ℤ) * (h : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
          pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)) := by
  unfold rowCheck at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hD, hfuel⟩, hA⟩, hWlo⟩, hWhi⟩, hSloN⟩, hShiN⟩
  have hstats := triStatsFast_eq r.D r.w r.t r.u
  have hrank := triRankFastB_eq r.S r.D r.w r.t r.u
  have hug := pluckerUGFast_eq r.D r.w r.t r.u (r.D + r.w) r.g (by omega) hfuel
  rw [hstats, hrank, hug] at hSloN hShiN
  have hSlo : 0 < ((r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
        ((b7000 + lo : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
        triIndexSum r.D r.w r.t r.u - (n7000 : ℤ) * triRank r.S r.D r.w r.t r.u) +
      (l : ℤ) * (lo : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
        pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)) := by
    have hZ : (((r.A + 1) * ((b7000 + lo) * triDegreeSum r.D r.w r.t r.u + n7000 * triRank r.S r.D r.w r.t r.u) +
        l * lo * pluckerG r.D r.w r.t r.u (r.D + r.w) r.g + 1 : ℕ) : ℤ) ≤
      (((r.A + 1) * (r.S * T7000 * triCount r.D r.w r.t r.u + triIndexSum r.D r.w r.t r.u) +
        l * lo * ((r.A + 1) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g) : ℕ) : ℤ) := by exact_mod_cast hSloN
    push_cast at hZ ⊢; linarith
  have hShi : 0 < ((r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
        ((b7000 + hi : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
        triIndexSum r.D r.w r.t r.u - (n7000 : ℤ) * triRank r.S r.D r.w r.t r.u) +
      (l : ℤ) * (hi : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
        pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)) := by
    have hZ : (((r.A + 1) * ((b7000 + hi) * triDegreeSum r.D r.w r.t r.u + n7000 * triRank r.S r.D r.w r.t r.u) +
        l * hi * pluckerG r.D r.w r.t r.u (r.D + r.w) r.g + 1 : ℕ) : ℤ) ≤
      (((r.A + 1) * (r.S * T7000 * triCount r.D r.w r.t r.u + triIndexSum r.D r.w r.t r.u) +
        l * hi * ((r.A + 1) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g) : ℕ) : ℤ) := by exact_mod_cast hShiN
    push_cast at hZ ⊢; linarith
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  have hp : K1.p = p7000 := rfl
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have hmul : l * lo * (r.D + r.w) ≤ l * h * (r.D + r.w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlo)
    omega
  · have hmul : l * h * (r.D + r.w) ≤ l * hi * (r.D + r.w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhi)
    omega
  · rw [hcard]
    -- Surplus is affine in `h`: convex combination of `lo` and `hi`!
    by_cases heq : lo = hi
    · have hh : h = lo := by omega
      rwa [hh]
    · have hspan : (0 : ℤ) < (hi : ℤ) - (lo : ℤ) := by omega
      have hcomb : ((hi : ℤ) - (lo : ℤ)) *
          ((r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
            ((b7000 + h : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
            triIndexSum r.D r.w r.t r.u - (n7000 : ℤ) * triRank r.S r.D r.w r.t r.u) +
          (l : ℤ) * (h : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
            pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)) =
          ((hi : ℤ) - (h : ℤ)) *
            ((r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
              ((b7000 + lo : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
              triIndexSum r.D r.w r.t r.u - (n7000 : ℤ) * triRank r.S r.D r.w r.t r.u) +
            (l : ℤ) * (lo : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
              pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)) +
          ((h : ℤ) - (lo : ℤ)) *
            ((r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
              ((b7000 + hi : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
              triIndexSum r.D r.w r.t r.u - (n7000 : ℤ) * triRank r.S r.D r.w r.t r.u) +
            (l : ℤ) * (hi : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
              pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)) := by
        push_cast; ring
      have h1 : (0 : ℤ) ≤ (hi : ℤ) - (h : ℤ) := by omega
      have h2 : (0 : ℤ) ≤ (h : ℤ) - (lo : ℤ) := by omega
      by_cases hhh : h = hi
      · have h2p : (0 : ℤ) < (h : ℤ) - (lo : ℤ) := by omega
        nlinarith
      · have h1p : (0 : ℤ) < (hi : ℤ) - (h : ℤ) := by omega
        nlinarith

/-! ### 3. Top-Level Middle-Band Donor Instantiation (`middle_banks_7000`) -/

noncomputable section

/-- Complete packaged middle-band donor system for a fixed anchored model/family on `[1058, 3600]`. -/
structure MiddleBanksData {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179215 M Γ) where
  wIdx : Fin 25
  hlo : (win wIdx).lo ≤ M.overhead.toNat
  hhi : M.overhead.toNat ≤ (win wIdx).hi
  Dpole : PoleData M.overhead.toNat
  Crt : CRTLift Dpole
  hnode : ∀ j i, (Dpole.block j).eval (nodeL i) ≠ 0
  hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ)
  /-- Ten 1-pole order-2 triangular donors (`g = 0..8` plus cap-tightening row `9`). -/
  P1 : Fin 10 → Source2
  P1_ne : ∀ idx, P1 idx ≠ 0
  P1_post_ne : ∀ idx, postgraph2 (P1 idx) ≠ 0
  P1_amb : ∀ idx,
    let r := (win wIdx).ones idx
    P1 idx ∈ TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
      (r.S * T7000 + M.overhead.toNat * (r.D + r.w))
  P1_phys : ∀ idx,
    let r := (win wIdx).ones idx
    P1 idx ∈ physical2 (fun i => algebraMap K L (M.word i)) r.S
  P1_pole : ∀ idx,
    let r := (win wIdx).ones idx
    P1 idx ∈ singleBlockPoleSliceSpace Crt 0 (r.D + r.w) r.g
  P1_zero : ∀ idx (γ : K), γ ∈ Γ → ∀ s ≤ ((win wIdx).ones idx).g,
    evalAt2 (sourceHasse2 0 s (P1 idx)) (M.label γ) (F.scalar γ) = 0
  /-- Cheap 2-pole isolator `H0` (`g0 = 1`). -/
  H0 : Source2
  H0_ne : H0 ≠ 0
  H0_post_ne : postgraph2 H0 ≠ 0
  H0_amb :
    let r := (win wIdx).h0
    H0 ∈ TriWeightedAmbient r.D r.w r.t r.u r.A r.A (b7000 + M.overhead.toNat)
      (r.S * T7000 + 2 * M.overhead.toNat * (r.D + r.w))
  H0_phys : H0 ∈ physical2 (fun i => algebraMap K L (M.word i)) (win wIdx).h0.S
  H0_pole0 : H0 ∈ singleBlockPoleSliceSpace Crt 0 ((win wIdx).h0.D + (win wIdx).h0.w) (win wIdx).h0.g
  H0_pole1 : H0 ∈ singleBlockPoleSliceSpace Crt 1 ((win wIdx).h0.D + (win wIdx).h0.w) (win wIdx).h0.g
  H0_zero : ∀ γ ∈ Γ, ∀ r0 ≤ (win wIdx).h0.g, ∀ r1 ≤ (win wIdx).h0.g,
    evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 H0)) (M.label γ) (F.scalar γ) = 0
  /-- High-order 2-pole detector `H1`. -/
  H1 : Source2
  H1_ne : H1 ≠ 0
  H1_post_ne : postgraph2 H1 ≠ 0
  H1_amb :
    let r := (win wIdx).h1
    H1 ∈ TriWeightedAmbient r.D r.w r.t r.u r.A r.A (b7000 + M.overhead.toNat)
      (r.S * T7000 + 2 * M.overhead.toNat * (r.D + r.w))
  H1_phys : H1 ∈ physical2 (fun i => algebraMap K L (M.word i)) (win wIdx).h1.S
  H1_pole0 : H1 ∈ singleBlockPoleSliceSpace Crt 0 ((win wIdx).h1.D + (win wIdx).h1.w) (win wIdx).h1.g
  H1_pole1 : H1 ∈ singleBlockPoleSliceSpace Crt 1 ((win wIdx).h1.D + (win wIdx).h1.w) (win wIdx).h1.g
  H1_zero : ∀ γ ∈ Γ, ∀ r0 ≤ (win wIdx).h1.g, ∀ r1 ≤ (win wIdx).h1.g,
    evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 H1)) (M.label γ) (F.scalar γ) = 0

private lemma select_window {h : ℕ} (hlo : 1058 ≤ h) (hhi : h ≤ 3600) :
    ∃ wIdx : Fin 25, (win wIdx).lo ≤ h ∧ h ≤ (win wIdx).hi := by
  by_cases h0 : h ≤ 1200
  · exact ⟨0, by dsimp [win, win0]; omega, by dsimp [win, win0]; omega⟩
  by_cases h1 : h ≤ 1275
  · exact ⟨1, by dsimp [win, win1]; omega, by dsimp [win, win1]; omega⟩
  by_cases h2 : h ≤ 1400
  · exact ⟨2, by dsimp [win, win2]; omega, by dsimp [win, win2]; omega⟩
  by_cases h3 : h ≤ 1480
  · exact ⟨3, by dsimp [win, win3]; omega, by dsimp [win, win3]; omega⟩
  by_cases h4 : h ≤ 1560
  · exact ⟨4, by dsimp [win, win4]; omega, by dsimp [win, win4]; omega⟩
  by_cases h5 : h ≤ 1660
  · exact ⟨5, by dsimp [win, win5]; omega, by dsimp [win, win5]; omega⟩
  by_cases h6 : h ≤ 1780
  · exact ⟨6, by dsimp [win, win6]; omega, by dsimp [win, win6]; omega⟩
  by_cases h7 : h ≤ 1940
  · exact ⟨7, by dsimp [win, win7]; omega, by dsimp [win, win7]; omega⟩
  by_cases h8 : h ≤ 2110
  · exact ⟨8, by dsimp [win, win8]; omega, by dsimp [win, win8]; omega⟩
  by_cases h9 : h ≤ 2280
  · exact ⟨9, by dsimp [win, win9]; omega, by dsimp [win, win9]; omega⟩
  by_cases h10 : h ≤ 2365
  · exact ⟨10, by dsimp [win, win10]; omega, by dsimp [win, win10]; omega⟩
  by_cases h11 : h ≤ 2450
  · exact ⟨11, by dsimp [win, win11]; omega, by dsimp [win, win11]; omega⟩
  by_cases h12 : h ≤ 2550
  · exact ⟨12, by dsimp [win, win12]; omega, by dsimp [win, win12]; omega⟩
  by_cases h13 : h ≤ 2700
  · exact ⟨13, by dsimp [win, win13]; omega, by dsimp [win, win13]; omega⟩
  by_cases h14 : h ≤ 2830
  · exact ⟨14, by dsimp [win, win14]; omega, by dsimp [win, win14]; omega⟩
  by_cases h15 : h ≤ 2960
  · exact ⟨15, by dsimp [win, win15]; omega, by dsimp [win, win15]; omega⟩
  by_cases h16 : h ≤ 3080
  · exact ⟨16, by dsimp [win, win16]; omega, by dsimp [win, win16]; omega⟩
  by_cases h17 : h ≤ 3200
  · exact ⟨17, by dsimp [win, win17]; omega, by dsimp [win, win17]; omega⟩
  by_cases h18 : h ≤ 3300
  · exact ⟨18, by dsimp [win, win18]; omega, by dsimp [win, win18]; omega⟩
  by_cases h19 : h ≤ 3375
  · exact ⟨19, by dsimp [win, win19]; omega, by dsimp [win, win19]; omega⟩
  by_cases h20 : h ≤ 3450
  · exact ⟨20, by dsimp [win, win20]; omega, by dsimp [win, win20]; omega⟩
  by_cases h21 : h ≤ 3510
  · exact ⟨21, by dsimp [win, win21]; omega, by dsimp [win, win21]; omega⟩
  by_cases h22 : h ≤ 3549
  · exact ⟨22, by dsimp [win, win22]; omega, by dsimp [win, win22]; omega⟩
  by_cases h23 : h ≤ 3569
  · exact ⟨23, by dsimp [win, win23]; omega, by dsimp [win, win23]; omega⟩
  exact ⟨24, by dsimp [win, win24]; omega, by dsimp [win, win24]; omega⟩

private lemma windowCheck_extract {W : WindowCert} (hW : windowCheck W = true) :
    0 < W.lo ∧ W.lo ≤ W.hi ∧ W.hi < p7000 ∧
    (∀ idx : Fin 10, rowCheck W.lo W.hi 1 (W.ones idx) = true) ∧
    rowCheck W.lo W.hi 2 W.h0 = true ∧
    rowCheck W.lo W.hi 2 W.h1 = true := by
  unfold windowCheck at hW
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hW
  rcases hW with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, r0⟩, r1⟩, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩, r8⟩, r9⟩, rh0⟩, rh1⟩
  refine ⟨h1, h2, h3, ?_, rh0, rh1⟩
  intro idx; fin_cases idx
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9

/-- **Middle-Band Donor Existence Theorem (`middle_banks_7000`):**
For every anchored model/family at `T = 179215` with overhead `1058 ≤ M.overhead ≤ 3600`,
constructs all 10 one-pole donors and both symmetric two-pole donors (`H0`, `H1`) in the
active window, nonzero after Frobenius postgraph specialization, vanishing on all retained
shifts and all active Hasse derivatives. -/
theorem middle_banks_7000 {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179215 M Γ)
    (hlo_int : 1058 ≤ M.overhead) (hhi_int : M.overhead ≤ 3600) :
    Nonempty (MiddleBanksData M F) := by
  classical
  set h := M.overhead.toNat
  have hh_lo : 1058 ≤ h := by omega
  have hh_hi : h ≤ 3600 := by omega
  obtain ⟨wIdx, hw_lo, hw_hi⟩ := select_window hh_lo hh_hi
  obtain ⟨hW_pos, _, hW_lt, hOnes_ok, hH0_ok, hH1_ok⟩ := windowCheck_extract (win_ok wIdx)
  have hh_pos : 0 < h := by omega
  have hh_lt : h < K1.p := by change h < p7000; omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]
  -- Construct all 10 one-pole donors
  have hex1 : ∀ idx : Fin 10,
      let r := (win wIdx).ones idx
      ∃ P : Source2, P ≠ 0 ∧ postgraph2 P ≠ 0 ∧
        P ∈ TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + h) (r.S * T7000 + h * (r.D + r.w)) ∧
        P ∈ physical2 wordL r.S ∧
        P ∈ singleBlockPoleSliceSpace Crt 0 (r.D + r.w) r.g ∧
        (∀ γ ∈ Γ, ∀ s ≤ r.g, evalAt2 (sourceHasse2 0 s P) (M.label γ) (F.scalar γ) = 0) := by
    intro idx
    set r := (win wIdx).ones idx
    obtain ⟨hA, hWpos, _, hsur⟩ := rowCheck_implies (hOnes_ok idx) hw_lo hw_hi
    simp only [Nat.cast_one, one_mul] at hsur hWpos
    obtain ⟨P, hPne, hPamb, hPphys, hPpole⟩ :=
      exists_one_pole_donor hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) r.D r.w r.t r.u r.g r.A hsur
    refine ⟨P, hPne, postgraph2_ne_zero hA hPne (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hPamb),
      hPamb, hPphys, hPpole, ?_⟩
    intro γ hγ s hs
    exact evalAt2_zero_of_one_pole Crt wordL (by omega) hWpos (hnode 0) hPamb hPphys hPpole
      (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) s hs
  choose P1 hP1 using hex1
  -- Construct 2-pole isolator `H0`
  have hexH0 :
      let r := (win wIdx).h0
      ∃ P : Source2, P ≠ 0 ∧ postgraph2 P ≠ 0 ∧
        P ∈ TriWeightedAmbient r.D r.w r.t r.u r.A r.A (b7000 + h) (r.S * T7000 + 2 * h * (r.D + r.w)) ∧
        P ∈ physical2 wordL r.S ∧
        P ∈ singleBlockPoleSliceSpace Crt 0 (r.D + r.w) r.g ∧
        P ∈ singleBlockPoleSliceSpace Crt 1 (r.D + r.w) r.g ∧
        (∀ γ ∈ Γ, ∀ r0 ≤ r.g, ∀ r1 ≤ r.g,
          evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 P)) (M.label γ) (F.scalar γ) = 0) := by
    set r := (win wIdx).h0
    obtain ⟨hA, hWpos, _, hsur⟩ := rowCheck_implies hH0_ok hw_lo hw_hi
    obtain ⟨P, hPne, hPamb, hPphys, hPpole0, hPpole1⟩ :=
      exists_two_pole_donor hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) r.D r.w r.t r.u r.g r.A hsur
    refine ⟨P, hPne, postgraph2_ne_zero hA hPne (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hPamb),
      hPamb, hPphys, hPpole0, hPpole1, ?_⟩
    intro γ hγ r0 hr0 r1 hr1
    exact evalAt2_zero_of_two_pole Crt wordL (by omega) hWpos hnode hPamb hPphys hPpole0 hPpole1
      (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) r0 r1 hr0 hr1
  obtain ⟨H0, hH0_ne, hH0_post, hH0_amb, hH0_phys, hH0_p0, hH0_p1, hH0_z⟩ := hexH0
  -- Construct 2-pole detector `H1`
  have hexH1 :
      let r := (win wIdx).h1
      ∃ P : Source2, P ≠ 0 ∧ postgraph2 P ≠ 0 ∧
        P ∈ TriWeightedAmbient r.D r.w r.t r.u r.A r.A (b7000 + h) (r.S * T7000 + 2 * h * (r.D + r.w)) ∧
        P ∈ physical2 wordL r.S ∧
        P ∈ singleBlockPoleSliceSpace Crt 0 (r.D + r.w) r.g ∧
        P ∈ singleBlockPoleSliceSpace Crt 1 (r.D + r.w) r.g ∧
        (∀ γ ∈ Γ, ∀ r0 ≤ r.g, ∀ r1 ≤ r.g,
          evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 P)) (M.label γ) (F.scalar γ) = 0) := by
    set r := (win wIdx).h1
    obtain ⟨hA, hWpos, _, hsur⟩ := rowCheck_implies hH1_ok hw_lo hw_hi
    obtain ⟨P, hPne, hPamb, hPphys, hPpole0, hPpole1⟩ :=
      exists_two_pole_donor hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) r.D r.w r.t r.u r.g r.A hsur
    refine ⟨P, hPne, postgraph2_ne_zero hA hPne (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hPamb),
      hPamb, hPphys, hPpole0, hPpole1, ?_⟩
    intro γ hγ r0 hr0 r1 hr1
    exact evalAt2_zero_of_two_pole Crt wordL (by omega) hWpos hnode hPamb hPphys hPpole0 hPpole1
      (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) r0 r1 hr0 hr1
  obtain ⟨H1, hH1_ne, hH1_post, hH1_amb, hH1_phys, hH1_p0, hH1_p1, hH1_z⟩ := hexH1
  exact ⟨⟨wIdx, hw_lo, hw_hi, Dpole, Crt, hnode, hres,
    P1, fun i => (hP1 i).1, fun i => (hP1 i).2.1, fun i => (hP1 i).2.2.1,
    fun i => (hP1 i).2.2.2.1, fun i => (hP1 i).2.2.2.2.1, fun i => (hP1 i).2.2.2.2.2,
    H0, hH0_ne, hH0_post, hH0_amb, hH0_phys, hH0_p0, hH0_p1, hH0_z,
    H1, hH1_ne, hH1_post, hH1_amb, hH1_phys, hH1_p0, hH1_p1, hH1_z⟩⟩

end

end Koala7000.MiddleBanks
