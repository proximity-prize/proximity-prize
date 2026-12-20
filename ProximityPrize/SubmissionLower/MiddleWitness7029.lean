import ProximityPrize.SubmissionLower.Asymmetric7029
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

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
  postgraph2 postgraph2_ne_zero exists_rectangular_donor evalAt2_zero_of_rectangular)
open scoped Polynomial BigOperators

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

private def skewMargin (r : BankRow) (M m h : ℕ) : ℤ :=
  (M + 1 : ℤ) * (r.A + 1 : ℤ) *
        ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u - ((b7000 + h : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
        triIndexSum r.D r.w r.t r.u - (n7000 : ℤ) * triRank r.S r.D r.w r.t r.u) +
      (r.A + 1 : ℤ) * (h : ℤ) * ((M + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) m - pluckerG r.D r.w r.t r.u (r.D + r.w) m) +
      (M + 1 : ℤ) * (h : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g - pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)

private lemma skewCheck_implies {lo hi M m h : ℕ} {r : BankRow}
    (hok : skewCheck lo hi M m r = true) (hlo : lo ≤ h) (hhi : h ≤ hi) :
    M < K1.p ∧
    0 < r.S * T7000 + 2 * h * (r.D + r.w) ∧
    r.S * T7000 + 2 * h * (r.D + r.w) < K1.p ∧ 0 < skewMargin r M m h := by
  unfold skewCheck at hok
  simp only [skewFromVals, Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hD, hf⟩, hg⟩, hA⟩, hWlo⟩, hWhi⟩, hSloN⟩, hShiN⟩
  have hstats := triStatsFast_eq r.D r.w r.t r.u
  have hrank := triRankFastB_eq r.S r.D r.w r.t r.u
  have hug := pluckerUGFast_eq r.D r.w r.t r.u (r.D + r.w) m (by omega) hf
  have hvg := pluckerUGFast_eq r.D r.w r.t r.u (r.D + r.w) r.g (by omega) hg
  rw [hstats, hrank, hug, hvg] at hSloN hShiN
  have endpoint (x : ℕ)
      (hx : (M + 1) * (r.A + 1) * ((b7000 + x) * triDegreeSum r.D r.w r.t r.u +
          n7000 * triRank r.S r.D r.w r.t r.u) +
        (r.A + 1) * x * pluckerG r.D r.w r.t r.u (r.D + r.w) m +
        (M + 1) * x * pluckerG r.D r.w r.t r.u (r.D + r.w) r.g + 1 ≤
        (M + 1) * (r.A + 1) * (r.S * T7000 * triCount r.D r.w r.t r.u +
          triIndexSum r.D r.w r.t r.u + x * (pluckerU r.D r.w r.t r.u (r.D + r.w) m +
          pluckerU r.D r.w r.t r.u (r.D + r.w) r.g))) :
      0 < skewMargin r M m x := by
    have hc := Int.ofNat_le.mpr hx
    unfold skewMargin
    push_cast at hc ⊢
    linarith only [hc]
  have hp : K1.p = p7000 := rfl
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have hm : 2 * lo * (r.D + r.w) ≤ 2 * h * (r.D + r.w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlo)
    omega
  · have hm : 2 * h * (r.D + r.w) ≤ 2 * hi * (r.D + r.w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhi)
    omega
  · have ha := endpoint lo hSloN
    have hb := endpoint hi hShiN
    by_cases htop : h = hi
    · rwa [htop]
    have heq : ((hi : ℤ) - lo) * skewMargin r M m h =
        ((hi : ℤ) - h) * skewMargin r M m lo + ((h : ℤ) - lo) * skewMargin r M m hi := by
      unfold skewMargin
      push_cast
      ring
    apply pos_of_mul_pos_right _ (by omega : (0 : ℤ) ≤ (hi : ℤ) - lo)
    rw [heq]
    exact add_pos_of_pos_of_nonneg (mul_pos (by omega) ha) (mul_nonneg (by omega) hb.le)

/-! ### 3. Top-Level Middle-Band Donor Instantiation (`middle_banks_7000`) -/

noncomputable section

/-- Complete packaged middle-band donor system for a fixed anchored model/family on `[859, 3747]`. -/
structure MiddleBanksData {u del} (M : P1.ModelAt 34921 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179147 M Γ) where
  wIdx : Fin 28
  hlo : (win wIdx).lo ≤ M.overhead.toNat
  hhi : M.overhead.toNat ≤ (win wIdx).hi
  Dpole : PoleData M.overhead.toNat
  Crt : CRTLift Dpole
  hnode : ∀ j i, (Dpole.block j).eval (nodeL i) ≠ 0
  hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ)
  /-- One-pole rows with a common starting polynomial. -/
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

  /-- Rectangular helper I. -/
  HI : Source2
  HI_ne : HI ≠ 0
  HI_post_ne : postgraph2 HI ≠ 0
  HI_amb :
    let r := (win wIdx).skI
    HI ∈ TriWeightedAmbient r.D r.w r.t r.u 25000 r.A (b7000 + M.overhead.toNat)
      (r.S * T7000 + 2 * M.overhead.toNat * (r.D + r.w))
  HI_phys : HI ∈ physical2 (fun i => algebraMap K L (M.word i)) (win wIdx).skI.S
  HI_pole0 : HI ∈ singleBlockPoleSliceSpace Crt 0 ((win wIdx).skI.D + (win wIdx).skI.w) (win wIdx).mI
  HI_pole1 : HI ∈ singleBlockPoleSliceSpace Crt 1 ((win wIdx).skI.D + (win wIdx).skI.w) (win wIdx).skI.g
  HI_zero : ∀ γ ∈ Γ, ∀ r0 ≤ (win wIdx).mI, ∀ r1 ≤ (win wIdx).skI.g,
    evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 HI)) (M.label γ) (F.scalar γ) = 0

  /-- Rectangular helper T. -/
  HT : Source2
  HT_ne : HT ≠ 0
  HT_post_ne : postgraph2 HT ≠ 0
  HT_amb :
    let r := (win wIdx).skT
    HT ∈ TriWeightedAmbient r.D r.w r.t r.u 25000 r.A (b7000 + M.overhead.toNat)
      (r.S * T7000 + 2 * M.overhead.toNat * (r.D + r.w))
  HT_phys : HT ∈ physical2 (fun i => algebraMap K L (M.word i)) (win wIdx).skT.S
  HT_pole0 : HT ∈ singleBlockPoleSliceSpace Crt 0 ((win wIdx).skT.D + (win wIdx).skT.w) (win wIdx).mT
  HT_pole1 : HT ∈ singleBlockPoleSliceSpace Crt 1 ((win wIdx).skT.D + (win wIdx).skT.w) (win wIdx).skT.g
  HT_zero : ∀ γ ∈ Γ, ∀ r0 ≤ (win wIdx).mT, ∀ r1 ≤ (win wIdx).skT.g,
    evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 HT)) (M.label γ) (F.scalar γ) = 0

  /-- Rectangular helper U. -/
  HU : Source2
  HU_ne : HU ≠ 0
  HU_post_ne : postgraph2 HU ≠ 0
  HU_amb :
    let r := (win wIdx).skU
    HU ∈ TriWeightedAmbient r.D r.w r.t r.u 25000 r.A (b7000 + M.overhead.toNat)
      (r.S * T7000 + 2 * M.overhead.toNat * (r.D + r.w))
  HU_phys : HU ∈ physical2 (fun i => algebraMap K L (M.word i)) (win wIdx).skU.S
  HU_pole0 : HU ∈ singleBlockPoleSliceSpace Crt 0 ((win wIdx).skU.D + (win wIdx).skU.w) (win wIdx).mU
  HU_pole1 : HU ∈ singleBlockPoleSliceSpace Crt 1 ((win wIdx).skU.D + (win wIdx).skU.w) (win wIdx).skU.g
  HU_zero : ∀ γ ∈ Γ, ∀ r0 ≤ (win wIdx).mU, ∀ r1 ≤ (win wIdx).skU.g,
    evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 HU)) (M.label γ) (F.scalar γ) = 0

private lemma select_window {h : ℕ} (hlo : 859 ≤ h) (hhi : h ≤ 3747) :
    ∃ wIdx : Fin 28, (win wIdx).lo ≤ h ∧ h ≤ (win wIdx).hi := by
  by_cases h1 : h ≤ 1079
  · exact ⟨0, by dsimp [win, win1]; omega, by dsimp [win, win1]; omega⟩
  by_cases h2 : h ≤ 1300
  · exact ⟨1, by dsimp [win, win2]; omega, by dsimp [win, win2]; omega⟩
  by_cases h3 : h ≤ 1521
  · exact ⟨2, by dsimp [win, win3]; omega, by dsimp [win, win3]; omega⟩
  by_cases h4 : h ≤ 1742
  · exact ⟨3, by dsimp [win, win4]; omega, by dsimp [win, win4]; omega⟩
  by_cases h5 : h ≤ 1963
  · exact ⟨4, by dsimp [win, win5]; omega, by dsimp [win, win5]; omega⟩
  by_cases h6 : h ≤ 2184
  · exact ⟨5, by dsimp [win, win6]; omega, by dsimp [win, win6]; omega⟩
  by_cases h7 : h ≤ 2405
  · exact ⟨6, by dsimp [win, win7]; omega, by dsimp [win, win7]; omega⟩
  by_cases h8 : h ≤ 2600
  · exact ⟨7, by dsimp [win, win8]; omega, by dsimp [win, win8]; omega⟩
  by_cases h9 : h ≤ 2698
  · exact ⟨8, by dsimp [win, win9]; omega, by dsimp [win, win9]; omega⟩
  by_cases h10 : h ≤ 2800
  · exact ⟨9, by dsimp [win, win10]; omega, by dsimp [win, win10]; omega⟩
  by_cases h11 : h ≤ 2913
  · exact ⟨10, by dsimp [win, win11]; omega, by dsimp [win, win11]; omega⟩
  by_cases h12 : h ≤ 2925
  · exact ⟨11, by dsimp [win, win12]; omega, by dsimp [win, win12]; omega⟩
  by_cases h13 : h ≤ 3022
  · exact ⟨12, by dsimp [win, win13]; omega, by dsimp [win, win13]; omega⟩
  by_cases h14 : h ≤ 3055
  · exact ⟨13, by dsimp [win, win14]; omega, by dsimp [win, win14]; omega⟩
  by_cases h15 : h ≤ 3146
  · exact ⟨14, by dsimp [win, win15]; omega, by dsimp [win, win15]; omega⟩
  by_cases h16 : h ≤ 3253
  · exact ⟨15, by dsimp [win, win16]; omega, by dsimp [win, win16]; omega⟩
  by_cases h17 : h ≤ 3300
  · exact ⟨16, by dsimp [win, win17]; omega, by dsimp [win, win17]; omega⟩
  by_cases h18 : h ≤ 3405
  · exact ⟨17, by dsimp [win, win18]; omega, by dsimp [win, win18]; omega⟩
  by_cases h19 : h ≤ 3510
  · exact ⟨18, by dsimp [win, win19]; omega, by dsimp [win, win19]; omega⟩
  by_cases h20 : h ≤ 3596
  · exact ⟨19, by dsimp [win, win20]; omega, by dsimp [win, win20]; omega⟩
  by_cases h21 : h ≤ 3638
  · exact ⟨20, by dsimp [win, win21]; omega, by dsimp [win, win21]; omega⟩
  by_cases h22 : h ≤ 3655
  · exact ⟨21, by dsimp [win, win22]; omega, by dsimp [win, win22]; omega⟩
  by_cases h23 : h ≤ 3675
  · exact ⟨22, by dsimp [win, win23]; omega, by dsimp [win, win23]; omega⟩
  by_cases h24 : h ≤ 3695
  · exact ⟨23, by dsimp [win, win24]; omega, by dsimp [win, win24]; omega⟩
  by_cases h25 : h ≤ 3710
  · exact ⟨24, by dsimp [win, win25]; omega, by dsimp [win, win25]; omega⟩
  by_cases h26 : h ≤ 3722
  · exact ⟨25, by dsimp [win, win26]; omega, by dsimp [win, win26]; omega⟩
  by_cases h27 : h ≤ 3734
  · exact ⟨26, by dsimp [win, win27]; omega, by dsimp [win, win27]; omega⟩
  exact ⟨27, by dsimp [win, win28]; omega, by dsimp [win, win28]; omega⟩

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
For every anchored model/family at `T = 179147` with overhead `859 ≤ M.overhead ≤ 3747`,
constructs all 10 one-pole donors and both symmetric two-pole donors (`H0`, `H1`) in the
active window, nonzero after Frobenius postgraph specialization, vanishing on all retained
shifts and all active Hasse derivatives. -/
theorem middle_banks_of_checks
    (win_ok : ∀ i : Fin 28, windowCheck (win i) = true)
    (skew_okI : ∀ i : Fin 28, skewCheck (win i).lo (win i).hi 25000 (win i).mI (win i).skI = true)
    (skew_okT : ∀ i : Fin 28, skewCheck (win i).lo (win i).hi 25000 (win i).mT (win i).skT = true)
    (skew_okU : ∀ i : Fin 28, skewCheck (win i).lo (win i).hi 25000 (win i).mU (win i).skU = true)
    {u del} (M : P1.ModelAt 34921 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179147 M Γ)
    (hlo_int : 859 ≤ M.overhead) (hhi_int : M.overhead ≤ 3747) :
    Nonempty (MiddleBanksData M F) := by
  classical
  set h := M.overhead.toNat
  have hh_lo : 859 ≤ h := by omega
  have hh_hi : h ≤ 3747 := by omega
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
  have hexHI :
      let r := (win wIdx).skI
      ∃ P : Source2, P ≠ 0 ∧ postgraph2 P ≠ 0 ∧
        P ∈ TriWeightedAmbient r.D r.w r.t r.u 25000 r.A (b7000 + h) (r.S * T7000 + 2 * h * (r.D + r.w)) ∧
        P ∈ physical2 wordL r.S ∧
        P ∈ singleBlockPoleSliceSpace Crt 0 (r.D + r.w) (win wIdx).mI ∧
        P ∈ singleBlockPoleSliceSpace Crt 1 (r.D + r.w) r.g ∧
        (∀ γ ∈ Γ, ∀ r0 ≤ (win wIdx).mI, ∀ r1 ≤ r.g,
          evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 P)) (M.label γ) (F.scalar γ) = 0) := by
    set r := (win wIdx).skI
    obtain ⟨hA, hWpos, _, hsur⟩ := skewCheck_implies (skew_okI wIdx) hw_lo hw_hi
    have hcard : n7000 = Fintype.card I := ProximityPrize.Benchmark.IRSProfile.card_index.symm
    unfold skewMargin at hsur
    rw [hcard] at hsur
    obtain ⟨P, hPne, hPamb, hPphys, hPpole0, hPpole1⟩ :=
      exists_rectangular_donor hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) r.D r.w r.t r.u (win wIdx).mI r.g 25000 r.A hsur
    refine ⟨P, hPne, postgraph2_ne_zero hA hPne (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hPamb),
      hPamb, hPphys, hPpole0, hPpole1, ?_⟩
    intro γ hγ r0 hr0 r1 hr1
    exact evalAt2_zero_of_rectangular Crt wordL (by omega) hWpos hnode hPamb hPphys hPpole0 hPpole1
      (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) r0 r1 hr0 hr1
  obtain ⟨HI, hHI_ne, hHI_post, hHI_amb, hHI_phys, hHI_p0, hHI_p1, hHI_z⟩ := hexHI
  have hexHT :
      let r := (win wIdx).skT
      ∃ P : Source2, P ≠ 0 ∧ postgraph2 P ≠ 0 ∧
        P ∈ TriWeightedAmbient r.D r.w r.t r.u 25000 r.A (b7000 + h) (r.S * T7000 + 2 * h * (r.D + r.w)) ∧
        P ∈ physical2 wordL r.S ∧
        P ∈ singleBlockPoleSliceSpace Crt 0 (r.D + r.w) (win wIdx).mT ∧
        P ∈ singleBlockPoleSliceSpace Crt 1 (r.D + r.w) r.g ∧
        (∀ γ ∈ Γ, ∀ r0 ≤ (win wIdx).mT, ∀ r1 ≤ r.g,
          evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 P)) (M.label γ) (F.scalar γ) = 0) := by
    set r := (win wIdx).skT
    obtain ⟨hA, hWpos, _, hsur⟩ := skewCheck_implies (skew_okT wIdx) hw_lo hw_hi
    have hcard : n7000 = Fintype.card I := ProximityPrize.Benchmark.IRSProfile.card_index.symm
    unfold skewMargin at hsur
    rw [hcard] at hsur
    obtain ⟨P, hPne, hPamb, hPphys, hPpole0, hPpole1⟩ :=
      exists_rectangular_donor hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) r.D r.w r.t r.u (win wIdx).mT r.g 25000 r.A hsur
    refine ⟨P, hPne, postgraph2_ne_zero hA hPne (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hPamb),
      hPamb, hPphys, hPpole0, hPpole1, ?_⟩
    intro γ hγ r0 hr0 r1 hr1
    exact evalAt2_zero_of_rectangular Crt wordL (by omega) hWpos hnode hPamb hPphys hPpole0 hPpole1
      (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) r0 r1 hr0 hr1
  obtain ⟨HT, hHT_ne, hHT_post, hHT_amb, hHT_phys, hHT_p0, hHT_p1, hHT_z⟩ := hexHT
  have hexHU :
      let r := (win wIdx).skU
      ∃ P : Source2, P ≠ 0 ∧ postgraph2 P ≠ 0 ∧
        P ∈ TriWeightedAmbient r.D r.w r.t r.u 25000 r.A (b7000 + h) (r.S * T7000 + 2 * h * (r.D + r.w)) ∧
        P ∈ physical2 wordL r.S ∧
        P ∈ singleBlockPoleSliceSpace Crt 0 (r.D + r.w) (win wIdx).mU ∧
        P ∈ singleBlockPoleSliceSpace Crt 1 (r.D + r.w) r.g ∧
        (∀ γ ∈ Γ, ∀ r0 ≤ (win wIdx).mU, ∀ r1 ≤ r.g,
          evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 P)) (M.label γ) (F.scalar γ) = 0) := by
    set r := (win wIdx).skU
    obtain ⟨hA, hWpos, _, hsur⟩ := skewCheck_implies (skew_okU wIdx) hw_lo hw_hi
    have hcard : n7000 = Fintype.card I := ProximityPrize.Benchmark.IRSProfile.card_index.symm
    unfold skewMargin at hsur
    rw [hcard] at hsur
    obtain ⟨P, hPne, hPamb, hPphys, hPpole0, hPpole1⟩ :=
      exists_rectangular_donor hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) r.D r.w r.t r.u (win wIdx).mU r.g 25000 r.A hsur
    refine ⟨P, hPne, postgraph2_ne_zero hA hPne (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hPamb),
      hPamb, hPphys, hPpole0, hPpole1, ?_⟩
    intro γ hγ r0 hr0 r1 hr1
    exact evalAt2_zero_of_rectangular Crt wordL (by omega) hWpos hnode hPamb hPphys hPpole0 hPpole1
      (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) r0 r1 hr0 hr1
  obtain ⟨HU, hHU_ne, hHU_post, hHU_amb, hHU_phys, hHU_p0, hHU_p1, hHU_z⟩ := hexHU
  exact ⟨⟨wIdx, hw_lo, hw_hi, Dpole, Crt, hnode, hres,
    P1, fun i => (hP1 i).1, fun i => (hP1 i).2.1, fun i => (hP1 i).2.2.1,
    fun i => (hP1 i).2.2.2.1, fun i => (hP1 i).2.2.2.2.1, fun i => (hP1 i).2.2.2.2.2,
    H0, hH0_ne, hH0_post, hH0_amb, hH0_phys, hH0_p0, hH0_p1, hH0_z,
    H1, hH1_ne, hH1_post, hH1_amb, hH1_phys, hH1_p0, hH1_p1, hH1_z,
    HI, hHI_ne, hHI_post, hHI_amb, hHI_phys, hHI_p0, hHI_p1, hHI_z,
    HT, hHT_ne, hHT_post, hHT_amb, hHT_phys, hHT_p0, hHT_p1, hHT_z,
    HU, hHU_ne, hHU_post, hHU_amb, hHU_phys, hHU_p0, hHU_p1, hHU_z⟩⟩

end

end Koala7000.MiddleBanks
