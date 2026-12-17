import ProximityPrize.SubmissionLower.Anchor25QMinorCertCore
import ProximityPrize.SubmissionLower.Anchor25QMinorCertG0
import ProximityPrize.SubmissionLower.Anchor25QMinorCertG1
import ProximityPrize.SubmissionLower.Anchor25QMinorCertG2
import ProximityPrize.SubmissionLower.Anchor25QMinorCertG3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Anchor25QMinorCert

open Finset
open Koala7000.TriNodeRank (triLayerCount triLayerIndex triCount triDegreeSum triIndexSum
  triDegSqSum triLayerRank triRank)
open scoped BigOperators

theorem lookupGroup_ok {r h : ℕ} (hh1 : 1 ≤ h) (hh3 : h ≤ 3) (hr1 : 2 * h ≤ r) (hr7 : r ≤ 7) :
    checkGroup r h (lookupGroup r h) = true := by
  have hcases : (r = 2 ∧ h = 1) ∨ (r = 3 ∧ h = 1) ∨ (r = 4 ∧ h = 1) ∨ (r = 4 ∧ h = 2) ∨
      (r = 5 ∧ h = 1) ∨ (r = 5 ∧ h = 2) ∨ (r = 6 ∧ h = 1) ∨ (r = 6 ∧ h = 2) ∨ (r = 6 ∧ h = 3) ∨
      (r = 7 ∧ h = 1) ∨ (r = 7 ∧ h = 2) ∨ (r = 7 ∧ h = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact group0_ok
  · exact group1_ok
  · exact group2_ok
  · exact group3_ok
  · exact group4_ok
  · exact group5_ok
  · exact group6_ok
  · exact group7_ok
  · exact group8_ok
  · exact group9_ok
  · exact group10_ok
  · exact group11_ok

/-! ### 5. Pure-`ℤ` Supporting-Line Interpolation Theorem (`cert_covers_profile`) -/

private lemma evalMaxPair_spec (yB yT pB pT : BTree ℕ) (D2 w2 d r s c a beta : ℕ) :
    let (mc, top) := evalMaxPair yB yT pB pT D2 w2 d r s c a beta
    0 ≤ mc ∧ 0 ≤ top ∧
    ∀ v ≤ d + r,
      let dep := s - c * v
      let fv : ℤ := (A_BIG + 1 : ℤ) * (rankFromTables yB yT D_BIG W_BIG dep : ℤ) -
        (((A_BIG + 1 : ℕ) : ℤ) - a) * (rankFromTables pB pT D2 w2 (dep - v) : ℤ)
      fv ≤ mc ∧ fv - (beta : ℤ) * (v : ℤ) ≤ top := by
  unfold evalMaxPair
  dsimp only
  suffices ∀ (m : ℕ) (mc0 top0 : ℤ), 0 ≤ mc0 → 0 ≤ top0 →
      let res := evalMaxPair.loopV yB yT pB pT D2 w2 s c beta (((A_BIG + 1 : ℕ) : ℤ) - (a : ℤ)) m mc0 top0
      mc0 ≤ res.1 ∧ top0 ≤ res.2 ∧
      ∀ v < m,
        let dep := s - c * v
        let fv : ℤ := (A_BIG + 1 : ℤ) * (rankFromTables yB yT D_BIG W_BIG dep : ℤ) -
          (((A_BIG + 1 : ℕ) : ℤ) - a) * (rankFromTables pB pT D2 w2 (dep - v) : ℤ)
        fv ≤ res.1 ∧ fv - (beta : ℤ) * (v : ℤ) ≤ res.2 by
    obtain ⟨h1, h2, h3⟩ := this (d + r + 1) 0 0 le_rfl le_rfl
    exact ⟨h1, h2, fun v hv => h3 v (by omega)⟩
  intro m
  induction m with
  | zero => intro mc0 top0 _ _; exact ⟨le_rfl, le_rfl, fun _ hv => by omega⟩
  | succ m ih =>
    intro mc0 top0 hmc0 htop0
    unfold evalMaxPair.loopV; dsimp only
    set dep := s - c * m
    set fv : ℤ := (A_BIG + 1 : ℤ) * (rankFromTables yB yT D_BIG W_BIG dep : ℤ) -
      (((A_BIG + 1 : ℕ) : ℤ) - a) * (rankFromTables pB pT D2 w2 (dep - m) : ℤ)
    set mc1 := if mc0 < fv then fv else mc0
    set tv := fv - (beta : ℤ) * (m : ℤ)
    set top1 := if top0 < tv then tv else top0
    have hmc1 : mc0 ≤ mc1 ∧ fv ≤ mc1 := by dsimp only [mc1]; split_ifs <;> omega
    have htop1 : top0 ≤ top1 ∧ tv ≤ top1 := by dsimp only [top1]; split_ifs <;> omega
    obtain ⟨h1, h2, h3⟩ := ih mc1 top1 (hmc0.trans hmc1.1) (htop0.trans htop1.1)
    refine ⟨hmc1.1.trans h1, htop1.1.trans h2, fun v hv => ?_⟩
    by_cases hvm : v < m
    · exact h3 v hvm
    · have hveq : v = m := by omega
      subst hveq
      exact ⟨hmc1.2.trans h1, htop1.2.trans h2⟩

private lemma find_interval_in_list {yB yT pB pT : BTree ℕ} {yR yN yI0 pR pN pI0 fee : ℤ}
    {D2 w2 u2 d r start lam : ℕ} {ivs : List AQInterval}
    (hok : checkIntervalList yB yT pB pT yR yN yI0 pR pN pI0 fee D2 w2 u2 d r start ivs = true)
    (hlo : start ≤ lam) (hhi : lam ≤ hMax) :
    ∃ iv : AQInterval, iv.lo ≤ lam ∧ lam ≤ iv.hi ∧
      checkInterval yB yT pB pT yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.lo iv = true := by
  induction ivs generalizing start with
  | nil =>
    simp [checkIntervalList] at hok; omega
  | cons iv rest ih =>
    simp only [checkIntervalList, Bool.and_eq_true] at hok
    have hiv := hok.1
    have hlo_eq : iv.lo = start := by
      unfold checkInterval at hiv
      dsimp only at hiv
      have hw : (Nat.ble iv.s (SMAX - 1) && (iv.lo == start) && Nat.ble iv.lo iv.hi &&
          Nat.ble (iv.c * iv.hi + 1) (iv.s * T7000) &&
          Nat.ble (iv.s * T7000 - iv.c * iv.lo + L_BIG * mHi + hMax + 1) p7000) = true := by
        by_contra hnot
        have hf : (Nat.ble iv.s (SMAX - 1) && (iv.lo == start) && Nat.ble iv.lo iv.hi &&
          Nat.ble (iv.c * iv.hi + 1) (iv.s * T7000) &&
          Nat.ble (iv.s * T7000 - iv.c * iv.lo + L_BIG * mHi + hMax + 1) p7000) = false :=
          Bool.eq_false_iff.mpr hnot
        simp [hf] at hiv
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      exact hw.1.1.1.2
    by_cases hle : lam ≤ iv.hi
    · refine ⟨iv, by omega, hle, ?_⟩
      rwa [hlo_eq]
    · exact ih hok.2 (by omega)

private lemma find_profile_in_group {r h d : ℕ} {grp : List (ℕ × List AQInterval)}
    (hok : checkGroup r h grp = true) (hd1 : (if r = 2 then 6 else r - h) ≤ d) (hd2 : d ≤ 24) :
    ∃ ivs : List AQInterval,
      checkProfile yTables.1 yTables.2 (buildWUTables (W_BIG - r) (U_BIG - h)).1
        (buildWUTables (W_BIG - r) (U_BIG - h)).2 d r h ivs = true := by
  unfold checkGroup at hok
  dsimp only at hok
  suffices ∀ (curD : ℕ) (xs : List (ℕ × List AQInterval)),
      checkGroup.go r h yTables.1 yTables.2 (buildWUTables (W_BIG - r) (U_BIG - h)).1
        (buildWUTables (W_BIG - r) (U_BIG - h)).2 curD xs = true →
      curD ≤ d → d ≤ 24 →
      ∃ ivs, checkProfile yTables.1 yTables.2 (buildWUTables (W_BIG - r) (U_BIG - h)).1
        (buildWUTables (W_BIG - r) (U_BIG - h)).2 d r h ivs = true from
    this (if r = 2 then 6 else r - h) grp hok hd1 hd2
  intro curD xs
  induction xs generalizing curD with
  | nil =>
    intro hgo h1 h2; simp [checkGroup.go] at hgo; omega
  | cons item rest ih =>
    intro hgo h1 h2
    rcases item with ⟨d0, ivs⟩
    simp only [checkGroup.go, Bool.and_eq_true, beq_iff_eq] at hgo
    rcases hgo with ⟨⟨hd0, hprof⟩, hrest⟩
    by_cases heq : d = curD
    · subst heq; rw [hd0] at hprof; exact ⟨ivs, hprof⟩
    · exact ih (curD + 1) hrest (by omega) h2

/-- **Main Certified Surplus Theorem (`cert_covers_profile`):**
For each retained residual profile `(d, r, h)` (`1 ≤ h ≤ 3`, `2*h ≤ r ≤ 7`, `r - h ≤ d ≤ 24`),
EVERY `1 ≤ a ≤ 3650`, and EVERY `lam` in `[lamStart d r, hMax]`, returns `(s, c)` and
nonnegative `mcNum, topNum, rhoNum` (scaled by `3649 = aMax - 1`) such that:
1. `0 < s * T7000 - c * lam` and `(s * T7000 - c * lam) + L_BIG * mHi + hMax < p7000`;
2. For all `0 ≤ v ≤ d + r`, `3649 * f_a(v) ≤ mcNum` and `3649 * f_a(v) - rhoNum * v ≤ topNum`;
3. The `3649`-scaled global adaptive-quotient surplus at `(a, lam)` is strictly positive! -/
theorem cert_covers_profile {d r h a lam : ℕ}
    (hh1 : 1 ≤ h) (hh3 : h ≤ 3) (hr1 : 2 * h ≤ r) (hr7 : r ≤ 7)
    (hd1 : (if r = 2 then 6 else r - h) ≤ d) (hd2 : d ≤ 24)
    (ha1 : 1 ≤ a) (ha2 : a ≤ aMax)
    (hlam1 : lamStart d r ≤ lam) (hlam2 : lam ≤ hMax) :
    let D2 := D_BIG - d
    let w2 := W_BIG - r
    let u2 := U_BIG - h
    let yR : ℤ := triCount D_BIG W_BIG W_BIG U_BIG
    let yN : ℤ := triDegreeSum D_BIG W_BIG W_BIG U_BIG
    let yI0 : ℤ := triIndexSum D_BIG W_BIG W_BIG U_BIG
    let yJ : ℤ := triDegSqSum D_BIG W_BIG W_BIG U_BIG
    let pR : ℤ := triCount D2 w2 w2 u2
    let pN : ℤ := triDegreeSum D2 w2 w2 u2
    let pI0 : ℤ := triIndexSum D2 w2 w2 u2
    let fee : ℤ := max 0 (max
      ((D_BIG : ℤ) * ((L_BIG : ℤ) * yR - yN) - (D2 : ℤ) * (((L_BIG - (d + r) : ℕ) : ℤ) * pR - pN))
      (yJ - ((A_BIG + 1 - aMax : ℕ) : ℤ) * pR))
    ∃ (s c : ℕ) (mcNum topNum rhoNum : ℤ),
      0 ≤ mcNum ∧ 0 ≤ topNum ∧ 0 ≤ rhoNum ∧
      0 < s * T7000 - c * lam ∧
      (s * T7000 - c * lam) + L_BIG * mHi + hMax < p7000 ∧
      (∀ v ≤ d + r,
        let dep := s - c * v
        let fv : ℤ := (A_BIG + 1 : ℤ) * (triRank dep D_BIG W_BIG W_BIG U_BIG : ℤ) -
          (((A_BIG + 1 : ℕ) : ℤ) - a) * (triRank (dep - v) D2 w2 w2 u2 : ℤ)
        3649 * fv ≤ mcNum ∧ 3649 * fv - rhoNum * (v : ℤ) ≤ topNum) ∧
      0 < 3649 * ((A_BIG + 1 : ℤ) * (((s * T7000 - c * lam : ℕ) : ℤ) * yR - b7000 * yN + yI0) -
            (((A_BIG + 1 : ℕ) : ℤ) - a) *
              (pR * (((s * T7000 - c * lam : ℕ) : ℤ) - lam + 3 * mHi) - b7000 * pN + pI0 +
                cofactorLossDirect D2 w2 u2 d r (s * T7000 - c * lam) lam) -
            mHi * fee) -
          (((n7000 - T7000 : ℕ) : ℤ) * mcNum + (T7000 : ℤ) * topNum + (lam : ℤ) * rhoNum) := by
  dsimp only
  have hgrp := lookupGroup_ok hh1 hh3 hr1 hr7
  obtain ⟨ivs, hprof⟩ := find_profile_in_group hgrp hd1 hd2
  unfold checkProfile at hprof
  dsimp only at hprof
  set D2 := D_BIG - d
  set w2 := W_BIG - r
  set u2 := U_BIG - h
  have hyS : yStats = (triCount D_BIG W_BIG W_BIG U_BIG, triDegreeSum D_BIG W_BIG W_BIG U_BIG,
      triIndexSum D_BIG W_BIG W_BIG U_BIG, triDegSqSum D_BIG W_BIG W_BIG U_BIG) :=
    statsWU_eq D_BIG W_BIG U_BIG
  have hpS : statsWU D2 w2 u2 = (triCount D2 w2 w2 u2, triDegreeSum D2 w2 w2 u2,
      triIndexSum D2 w2 w2 u2, triDegSqSum D2 w2 w2 u2) :=
    statsWU_eq D2 w2 u2
  rw [hyS, hpS] at hprof
  dsimp only at hprof
  set yR : ℤ := (triCount D_BIG W_BIG W_BIG U_BIG : ℤ)
  set yN : ℤ := (triDegreeSum D_BIG W_BIG W_BIG U_BIG : ℤ)
  set yI0 : ℤ := (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)
  set yJ : ℤ := (triDegSqSum D_BIG W_BIG W_BIG U_BIG : ℤ)
  set pR : ℤ := (triCount D2 w2 w2 u2 : ℤ)
  set pN : ℤ := (triDegreeSum D2 w2 w2 u2 : ℤ)
  set pI0 : ℤ := (triIndexSum D2 w2 w2 u2 : ℤ)
  set fee : ℤ := max 0 (max
    ((D_BIG : ℤ) * ((L_BIG : ℤ) * yR - yN) - (D2 : ℤ) * (((L_BIG - (d + r) : ℕ) : ℤ) * pR - pN))
    (yJ - ((A_BIG + 1 - aMax : ℕ) : ℤ) * pR))
  obtain ⟨iv, hiv_lo, hiv_hi, hiv_ok⟩ := find_interval_in_list hprof hlam1 hlam2
  unfold checkInterval at hiv_ok
  dsimp only at hiv_ok
  set wOkBool : Bool :=
    Nat.ble iv.s (SMAX - 1) && (iv.lo == iv.lo) && Nat.ble iv.lo iv.hi &&
    Nat.ble (iv.c * iv.hi + 1) (iv.s * T7000) &&
    Nat.ble (iv.s * T7000 - iv.c * iv.lo + L_BIG * mHi + hMax + 1) p7000
  have hwOk : wOkBool = true := by
    by_contra hnot
    have hf : wOkBool = false := Bool.eq_false_iff.mpr hnot
    rw [hf] at hiv_ok
    simp at hiv_ok
  rw [hwOk] at hiv_ok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hiv_ok
  rcases hiv_ok with ⟨⟨⟨hd1Lo, hd1Hi⟩, hd2Lo⟩, hd2Hi⟩
  simp only [wOkBool, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hwOk
  rcases hwOk with ⟨⟨⟨⟨hs_le, _⟩, hlo_hi⟩, hW_hi⟩, hW_lo⟩
  set pT := buildWUTables w2 u2
  set mp1 := evalMaxPair yTables.1 yTables.2 pT.1 pT.2 D2 w2 d r iv.s iv.c 1 iv.b0
  set mp2 := evalMaxPair yTables.1 yTables.2 pT.1 pT.2 D2 w2 d r iv.s iv.c aMax iv.b1
  have h1_spec := evalMaxPair_spec yTables.1 yTables.2 pT.1 pT.2 D2 w2 d r iv.s iv.c 1 iv.b0
  have h2_spec := evalMaxPair_spec yTables.1 yTables.2 pT.1 pT.2 D2 w2 d r iv.s iv.c aMax iv.b1
  have hmc1_nn : 0 ≤ mp1.1 := h1_spec.1
  have htop1_nn : 0 ≤ mp1.2 := h1_spec.2.1
  have hbd1 := h1_spec.2.2
  have hmc2_nn : 0 ≤ mp2.1 := h2_spec.1
  have htop2_nn : 0 ≤ mp2.2 := h2_spec.2.1
  have hbd2 := h2_spec.2.2
  set α : ℤ := (aMax : ℤ) - a
  set β : ℤ := (a : ℤ) - 1
  have hα : 0 ≤ α := by dsimp only [α]; omega
  have hβ : 0 ≤ β := by dsimp only [β]; omega
  have hαβ : α + β = 3649 := by dsimp only [α, β, aMax]; omega
  refine ⟨iv.s, iv.c, α * mp1.1 + β * mp2.1, α * mp1.2 + β * mp2.2, α * (iv.b0 : ℤ) + β * (iv.b1 : ℤ),
    add_nonneg (mul_nonneg hα hmc1_nn) (mul_nonneg hβ hmc2_nn),
    add_nonneg (mul_nonneg hα htop1_nn) (mul_nonneg hβ htop2_nn),
    add_nonneg (mul_nonneg hα (Nat.cast_nonneg _)) (mul_nonneg hβ (Nat.cast_nonneg _)), ?_, ?_, ?_, ?_⟩
  · have hmul : iv.c * lam ≤ iv.c * iv.hi := Nat.mul_le_mul_left iv.c hiv_hi
    omega
  · have hmul : iv.c * iv.lo ≤ iv.c * lam := Nat.mul_le_mul_left iv.c hiv_lo
    omega
  · intro v hv
    have hdep_lt : iv.s - iv.c * v < SMAX := by unfold SMAX at hs_le ⊢; omega
    have hdepv_lt : iv.s - iv.c * v - v < SMAX := by omega
    have hy_eq : rankFromTables yTables.1 yTables.2 D_BIG W_BIG (iv.s - iv.c * v) =
        triRank (iv.s - iv.c * v) D_BIG W_BIG W_BIG U_BIG := by
      unfold yTables
      exact rankFromTables_eq_triRank (by decide) (by decide) hdep_lt
    have hp_eq : rankFromTables pT.1 pT.2 D2 w2 (iv.s - iv.c * v - v) =
        triRank (iv.s - iv.c * v - v) D2 w2 w2 u2 :=
      rankFromTables_eq_triRank (by dsimp only [w2, W_BIG]; omega) (by dsimp only [D2, w2, D_BIG, W_BIG]; omega) hdepv_lt
    obtain ⟨h1a, h1b⟩ := hbd1 v hv
    obtain ⟨h2a, h2b⟩ := hbd2 v hv
    rw [hy_eq, hp_eq] at h1a h1b h2a h2b
    set fv : ℤ := (A_BIG + 1 : ℤ) * (triRank (iv.s - iv.c * v) D_BIG W_BIG W_BIG U_BIG : ℤ) -
      (((A_BIG + 1 : ℕ) : ℤ) - a) * (triRank (iv.s - iv.c * v - v) D2 w2 w2 u2 : ℤ)
    set fv1 : ℤ := (A_BIG + 1 : ℤ) * (triRank (iv.s - iv.c * v) D_BIG W_BIG W_BIG U_BIG : ℤ) -
      (((A_BIG + 1 : ℕ) : ℤ) - 1) * (triRank (iv.s - iv.c * v - v) D2 w2 w2 u2 : ℤ)
    set fv2 : ℤ := (A_BIG + 1 : ℤ) * (triRank (iv.s - iv.c * v) D_BIG W_BIG W_BIG U_BIG : ℤ) -
      (((A_BIG + 1 : ℕ) : ℤ) - aMax) * (triRank (iv.s - iv.c * v - v) D2 w2 w2 u2 : ℤ)
    have h1a' : fv1 ≤ mp1.1 := h1a
    have h1b' : fv1 - (iv.b0 : ℤ) * (v : ℤ) ≤ mp1.2 := h1b
    have h2a' : fv2 ≤ mp2.1 := h2a
    have h2b' : fv2 - (iv.b1 : ℤ) * (v : ℤ) ≤ mp2.2 := h2b
    have hlin : 3649 * fv = α * fv1 + β * fv2 := by
      dsimp only [fv, fv1, fv2, α, β, aMax]; ring
    constructor
    · rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left h1a' hα) (mul_le_mul_of_nonneg_left h2a' hβ)
    · have hlin2 : 3649 * fv - (α * (iv.b0 : ℤ) + β * (iv.b1 : ℤ)) * (v : ℤ) =
          α * (fv1 - (iv.b0 : ℤ) * (v : ℤ)) + β * (fv2 - (iv.b1 : ℤ) * (v : ℤ)) := by
        rw [hlin]; ring
      rw [hlin2]
      exact add_le_add (mul_le_mul_of_nonneg_left h1b' hα) (mul_le_mul_of_nonneg_left h2b' hβ)
  · -- Convexity in `lam ∈ [iv.lo, iv.hi]` and `a ∈ [1, 3650]`!
    unfold evalEndpointDelta at hd1Lo hd1Hi hd2Lo hd2Hi
    dsimp only at hd1Lo hd1Hi hd2Lo hd2Hi
    rw [← cofactorLossDirect_eq_sum] at hd1Lo hd1Hi hd2Lo hd2Hi
    set W_cur : ℕ := iv.s * T7000 - iv.c * lam
    set W_lo : ℕ := iv.s * T7000 - iv.c * iv.lo
    set W_hi : ℕ := iv.s * T7000 - iv.c * iv.hi
    have hW_cur_Z : (W_cur : ℤ) = (iv.s : ℤ) * T7000 - (iv.c : ℤ) * lam := by
      have : iv.c * lam ≤ iv.s * T7000 := by
        have := Nat.mul_le_mul_left iv.c hiv_hi; omega
      dsimp only [W_cur]; omega
    have hW_lo_Z : (W_lo : ℤ) = (iv.s : ℤ) * T7000 - (iv.c : ℤ) * iv.lo := by
      have : iv.c * iv.lo ≤ iv.s * T7000 := by
        have := Nat.mul_le_mul_left iv.c hlo_hi; omega
      dsimp only [W_lo]; omega
    have hW_hi_Z : (W_hi : ℤ) = (iv.s : ℤ) * T7000 - (iv.c : ℤ) * iv.hi := by
      dsimp only [W_hi]; omega
    -- Rewrite all 4 endpoint hypotheses as `evalAt(a_end, x_end) > 0`
    let F (a0 : ℕ) (mc0 top0 : ℤ) (b_val : ℕ) (x : ℕ) : ℤ :=
      (A_BIG + 1 : ℤ) * ((((iv.s * T7000 - iv.c * x : ℕ) : ℤ)) * yR - b7000 * yN + yI0) -
        (((A_BIG + 1 : ℕ) : ℤ) - a0) *
          (pR * ((((iv.s * T7000 - iv.c * x : ℕ) : ℤ)) - x + 3 * mHi) - b7000 * pN + pI0 +
            cofactorLossDirect D2 w2 u2 d r (iv.s * T7000 - iv.c * x) x) -
        (((n7000 - T7000 : ℕ) : ℤ) * mc0 + (T7000 : ℤ) * top0 + (x : ℤ) * (b_val : ℤ)) - mHi * fee
    have hconv_loss :
        ((iv.hi : ℤ) - iv.lo) * cofactorLossDirect D2 w2 u2 d r W_cur lam ≤
        ((iv.hi : ℤ) - lam) * cofactorLossDirect D2 w2 u2 d r W_lo iv.lo +
        ((lam : ℤ) - iv.lo) * cofactorLossDirect D2 w2 u2 d r W_hi iv.hi := by
      unfold cofactorLossDirect
      dsimp only
      set mult : ℤ := (((w2 + 1 - min u2 (w2 / 2)) * (min u2 (w2 / 2) + 1) : ℕ) : ℤ)
      have hmult_nn : 0 ≤ mult := by positivity
      have hsum_conv :
          ((iv.hi : ℤ) - iv.lo) * ∑ q ∈ Finset.range (D2 + 1),
              max (0 : ℤ) (((b7000 + mLo : ℕ) : ℤ) * q + lam - W_cur + ((d + r : ℤ) - L_BIG) * mLo) ≤
          ((iv.hi : ℤ) - lam) * ∑ q ∈ Finset.range (D2 + 1),
              max (0 : ℤ) (((b7000 + mLo : ℕ) : ℤ) * q + iv.lo - W_lo + ((d + r : ℤ) - L_BIG) * mLo) +
          ((lam : ℤ) - iv.lo) * ∑ q ∈ Finset.range (D2 + 1),
              max (0 : ℤ) (((b7000 + mLo : ℕ) : ℤ) * q + iv.hi - W_hi + ((d + r : ℤ) - L_BIG) * mLo) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun q _ => ?_
        have hlin_q :
            ((iv.hi : ℤ) - iv.lo) * (((b7000 + mLo : ℕ) : ℤ) * q + lam - W_cur + ((d + r : ℤ) - L_BIG) * mLo) =
            ((iv.hi : ℤ) - lam) * (((b7000 + mLo : ℕ) : ℤ) * q + iv.lo - W_lo + ((d + r : ℤ) - L_BIG) * mLo) +
            ((lam : ℤ) - iv.lo) * (((b7000 + mLo : ℕ) : ℤ) * q + iv.hi - W_hi + ((d + r : ℤ) - L_BIG) * mLo) := by
          rw [hW_cur_Z, hW_lo_Z, hW_hi_Z]; ring
        have h1 : 0 ≤ (iv.hi : ℤ) - lam := by omega
        have h2 : 0 ≤ (lam : ℤ) - iv.lo := by omega
        rcases le_total 0 (((b7000 + mLo : ℕ) : ℤ) * q + lam - W_cur + ((d + r : ℤ) - L_BIG) * mLo) with hpos | hneg
        · rw [max_eq_right hpos, hlin_q]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) h2)
        · rw [max_eq_left hneg, mul_zero]
          exact add_nonneg (mul_nonneg h1 (le_max_left _ _)) (mul_nonneg h2 (le_max_left _ _))
      have hmul := mul_le_mul_of_nonneg_left hsum_conv hmult_nn
      calc ((iv.hi : ℤ) - iv.lo) * (mult * _)
          = mult * (((iv.hi : ℤ) - iv.lo) * _) := by ring
        _ ≤ mult * _ := hmul
        _ = _ := by ring
    have hF_convex : ∀ (a0 : ℕ) (mc0 top0 : ℤ) (b_val : ℕ),
        (0 : ℤ) ≤ ((A_BIG + 1 : ℕ) : ℤ) - (a0 : ℤ) →
        0 < F a0 mc0 top0 b_val iv.lo → 0 < F a0 mc0 top0 b_val iv.hi →
        0 < F a0 mc0 top0 b_val lam := by
      intro a0 mc0 top0 b_val hpc_nn hlo hhi
      by_cases heq : iv.lo = iv.hi
      · have : lam = iv.lo := by omega
        rw [this]; exact hlo
      · have hspan : (0 : ℤ) < (iv.hi : ℤ) - iv.lo := by omega
        have hmul_loss := mul_le_mul_of_nonneg_left hconv_loss hpc_nn
        have hcomb :
            ((iv.hi : ℤ) - lam) * F a0 mc0 top0 b_val iv.lo +
            ((lam : ℤ) - iv.lo) * F a0 mc0 top0 b_val iv.hi ≤
            ((iv.hi : ℤ) - iv.lo) * F a0 mc0 top0 b_val lam := by
          dsimp only [F]
          have hdiff :
              ((iv.hi : ℤ) - iv.lo) *
                ((A_BIG + 1 : ℤ) * ((W_cur : ℤ) * yR - b7000 * yN + yI0) -
                  (((A_BIG + 1 : ℕ) : ℤ) - a0) *
                    (pR * ((W_cur : ℤ) - lam + 3 * mHi) - b7000 * pN + pI0 +
                      cofactorLossDirect D2 w2 u2 d r W_cur lam) -
                  (((n7000 - T7000 : ℕ) : ℤ) * mc0 + (T7000 : ℤ) * top0 + (lam : ℤ) * (b_val : ℤ)) - mHi * fee) -
              (((iv.hi : ℤ) - lam) *
                ((A_BIG + 1 : ℤ) * ((W_lo : ℤ) * yR - b7000 * yN + yI0) -
                  (((A_BIG + 1 : ℕ) : ℤ) - a0) *
                    (pR * ((W_lo : ℤ) - iv.lo + 3 * mHi) - b7000 * pN + pI0 +
                      cofactorLossDirect D2 w2 u2 d r W_lo iv.lo) -
                  (((n7000 - T7000 : ℕ) : ℤ) * mc0 + (T7000 : ℤ) * top0 + (iv.lo : ℤ) * (b_val : ℤ)) - mHi * fee) +
               ((lam : ℤ) - iv.lo) *
                ((A_BIG + 1 : ℤ) * ((W_hi : ℤ) * yR - b7000 * yN + yI0) -
                  (((A_BIG + 1 : ℕ) : ℤ) - a0) *
                    (pR * ((W_hi : ℤ) - iv.hi + 3 * mHi) - b7000 * pN + pI0 +
                      cofactorLossDirect D2 w2 u2 d r W_hi iv.hi) -
                  (((n7000 - T7000 : ℕ) : ℤ) * mc0 + (T7000 : ℤ) * top0 + (iv.hi : ℤ) * (b_val : ℤ)) - mHi * fee)) =
              (((A_BIG + 1 : ℕ) : ℤ) - a0) *
                (((iv.hi : ℤ) - lam) * cofactorLossDirect D2 w2 u2 d r W_lo iv.lo +
                 ((lam : ℤ) - iv.lo) * cofactorLossDirect D2 w2 u2 d r W_hi iv.hi) -
              (((A_BIG + 1 : ℕ) : ℤ) - a0) *
                (((iv.hi : ℤ) - iv.lo) * cofactorLossDirect D2 w2 u2 d r W_cur lam) := by
            rw [hW_cur_Z, hW_lo_Z, hW_hi_Z]; ring
          have hnn : 0 ≤
              (((A_BIG + 1 : ℕ) : ℤ) - a0) *
                (((iv.hi : ℤ) - lam) * cofactorLossDirect D2 w2 u2 d r W_lo iv.lo +
                 ((lam : ℤ) - iv.lo) * cofactorLossDirect D2 w2 u2 d r W_hi iv.hi) -
              (((A_BIG + 1 : ℕ) : ℤ) - a0) *
                (((iv.hi : ℤ) - iv.lo) * cofactorLossDirect D2 w2 u2 d r W_cur lam) := sub_nonneg.mpr hmul_loss
          exact sub_nonneg.mp (hdiff.symm ▸ hnn)
        have h1 : (0 : ℤ) ≤ (iv.hi : ℤ) - lam := by omega
        have h2 : (0 : ℤ) ≤ (lam : ℤ) - iv.lo := by omega
        have hrhs_pos : 0 < ((iv.hi : ℤ) - lam) * F a0 mc0 top0 b_val iv.lo +
            ((lam : ℤ) - iv.lo) * F a0 mc0 top0 b_val iv.hi := by
          by_cases hhh : lam = iv.hi
          · have h2p : (0 : ℤ) < (lam : ℤ) - iv.lo := by omega
            exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hlo.le) (mul_pos h2p hhi)
          · have h1p : (0 : ℤ) < (iv.hi : ℤ) - lam := by omega
            exact add_pos_of_pos_of_nonneg (mul_pos h1p hlo) (mul_nonneg h2 hhi.le)
        exact pos_of_mul_pos_right (lt_of_lt_of_le hrhs_pos hcomb) hspan.le
    have hF1_pos : 0 < F 1 mp1.1 mp1.2 iv.b0 lam :=
      hF_convex 1 mp1.1 mp1.2 iv.b0 (by decide) hd1Lo hd1Hi
    have hF2_pos : 0 < F aMax mp2.1 mp2.2 iv.b1 lam :=
      hF_convex aMax mp2.1 mp2.2 iv.b1 (by decide) hd2Lo hd2Hi
    have hGoal_eq :
        3649 * ((A_BIG + 1 : ℤ) * (((iv.s * T7000 - iv.c * lam : ℕ) : ℤ) * yR - b7000 * yN + yI0) -
            (((A_BIG + 1 : ℕ) : ℤ) - a) *
              (pR * (((iv.s * T7000 - iv.c * lam : ℕ) : ℤ) - lam + 3 * mHi) - b7000 * pN + pI0 +
                cofactorLossDirect D2 w2 u2 d r (iv.s * T7000 - iv.c * lam) lam) -
            mHi * fee) -
          (((n7000 - T7000 : ℕ) : ℤ) * (α * mp1.1 + β * mp2.1) + (T7000 : ℤ) * (α * mp1.2 + β * mp2.2) +
            (lam : ℤ) * (α * (iv.b0 : ℤ) + β * (iv.b1 : ℤ))) =
        α * F 1 mp1.1 mp1.2 iv.b0 lam + β * F aMax mp2.1 mp2.2 iv.b1 lam := by
      dsimp only [F, α, β, aMax]; ring
    rw [hGoal_eq]
    by_cases ha_eq : a = aMax
    · have hβp : 0 < β := by dsimp only [β, aMax] at *; omega
      exact add_pos_of_nonneg_of_pos (mul_nonneg hα hF1_pos.le) (mul_pos hβp hF2_pos)
    · have hαp : 0 < α := by dsimp only [α, aMax] at *; omega
      exact add_pos_of_pos_of_nonneg (mul_pos hαp hF1_pos) (mul_nonneg hβ hF2_pos.le)

end Koala7000.Anchor25QMinorCert
