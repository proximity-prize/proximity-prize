import ProximityPrize.SubmissionLower.Anchor25QCertL0a
import ProximityPrize.SubmissionLower.Anchor25QCertL0b
import ProximityPrize.SubmissionLower.Anchor25QCertH0a
import ProximityPrize.SubmissionLower.Anchor25QCertH0b
import ProximityPrize.SubmissionLower.Anchor25QCertU0a
import ProximityPrize.SubmissionLower.Anchor25QCertU0b
import ProximityPrize.SubmissionLower.Anchor25QCertGroup0
import ProximityPrize.SubmissionLower.Anchor25QCertGroup1
import ProximityPrize.SubmissionLower.Anchor25QCertGroup2
import ProximityPrize.SubmissionLower.Anchor25QCertGroup3
import ProximityPrize.SubmissionLower.Anchor25QCertGroup4
import ProximityPrize.SubmissionLower.Anchor25QCertGroup5
import ProximityPrize.SubmissionLower.Anchor25QCertGroup6
import ProximityPrize.SubmissionLower.Anchor25QCertGroup7
import ProximityPrize.SubmissionLower.Anchor25QCertGroup8
import ProximityPrize.SubmissionLower.Anchor25QCertGroup9
import ProximityPrize.SubmissionLower.Anchor25QCertGroup10
import ProximityPrize.SubmissionLower.Anchor25QCertGroup11
import ProximityPrize.SubmissionLower.Anchor25QCertGroup12
import ProximityPrize.SubmissionLower.Anchor25QCertGroup13
import ProximityPrize.SubmissionLower.Anchor25QCertGroup14
import ProximityPrize.SubmissionLower.Anchor25QCertGroup15
import ProximityPrize.SubmissionLower.Anchor25QCertGroup16
import ProximityPrize.SubmissionLower.Anchor25QCertGroup17
import ProximityPrize.SubmissionLower.Anchor25QCertGroup18
import ProximityPrize.SubmissionLower.Anchor25QCertGroup19
import ProximityPrize.SubmissionLower.Anchor25QCertGroup20
import ProximityPrize.SubmissionLower.Anchor25QCertGroup21
import ProximityPrize.SubmissionLower.Anchor25QCertGroup22
import ProximityPrize.SubmissionLower.Anchor25QCertGroup23
import ProximityPrize.SubmissionLower.Anchor25QCertGroup24
import ProximityPrize.SubmissionLower.Anchor25QCertGroup25
import ProximityPrize.SubmissionLower.Anchor25QCertGroup26
import ProximityPrize.SubmissionLower.Anchor25QCertGroup27
import ProximityPrize.SubmissionLower.Anchor25QCertGroup28
import ProximityPrize.SubmissionLower.Anchor25QCertGroup29
import ProximityPrize.SubmissionLower.Anchor25QCertGroup30
import ProximityPrize.SubmissionLower.Anchor25QCertGroup31
import ProximityPrize.SubmissionLower.Anchor25QCertGroup32
import ProximityPrize.SubmissionLower.Anchor25QCertGroup33
import ProximityPrize.SubmissionLower.Anchor25QCertGroup34
import ProximityPrize.SubmissionLower.Anchor25QCertGroup35
import ProximityPrize.SubmissionLower.Anchor25QCertEarly
import ProximityPrize.SubmissionLower.Anchor25QCertLate
import ProximityPrize.SubmissionLower.Anchor25QCertCore

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Anchor25QCert

open Finset
open Koala7000.TriNodeRank (triLayerCount triLayerIndex triCount triDegreeSum triIndexSum
  triDegSqSum triLayerRank triRank)
open scoped BigOperators

theorem lookupProfileLo_ok {d r h : ℕ} (hh1 : 1 ≤ h) (hh4 : h ≤ 4)
    (hr1 : 2 * h ≤ r) (hr9 : r ≤ 9) (hd1 : r - h ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d r h ivs = true := by
  match h, r with
  | 1, 2 =>
    by_cases h7 : d ≤ 7
    · exact groupLo_2_1_a_ok d hd1 h7
    · exact groupLo_2_1_b_ok d (by omega) hd2
  | 1, 3 => exact groupLo_3_1_ok d hd1 hd2
  | 1, 4 => exact groupLo_4_1_ok d hd1 hd2
  | 1, 5 => exact groupLo_5_1_ok d hd1 hd2
  | 1, 6 => exact groupLo_6_1_ok d hd1 hd2
  | 1, 7 => exact groupLo_7_1_ok d hd1 hd2
  | 1, 8 => exact groupLo_8_1_ok d hd1 hd2
  | 1, 9 => exact groupLo_9_1_ok d hd1 hd2
  | 2, 4 => exact groupLo_4_2_ok d hd1 hd2
  | 2, 5 => exact groupLo_5_2_ok d hd1 hd2
  | 2, 6 => exact groupLo_6_2_ok d hd1 hd2
  | 2, 7 => exact groupLo_7_2_ok d hd1 hd2
  | 2, 8 => exact groupLo_8_2_ok d hd1 hd2
  | 2, 9 => exact groupLo_9_2_ok d hd1 hd2
  | 3, 6 => exact groupLo_6_3_ok d hd1 hd2
  | 3, 7 => exact groupLo_7_3_ok d hd1 hd2
  | 3, 8 => exact groupLo_8_3_ok d hd1 hd2
  | 3, 9 => exact groupLo_9_3_ok d hd1 hd2
  | 4, 8 => exact groupLo_8_4_ok d hd1 hd2
  | 4, 9 => exact groupLo_9_4_ok d hd1 hd2
  | 0, _ => omega
  | _ + 5, _ => omega
  | 1, 0 | 1, 1 | 1, _ + 10 => omega
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, _ + 10 => omega
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, _ + 10 => omega
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7 | 4, _ + 10 => omega

theorem lookupProfileHi_ok {d r h : ℕ} (hh1 : 1 ≤ h) (hh4 : h ≤ 5)
    (hr1 : 2 * h ≤ r) (hr9 : r ≤ 11) (hd1 : r - h ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileCanon true d r h ivs = true := by
  match h, r with
  | 1, 2 =>
    by_cases h7 : d ≤ 7
    · exact groupHi_2_1_a_ok d hd1 h7
    · exact groupHi_2_1_b_ok d (by omega) hd2
  | 1, 3 => exact groupHi_3_1_ok d hd1 hd2
  | 1, 4 => exact groupHi_4_1_ok d hd1 hd2
  | 1, 5 => exact groupHi_5_1_ok d hd1 hd2
  | 1, 6 => exact groupHi_6_1_ok d hd1 hd2
  | 1, 7 => exact groupHi_7_1_ok d hd1 hd2
  | 1, 8 => exact groupHi_8_1_ok d hd1 hd2
  | 1, 9 => exact groupHi_9_1_ok d hd1 hd2
  | 1, 10 => exact groupHi_10_1_ok d hd1 hd2
  | 1, 11 => exact groupHi_11_1_ok d hd1 hd2
  | 2, 4 => exact groupHi_4_2_ok d hd1 hd2
  | 2, 5 => exact groupHi_5_2_ok d hd1 hd2
  | 2, 6 => exact groupHi_6_2_ok d hd1 hd2
  | 2, 7 => exact groupHi_7_2_ok d hd1 hd2
  | 2, 8 => exact groupHi_8_2_ok d hd1 hd2
  | 2, 9 => exact groupHi_9_2_ok d hd1 hd2
  | 2, 10 => exact groupHi_10_2_ok d hd1 hd2
  | 2, 11 => exact groupHi_11_2_ok d hd1 hd2
  | 3, 6 => exact groupHi_6_3_ok d hd1 hd2
  | 3, 7 => exact groupHi_7_3_ok d hd1 hd2
  | 3, 8 => exact groupHi_8_3_ok d hd1 hd2
  | 3, 9 => exact groupHi_9_3_ok d hd1 hd2
  | 3, 10 => exact groupHi_10_3_ok d hd1 hd2
  | 3, 11 => exact groupHi_11_3_ok d hd1 hd2
  | 4, 8 => exact groupHi_8_4_ok d hd1 hd2
  | 4, 9 => exact groupHi_9_4_ok d hd1 hd2
  | 4, 10 => exact groupHi_10_4_ok d hd1 hd2
  | 4, 11 => exact groupHi_11_4_ok d hd1 hd2
  | 5, 10 => exact groupHi_10_5_ok d hd1 hd2
  | 5, 11 => exact groupHi_11_5_ok d hd1 hd2
  | 0, _ => omega
  | _ + 6, _ => omega
  | 1, 0 | 1, 1 | 1, _ + 12 => omega
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, _ + 12 => omega
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, _ + 12 => omega
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7 | 4, _ + 12 => omega
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6 | 5, 7 | 5, 8 | 5, 9 | 5, _ + 12 => omega

theorem lookupProfileUp_ok {d r h : ℕ} (hh1 : 1 ≤ h) (hh4 : h ≤ 5)
    (hr1 : 2 * h ≤ r) (hr9 : r ≤ 11) (hd1 : r - h ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d r h ivs = true := by
  match h, r with
  | 1, 2 =>
    by_cases h7 : d ≤ 7
    · exact groupUp_2_1_a_ok d hd1 h7
    · exact groupUp_2_1_b_ok d (by omega) hd2
  | 1, 3 => exact groupUp_3_1_ok d hd1 hd2
  | 1, 4 => exact groupUp_4_1_ok d hd1 hd2
  | 1, 5 => exact groupUp_5_1_ok d hd1 hd2
  | 1, 6 => exact groupUp_6_1_ok d hd1 hd2
  | 1, 7 => exact groupUp_7_1_ok d hd1 hd2
  | 1, 8 => exact groupUp_8_1_ok d hd1 hd2
  | 1, 9 => exact groupUp_9_1_ok d hd1 hd2
  | 1, 10 => exact groupUp_10_1_ok d hd1 hd2
  | 1, 11 => exact groupUp_11_1_ok d hd1 hd2
  | 2, 4 => exact groupUp_4_2_ok d hd1 hd2
  | 2, 5 => exact groupUp_5_2_ok d hd1 hd2
  | 2, 6 => exact groupUp_6_2_ok d hd1 hd2
  | 2, 7 => exact groupUp_7_2_ok d hd1 hd2
  | 2, 8 => exact groupUp_8_2_ok d hd1 hd2
  | 2, 9 => exact groupUp_9_2_ok d hd1 hd2
  | 2, 10 => exact groupUp_10_2_ok d hd1 hd2
  | 2, 11 => exact groupUp_11_2_ok d hd1 hd2
  | 3, 6 => exact groupUp_6_3_ok d hd1 hd2
  | 3, 7 => exact groupUp_7_3_ok d hd1 hd2
  | 3, 8 => exact groupUp_8_3_ok d hd1 hd2
  | 3, 9 => exact groupUp_9_3_ok d hd1 hd2
  | 3, 10 => exact groupUp_10_3_ok d hd1 hd2
  | 3, 11 => exact groupUp_11_3_ok d hd1 hd2
  | 4, 8 => exact groupUp_8_4_ok d hd1 hd2
  | 4, 9 => exact groupUp_9_4_ok d hd1 hd2
  | 4, 10 => exact groupUp_10_4_ok d hd1 hd2
  | 4, 11 => exact groupUp_11_4_ok d hd1 hd2
  | 5, 10 => exact groupUp_10_5_ok d hd1 hd2
  | 5, 11 => exact groupUp_11_5_ok d hd1 hd2
  | 0, _ => omega
  | _ + 6, _ => omega
  | 1, 0 | 1, 1 | 1, _ + 12 => omega
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, _ + 12 => omega
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, _ + 12 => omega
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7 | 4, _ + 12 => omega
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6 | 5, 7 | 5, 8 | 5, 9 | 5, _ + 12 => omega

/-! ### 2. Pure-`ℤ` Interpolation Helpers (`evalMaxPair`, `evalBonus1`, `evalBonus2`, Convexity) -/

private lemma evalMaxPair_spec (yB yT pB pT : BTree ℕ) (D_bk w_bk A_bk D2 w2 d r s c a beta : ℕ) :
    let (mc, top) := evalMaxPair yB yT pB pT D_bk w_bk A_bk D2 w2 d r s c a beta
    0 ≤ mc ∧ 0 ≤ top ∧
    ∀ v ≤ d + r,
      let fv := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a v
      fv ≤ mc ∧ fv - (beta : ℤ) * (v : ℤ) ≤ top := by
  unfold evalMaxPair
  dsimp only
  suffices ∀ (m : ℕ) (mc0 top0 : ℤ), 0 ≤ mc0 → 0 ≤ top0 →
      let res := evalMaxPair.loopV yB yT pB pT D_bk w_bk A_bk D2 w2 s c a beta m mc0 top0
      mc0 ≤ res.1 ∧ top0 ≤ res.2 ∧
      ∀ v < m,
        let fv := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a v
        fv ≤ res.1 ∧ fv - (beta : ℤ) * (v : ℤ) ≤ res.2 by
    obtain ⟨h1, h2, h3⟩ := this (d + r + 1) 0 0 le_rfl le_rfl
    exact ⟨h1, h2, fun v hv => h3 v (by omega)⟩
  intro m
  induction m with
  | zero => intro mc0 top0 _ _; exact ⟨le_rfl, le_rfl, fun _ hv => by omega⟩
  | succ m ih =>
    intro mc0 top0 hmc0 htop0
    unfold evalMaxPair.loopV; dsimp only
    set fv := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a m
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

private lemma evalBonus1_spec (yB yT pB pT : BTree ℕ) (D_bk w_bk A_bk D2 w2 d r s c a : ℕ)
    (hdr : 2 ≤ d + r) :
    let b := evalBonus1 yB yT pB pT D_bk w_bk A_bk D2 w2 d r s c a
    let fv := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a
    0 ≤ b.1 ∧ 0 ≤ b.2 ∧
    (∀ v ≤ d + r, fv v ≤ b.1) ∧
    fv 0 + 2 * b.2 ≤ b.1 ∧ fv 1 + 2 * b.2 ≤ b.1 ∧ fv 2 + b.2 ≤ b.1 := by
  unfold evalBonus1
  dsimp only
  have hmp := evalMaxPair_spec yB yT pB pT D_bk w_bk A_bk D2 w2 d r s c a 0
  set mc := (evalMaxPair yB yT pB pT D_bk w_bk A_bk D2 w2 d r s c a 0).1
  set fv := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a
  have hmc_nn : 0 ≤ mc := hmp.1
  have hbd : ∀ v ≤ d + r, fv v ≤ mc := fun v hv => (hmp.2.2 v hv).1
  have h0 : fv 0 ≤ mc := hbd 0 (by omega)
  have h1 : fv 1 ≤ mc := hbd 1 (by omega)
  have h2 : fv 2 ≤ mc := hbd 2 (by omega)
  set eta := max 0 (min ((mc - fv 0) / 2) (min ((mc - fv 1) / 2) (mc - fv 2)))
  refine ⟨hmc_nn, le_max_left _ _, hbd, ?_, ?_, ?_⟩
  · have hle : eta ≤ (mc - fv 0) / 2 ∨ eta = 0 := by
      dsimp only [eta]; rcases le_total 0 (min ((mc - fv 0) / 2) (min ((mc - fv 1) / 2) (mc - fv 2))) with h | h
      · left; rw [max_eq_right h]; exact min_le_left _ _
      · right; exact max_eq_left h
    rcases hle with h | h <;> omega
  · have hle : eta ≤ (mc - fv 1) / 2 ∨ eta = 0 := by
      dsimp only [eta]; rcases le_total 0 (min ((mc - fv 0) / 2) (min ((mc - fv 1) / 2) (mc - fv 2))) with h | h
      · left; rw [max_eq_right h]; exact (min_le_right _ _).trans (min_le_left _ _)
      · right; exact max_eq_left h
    rcases hle with h | h <;> omega
  · have hle : eta ≤ mc - fv 2 ∨ eta = 0 := by
      dsimp only [eta]; rcases le_total 0 (min ((mc - fv 0) / 2) (min ((mc - fv 1) / 2) (mc - fv 2))) with h | h
      · left; rw [max_eq_right h]; exact (min_le_right _ _).trans (min_le_right _ _)
      · right; exact max_eq_left h
    rcases hle with h | h <;> omega

private lemma evalBonus2_spec (yB yT pB pT : BTree ℕ) (D_bk w_bk A_bk D2 w2 d r s c a : ℕ)
    (hdr : 3 ≤ d + r) :
    let b := evalBonus2 yB yT pB pT D_bk w_bk A_bk D2 w2 d r s c a
    let fv := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a
    0 ≤ b.1 ∧ 0 ≤ b.2.1 ∧ 0 ≤ b.2.2 ∧
    (∀ v ≤ d + r, fv v ≤ b.1) ∧
    fv 0 + 3 * b.2.1 ≤ b.1 ∧ fv 1 + 3 * b.2.1 ≤ b.1 ∧ fv 2 + 2 * b.2.1 ≤ b.1 ∧ fv 3 + b.2.1 ≤ b.1 ∧
    fv 0 + 2 * b.2.2 ≤ b.1 ∧ fv 1 + 2 * b.2.2 ≤ b.1 ∧ fv 2 + 2 * b.2.2 ≤ b.1 ∧ fv 3 + b.2.2 ≤ b.1 := by
  unfold evalBonus2
  dsimp only
  have hmp := evalMaxPair_spec yB yT pB pT D_bk w_bk A_bk D2 w2 d r s c a 0
  set mc := (evalMaxPair yB yT pB pT D_bk w_bk A_bk D2 w2 d r s c a 0).1
  set fv := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a
  have hmc_nn : 0 ≤ mc := hmp.1
  have hbd : ∀ v ≤ d + r, fv v ≤ mc := fun v hv => (hmp.2.2 v hv).1
  have h0 : fv 0 ≤ mc := hbd 0 (by omega)
  have h1 : fv 1 ≤ mc := hbd 1 (by omega)
  have h2 : fv 2 ≤ mc := hbd 2 (by omega)
  have h3 : fv 3 ≤ mc := hbd 3 (by omega)
  set etaA := max 0 (min ((mc - fv 0) / 3) (min ((mc - fv 1) / 3) (min ((mc - fv 2) / 2) (mc - fv 3))))
  set etaF := max 0 (min ((mc - fv 0) / 2) (min ((mc - fv 1) / 2) (min ((mc - fv 2) / 2) (mc - fv 3))))
  have hA : etaA = 0 ∨ (etaA ≤ (mc - fv 0) / 3 ∧ etaA ≤ (mc - fv 1) / 3 ∧ etaA ≤ (mc - fv 2) / 2 ∧ etaA ≤ mc - fv 3) := by
    dsimp only [etaA]
    rcases le_total 0 (min ((mc - fv 0) / 3) (min ((mc - fv 1) / 3) (min ((mc - fv 2) / 2) (mc - fv 3)))) with h | h
    · right; rw [max_eq_right h]
      exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    · left; exact max_eq_left h
  have hF : etaF = 0 ∨ (etaF ≤ (mc - fv 0) / 2 ∧ etaF ≤ (mc - fv 1) / 2 ∧ etaF ≤ (mc - fv 2) / 2 ∧ etaF ≤ mc - fv 3) := by
    dsimp only [etaF]
    rcases le_total 0 (min ((mc - fv 0) / 2) (min ((mc - fv 1) / 2) (min ((mc - fv 2) / 2) (mc - fv 3)))) with h | h
    · right; rw [max_eq_right h]
      exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    · left; exact max_eq_left h
  refine ⟨hmc_nn, le_max_left _ _, le_max_left _ _, hbd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rcases hA with hA0 | ⟨hA0, hA1, hA2, hA3⟩ <;> rcases hF with hF0 | ⟨hF0, hF1, hF2, hF3⟩ <;> omega)

private lemma max_zero_sub_convex {lo hi x : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi) (K : ℤ) :
    ((hi : ℤ) - lo) * max (0 : ℤ) ((x : ℤ) - K) ≤
    ((hi : ℤ) - x) * max (0 : ℤ) ((lo : ℤ) - K) + ((x : ℤ) - lo) * max (0 : ℤ) ((hi : ℤ) - K) := by
  have h1 : (0 : ℤ) ≤ (hi : ℤ) - x := by omega
  have h2 : (0 : ℤ) ≤ (x : ℤ) - lo := by omega
  rcases le_total 0 ((x : ℤ) - K) with hpos | hneg
  · rw [max_eq_right hpos]
    have hlin : ((hi : ℤ) - lo) * ((x : ℤ) - K) =
        ((hi : ℤ) - x) * ((lo : ℤ) - K) + ((x : ℤ) - lo) * ((hi : ℤ) - K) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h1)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) h2)
  · rw [max_eq_left hneg, mul_zero]
    exact add_nonneg (mul_nonneg h1 (le_max_left _ _)) (mul_nonneg h2 (le_max_left _ _))

private lemma evalMcost_convex {mLo bonusMode beta lo hi x : ℕ} {p1 p2 p3 : ℤ}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) :
    ((hi : ℤ) - lo) * evalMcost mLo bonusMode beta p1 p2 p3 x ≤
    ((hi : ℤ) - x) * evalMcost mLo bonusMode beta p1 p2 p3 lo +
    ((x : ℤ) - lo) * evalMcost mLo bonusMode beta p1 p2 p3 hi := by
  have h1 : (0 : ℤ) ≤ (hi : ℤ) - x := by omega
  have h2 : (0 : ℤ) ≤ (x : ℤ) - lo := by omega
  match bonusMode with
  | 0 =>
    simp only [evalMcost]
    exact le_of_eq (by ring)
  | 1 =>
    simp only [evalMcost]
    have hc := mul_le_mul_of_nonneg_left (max_zero_sub_convex hlo hhi ((b7014 : ℤ) - 2)) hp2
    have hlin : ((hi : ℤ) - lo) * ((n7014 : ℤ) * p1 - p2 * ((n7014 + T7014 : ℕ) : ℤ)) =
        ((hi : ℤ) - x) * ((n7014 : ℤ) * p1 - p2 * ((n7014 + T7014 : ℕ) : ℤ)) +
        ((x : ℤ) - lo) * ((n7014 : ℤ) * p1 - p2 * ((n7014 + T7014 : ℕ) : ℤ)) := by ring
    have heq : ∀ z : ℕ, (z : ℤ) - (b7014 : ℤ) + 2 = (z : ℤ) - ((b7014 : ℤ) - 2) := fun z => by ring
    simp only [heq]
    nlinarith
  | bonusMode + 2 =>
    simp only [evalMcost]
    have hcA := mul_le_mul_of_nonneg_left (max_zero_sub_convex hlo hhi ((b7014 : ℤ) - 2)) hp2
    have hcF := mul_le_mul_of_nonneg_left (max_zero_sub_convex hlo hhi (3 * (b7014 : ℤ) - 2 + (mLo : ℤ))) hp3
    have heqA : ∀ z : ℕ, (z : ℤ) - (b7014 : ℤ) + 2 = (z : ℤ) - ((b7014 : ℤ) - 2) := fun z => by ring
    have heqF : ∀ z : ℕ, (z : ℤ) - 3 * (b7014 : ℤ) + 2 - (mLo : ℤ) =
        (z : ℤ) - (3 * (b7014 : ℤ) - 2 + (mLo : ℤ)) := fun z => by ring
    simp only [heqA, heqF]
    set aLo := p2 * (max (0 : ℤ) ((lo : ℤ) - ((b7014 : ℤ) - 2)) - ((n7014 + 2 * T7014 : ℕ) : ℤ))
    set aHi := p2 * (max (0 : ℤ) ((hi : ℤ) - ((b7014 : ℤ) - 2)) - ((n7014 + 2 * T7014 : ℕ) : ℤ))
    set aX  := p2 * (max (0 : ℤ) ((x  : ℤ) - ((b7014 : ℤ) - 2)) - ((n7014 + 2 * T7014 : ℕ) : ℤ))
    set fLo := p3 * (max (0 : ℤ) ((lo : ℤ) - (3 * (b7014 : ℤ) - 2 + (mLo : ℤ))) - ((2 * T7014 : ℕ) : ℤ))
    set fHi := p3 * (max (0 : ℤ) ((hi : ℤ) - (3 * (b7014 : ℤ) - 2 + (mLo : ℤ))) - ((2 * T7014 : ℕ) : ℤ))
    set fX  := p3 * (max (0 : ℤ) ((x  : ℤ) - (3 * (b7014 : ℤ) - 2 + (mLo : ℤ))) - ((2 * T7014 : ℕ) : ℤ))
    have hA_conv : ((hi : ℤ) - lo) * aX ≤ ((hi : ℤ) - x) * aLo + ((x : ℤ) - lo) * aHi := by
      dsimp only [aX, aLo, aHi]; nlinarith
    have hF_conv : ((hi : ℤ) - lo) * fX ≤ ((hi : ℤ) - x) * fLo + ((x : ℤ) - lo) * fHi := by
      dsimp only [fX, fLo, fHi]; nlinarith
    have hmax_conv : ((hi : ℤ) - lo) * max aX fX ≤
        ((hi : ℤ) - x) * max aLo fLo + ((x : ℤ) - lo) * max aHi fHi := by
      rcases le_total aX fX with hle | hle
      · rw [max_eq_right hle]
        exact hF_conv.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h1)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h2))
      · rw [max_eq_left hle]
        exact hA_conv.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) h2))
    nlinarith

private lemma find_interval_in_list {mLo mHi hMax : ℕ} {allowBonus : Bool} {D_t w_t u_t A_t : ℕ}
    {yTbl pTbl : ℕ → BTree ℕ × BTree ℕ} {ySt pSt : ℕ → ℕ × ℕ × ℕ × ℕ}
    {d r h start lam : ℕ} {ivs : List AQInterval}
    (hok : checkIntervalListCore mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl pTbl ySt pSt d r h start ivs = true)
    (hlo : start ≤ lam) (hhi : lam ≤ hMax) :
    ∃ iv : AQInterval, iv.lo ≤ lam ∧ lam ≤ iv.hi ∧
      checkIntervalCore mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl pTbl ySt pSt d r h iv.lo iv = true := by
  induction ivs generalizing start with
  | nil =>
    simp [checkIntervalListCore] at hok; omega
  | cons iv rest ih =>
    simp only [checkIntervalListCore, Bool.and_eq_true] at hok
    have hiv := hok.1
    have hlo_eq : iv.lo = start := by
      unfold checkIntervalCore at hiv
      dsimp only at hiv
      by_cases h1 : (!Nat.ble (iv.bankIdx + 1) NUM_BANKS) = true
      · rw [if_pos h1] at hiv; simp at hiv
      · rw [if_neg h1] at hiv
        split_ifs at hiv with h2
        simp [Bool.not_eq_true'] at h2
        exact h2.2.1.1.1.2
    by_cases hle : lam ≤ iv.hi
    · refine ⟨iv, by omega, hle, ?_⟩
      rwa [hlo_eq]
    · exact ih hok.2 (by omega)

/-! ### 3. Main Certified Multi-Bank Surplus Theorem (`cert_covers_lo` and `cert_covers_hi`) -/

/-- Certified multi-bank quotient witness for `(isHi, d, r, h, a, lam)`. -/
def CertWitness (m : ℕ) (isHi : Bool) (d r h a lam : ℕ) : Prop :=
  let mLo := if isHi then hiStart m d r h else mLoLo
  let mHi := if isHi then hiEnd m d r h else loEnd m d r h
  let hMax := if isHi then hMaxHi else hMaxLo
  let (D_t, w_t, u_t, A_t) := if isHi then tierBankHi m d r h else tierBankLo m d r h
  ∃ (bk : BankSpec) (s c bonusMode : ℕ) (mcNum p2Num p3Num : ℤ),
    bk.D ≤ D_t ∧ bk.w ≤ w_t ∧ bk.u ≤ u_t ∧ bk.A ≤ A_t ∧
    d ≤ bk.D ∧ r ≤ bk.w ∧ h ≤ bk.u ∧ bk.w ≤ bk.D ∧ bk.w - r ≤ bk.D - d ∧ aMax7014 ≤ bk.A ∧ bk.D ≤ bk.A ∧
    (bonusMode = 0 ∨ (isHi = true ∧ r = 2 ∧ h = 1 ∧
      ((bonusMode = 1 ∧ d ≤ 4) ∨ (bonusMode = 2 ∧ (d = 4 ∨ d = 5))))) ∧
    0 ≤ mcNum ∧ 0 ≤ p2Num ∧ 0 ≤ p3Num ∧
    0 < s * T7014 - c * lam ∧
    (s * T7014 - c * lam) + (bk.D + bk.w) * mHi + hMax < p7014 ∧
    (let D2 := bk.D - d; let w2 := bk.w - r; let u2 := bk.u - h
     let fv := fun v : ℕ =>
       let dep := s - c * v
       ((bk.A + 1 : ℕ) : ℤ) * (triRank dep bk.D bk.w bk.w bk.u : ℤ) -
       (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) * (triRank (dep - v) D2 w2 w2 u2 : ℤ)
     (∀ v ≤ d + r, 397 * fv v ≤ mcNum) ∧
     (bonusMode = 0 → ∀ v ≤ d + r, 397 * fv v - p3Num * (v : ℤ) ≤ p2Num) ∧
     (bonusMode = 1 →
       397 * fv 0 + 2 * p2Num ≤ mcNum ∧
       397 * fv 1 + 2 * p2Num ≤ mcNum ∧
       397 * fv 2 + p2Num ≤ mcNum) ∧
     (bonusMode = 2 →
       397 * fv 0 + 3 * p2Num ≤ mcNum ∧
       397 * fv 1 + 3 * p2Num ≤ mcNum ∧
       397 * fv 2 + 2 * p2Num ≤ mcNum ∧
       397 * fv 3 + p2Num ≤ mcNum ∧
       397 * fv 0 + 2 * p3Num ≤ mcNum ∧
       397 * fv 1 + 2 * p3Num ≤ mcNum ∧
       397 * fv 2 + 2 * p3Num ≤ mcNum ∧
       397 * fv 3 + p3Num ≤ mcNum)) ∧
    (let D2 := bk.D - d; let w2 := bk.w - r; let u2 := bk.u - h; let L_bk := bk.D + bk.w
     let yR : ℤ := triCount bk.D bk.w bk.w bk.u
     let yN : ℤ := triDegreeSum bk.D bk.w bk.w bk.u
     let yI0 : ℤ := triIndexSum bk.D bk.w bk.w bk.u
     let yJ : ℤ := triDegSqSum bk.D bk.w bk.w bk.u
     let pR : ℤ := triCount D2 w2 w2 u2
     let pN : ℤ := triDegreeSum D2 w2 w2 u2
     let pI0 : ℤ := triIndexSum D2 w2 w2 u2
     let fee : ℤ := max 0 (max
       ((bk.D : ℤ) * ((L_bk : ℤ) * yR - yN) - (D2 : ℤ) * (((L_bk - (d + r) : ℕ) : ℤ) * pR - pN))
       (yJ - ((bk.A + 1 - aMax7014 : ℕ) : ℤ) * pR))
     let W : ℕ := s * T7014 - c * lam
     let mcostNum : ℤ :=
       if bonusMode = 0 then ((n7014 - T7014 : ℕ) : ℤ) * mcNum + (T7014 : ℤ) * p2Num + (lam : ℤ) * p3Num
       else if bonusMode = 1 then
         (n7014 : ℤ) * mcNum + p2Num * (max (0 : ℤ) ((lam : ℤ) - b7014 + 2) - ((n7014 + T7014 : ℕ) : ℤ))
       else
         (n7014 : ℤ) * mcNum +
           max (p2Num * (max (0 : ℤ) ((lam : ℤ) - b7014 + 2) - ((n7014 + 2 * T7014 : ℕ) : ℤ)))
               (p3Num * (max (0 : ℤ) ((lam : ℤ) - 3 * b7014 + 2 - (mLo : ℤ)) - ((2 * T7014 : ℕ) : ℤ)))
     0 < 397 * (((bk.A + 1 : ℕ) : ℤ) * ((W : ℤ) * yR - b7014 * yN + yI0) -
           (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) *
             (pR * ((W : ℤ) - lam + 3 * (mHi : ℤ)) - b7014 * pN + pI0 +
               cofactorLossDirect L_bk mLo D2 w2 u2 d r W lam) -
           (mHi : ℤ) * fee) - mcostNum)

private theorem cert_covers_of_checkProfileCanon {m : ℕ} {isHi : Bool} {d r h a lam : ℕ}
    {ivs : List AQInterval}
    (hprof : checkProfileFor m isHi d r h ivs = true)
    (ha1 : 1 ≤ a) (ha2 : a ≤ aMax7014)
    (hlam1 : lamStartExact d r (if isHi then hiStart m d r h else mLoLo) (if isHi then hiEnd m d r h else loEnd m d r h) ≤ lam)
    (hlam2 : lam ≤ (if isHi then hMaxHi else hMaxLo)) :
    CertWitness m isHi d r h a lam := by
  unfold checkProfileFor at hprof
  unfold CertWitness
  dsimp only at hprof ⊢
  set mLo := if isHi then hiStart m d r h else mLoLo
  set mHi := if isHi then hiEnd m d r h else loEnd m d r h
  set hMax := if isHi then hMaxHi else hMaxLo
  set D_t := (if isHi then tierBankHi m d r h else tierBankLo m d r h).1
  set w_t := (if isHi then tierBankHi m d r h else tierBankLo m d r h).2.1
  set u_t := (if isHi then tierBankHi m d r h else tierBankLo m d r h).2.2.1
  set A_t := (if isHi then tierBankHi m d r h else tierBankLo m d r h).2.2.2
  obtain ⟨iv, hiv_lo, hiv_hi, hiv_ok⟩ := find_interval_in_list hprof hlam1 hlam2
  unfold checkIntervalCore at hiv_ok
  dsimp only at hiv_ok
  have hidx_bad : ¬ (!Nat.ble (iv.bankIdx + 1) NUM_BANKS) = true := by
    intro h1; rw [if_pos h1] at hiv_ok; simp at hiv_ok
  rw [if_neg hidx_bad] at hiv_ok
  have hidx_lt : iv.bankIdx < NUM_BANKS := by
    by_contra hge
    apply hidx_bad
    cases hb : Nat.ble (iv.bankIdx + 1) NUM_BANKS
    · rfl
    · have := Nat.ble_eq.mp hb; omega
  set bk := getBank iv.bankIdx
  have hda : bk.D ≤ bk.A := by
    dsimp only [bk]
    unfold getBank
    split <;> decide
  set L_bk := bk.D + bk.w
  set D2 := bk.D - d
  set w2 := bk.w - r
  set u2 := bk.u - h
  split_ifs at hiv_ok with hguard_bad
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hguard_bad
  rcases hguard_bad with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD_t, hw_t⟩, hu_t⟩, hA_t⟩, hd_bk⟩, hr_bk⟩, hh_bk⟩, hwD_bk⟩, hwD2⟩, haM_bk⟩, hbonus_ok⟩,
    ⟨⟨⟨⟨hs_le, _⟩, hlo_hi⟩, hW_hi⟩, hW_lo⟩⟩
  have hbonus_prop :
      iv.bonusMode = 0 ∨ (isHi = true ∧ r = 2 ∧ h = 1 ∧
        ((iv.bonusMode = 1 ∧ d ≤ 4) ∨ (iv.bonusMode = 2 ∧ (d = 4 ∨ d = 5)))) := by
    match hbm : iv.bonusMode with
    | 0 => left; rfl
    | 1 =>
      rw [hbm] at hbonus_ok
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hbonus_ok
      right; exact ⟨hbonus_ok.1.1.1.1.1, hbonus_ok.1.1.1.1.2, hbonus_ok.1.1.1.2, Or.inl ⟨rfl, hbonus_ok.1.1.2⟩⟩
    | 2 =>
      rw [hbm] at hbonus_ok
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbonus_ok
      right; exact ⟨hbonus_ok.1.1.1.1.1, hbonus_ok.1.1.1.1.2, hbonus_ok.1.1.1.2, Or.inr ⟨rfl, hbonus_ok.1.1.2⟩⟩
    | n + 3 =>
      rw [hbm] at hbonus_ok; simp at hbonus_ok
  have hW_pos : 0 < iv.s * T7014 - iv.c * lam := by
    have := Nat.mul_le_mul_left iv.c hiv_hi; omega
  have hW_lt_p : (iv.s * T7014 - iv.c * lam) + L_bk * mHi + hMax < p7014 := by
    have := Nat.mul_le_mul_left iv.c hiv_lo; omega
  -- Rewrite canonical stats to `triCount / triDegreeSum / triIndexSum / triDegSqSum`:
  have hyS := statsWU_eq bk.D bk.w bk.u
  have hpS := statsWU_eq D2 w2 u2
  rw [hyS, hpS] at hiv_ok
  dsimp only at hiv_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hiv_ok
  rcases hiv_ok with ⟨⟨⟨hd1Lo, hd1Hi⟩, hd2Lo⟩, hd2Hi⟩
  set yT := buildWUTables bk.w bk.u
  set pT := buildWUTables w2 u2
  set yR : ℤ := (triCount bk.D bk.w bk.w bk.u : ℤ)
  set yN : ℤ := (triDegreeSum bk.D bk.w bk.w bk.u : ℤ)
  set yI0 : ℤ := (triIndexSum bk.D bk.w bk.w bk.u : ℤ)
  set yJ : ℤ := (triDegSqSum bk.D bk.w bk.w bk.u : ℤ)
  set pR : ℤ := (triCount D2 w2 w2 u2 : ℤ)
  set pN : ℤ := (triDegreeSum D2 w2 w2 u2 : ℤ)
  set pI0 : ℤ := (triIndexSum D2 w2 w2 u2 : ℤ)
  set fee : ℤ := max 0 (max
    ((bk.D : ℤ) * ((L_bk : ℤ) * yR - yN) - (D2 : ℤ) * (((L_bk - (d + r) : ℕ) : ℤ) * pR - pN))
    (yJ - ((bk.A + 1 - aMax7014 : ℕ) : ℤ) * pR))
  -- Exact equivalence `evalFv` = `fv` using `rankFromTables_eq_triRank`:
  have hfv_eq : ∀ (a0 v : ℕ),
      evalFv yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 iv.s iv.c a0 v =
      ((bk.A + 1 : ℕ) : ℤ) * (triRank (iv.s - iv.c * v) bk.D bk.w bk.w bk.u : ℤ) -
      (((bk.A + 1 : ℕ) : ℤ) - (a0 : ℤ)) * (triRank (iv.s - iv.c * v - v) D2 w2 w2 u2 : ℤ) := by
    intro a0 v
    unfold evalFv
    dsimp only [yT, pT]
    have h1 : iv.s - iv.c * v < 1024 := by unfold SMAX at hs_le; omega
    have h2 : iv.s - iv.c * v - v < 1024 := by omega
    rw [rankFromTables_eq_triRank hwD_bk h1, rankFromTables_eq_triRank hwD2 h2]
  -- Define `(a1p1, a1p2, a1p3)` and `(a2p1, a2p2, a2p3)` matching `checkIntervalCore`:
  set t1 : ℤ × ℤ × ℤ :=
    match iv.bonusMode with
    | 0 => let (m, t) := evalMaxPair yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1 iv.b0; (m, t, 0)
    | 1 => let (m, e) := evalBonus1 yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1; (m, e, 0)
    | _ => evalBonus2 yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1
  set t2 : ℤ × ℤ × ℤ :=
    match iv.bonusMode with
    | 0 => let (m, t) := evalMaxPair yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014 iv.b1; (m, t, 0)
    | 1 => let (m, e) := evalBonus1 yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014; (m, e, 0)
    | _ => evalBonus2 yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014
  -- Endpoint convexity lemma in `lam ∈ [iv.lo, iv.hi]` for fixed `(a0, beta0, p1, p2, p3)`:
  set W_cur : ℕ := iv.s * T7014 - iv.c * lam
  set W_lo : ℕ := iv.s * T7014 - iv.c * iv.lo
  set W_hi : ℕ := iv.s * T7014 - iv.c * iv.hi
  have hW_cur_Z : (W_cur : ℤ) = (iv.s : ℤ) * T7014 - (iv.c : ℤ) * lam := by
    have : iv.c * lam ≤ iv.s * T7014 := by have := Nat.mul_le_mul_left iv.c hiv_hi; omega
    dsimp only [W_cur]; omega
  have hW_lo_Z : (W_lo : ℤ) = (iv.s : ℤ) * T7014 - (iv.c : ℤ) * iv.lo := by
    have : iv.c * iv.lo ≤ iv.s * T7014 := by have := Nat.mul_le_mul_left iv.c hlo_hi; omega
    dsimp only [W_lo]; omega
  have hW_hi_Z : (W_hi : ℤ) = (iv.s : ℤ) * T7014 - (iv.c : ℤ) * iv.hi := by
    dsimp only [W_hi]; omega
  have hconv_loss :
      ((iv.hi : ℤ) - iv.lo) * cofactorLossDirect L_bk mLo D2 w2 u2 d r W_cur lam ≤
      ((iv.hi : ℤ) - lam) * cofactorLossDirect L_bk mLo D2 w2 u2 d r W_lo iv.lo +
      ((lam : ℤ) - iv.lo) * cofactorLossDirect L_bk mLo D2 w2 u2 d r W_hi iv.hi := by
    unfold cofactorLossDirect; dsimp only
    set mult : ℤ := (((w2 + 1 - min u2 (w2 / 2)) * (min u2 (w2 / 2) + 1) : ℕ) : ℤ)
    have hmult_nn : 0 ≤ mult := by positivity
    have hsum_conv :
        ((iv.hi : ℤ) - iv.lo) * ∑ q ∈ Finset.range (D2 + 1),
            max (0 : ℤ) (((b7014 + mLo : ℕ) : ℤ) * q + lam - W_cur + ((d + r : ℤ) - L_bk) * mLo) ≤
        ((iv.hi : ℤ) - lam) * ∑ q ∈ Finset.range (D2 + 1),
            max (0 : ℤ) (((b7014 + mLo : ℕ) : ℤ) * q + iv.lo - W_lo + ((d + r : ℤ) - L_bk) * mLo) +
        ((lam : ℤ) - iv.lo) * ∑ q ∈ Finset.range (D2 + 1),
            max (0 : ℤ) (((b7014 + mLo : ℕ) : ℤ) * q + iv.hi - W_hi + ((d + r : ℤ) - L_bk) * mLo) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ => ?_
      have hlin_q :
          ((iv.hi : ℤ) - iv.lo) * (((b7014 + mLo : ℕ) : ℤ) * q + lam - W_cur + ((d + r : ℤ) - L_bk) * mLo) =
          ((iv.hi : ℤ) - lam) * (((b7014 + mLo : ℕ) : ℤ) * q + iv.lo - W_lo + ((d + r : ℤ) - L_bk) * mLo) +
          ((lam : ℤ) - iv.lo) * (((b7014 + mLo : ℕ) : ℤ) * q + iv.hi - W_hi + ((d + r : ℤ) - L_bk) * mLo) := by
        rw [hW_cur_Z, hW_lo_Z, hW_hi_Z]; ring
      have h1 : 0 ≤ (iv.hi : ℤ) - lam := by omega
      have h2 : 0 ≤ (lam : ℤ) - iv.lo := by omega
      rcases le_total 0 (((b7014 + mLo : ℕ) : ℤ) * q + lam - W_cur + ((d + r : ℤ) - L_bk) * mLo) with hpos | hneg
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
  let F (a0 beta0 : ℕ) (p1 p2 p3 : ℤ) (x : ℕ) : ℤ :=
    ((bk.A + 1 : ℕ) : ℤ) * ((((iv.s * T7014 - iv.c * x : ℕ) : ℤ)) * yR - b7014 * yN + yI0) -
      (((bk.A + 1 : ℕ) : ℤ) - (a0 : ℤ)) *
        (pR * ((((iv.s * T7014 - iv.c * x : ℕ) : ℤ)) - x + 3 * (mHi : ℤ)) - b7014 * pN + pI0 +
          cofactorLossDirect L_bk mLo D2 w2 u2 d r (iv.s * T7014 - iv.c * x) x) -
      evalMcost mLo iv.bonusMode beta0 p1 p2 p3 x - (mHi : ℤ) * fee
  have hF_convex : ∀ (a0 beta0 : ℕ) (p1 p2 p3 : ℤ),
      (0 : ℤ) ≤ ((bk.A + 1 : ℕ) : ℤ) - (a0 : ℤ) → 0 ≤ p2 → 0 ≤ p3 →
      0 < F a0 beta0 p1 p2 p3 iv.lo → 0 < F a0 beta0 p1 p2 p3 iv.hi →
      0 < F a0 beta0 p1 p2 p3 lam := by
    intro a0 beta0 p1 p2 p3 hpc_nn hp2_nn hp3_nn hlo hhi
    by_cases heq : iv.lo = iv.hi
    · have : lam = iv.lo := by omega
      rw [this]; exact hlo
    · have hspan : (0 : ℤ) < (iv.hi : ℤ) - iv.lo := by omega
      have hmul_loss := mul_le_mul_of_nonneg_left hconv_loss hpc_nn
      have hmc_conv := evalMcost_convex (mLo := mLo) (bonusMode := iv.bonusMode) (beta := beta0)
        (p1 := p1) (p2 := p2) (p3 := p3) hiv_lo hiv_hi hp2_nn hp3_nn
      have hcomb :
          ((iv.hi : ℤ) - lam) * F a0 beta0 p1 p2 p3 iv.lo +
          ((lam : ℤ) - iv.lo) * F a0 beta0 p1 p2 p3 iv.hi ≤
          ((iv.hi : ℤ) - iv.lo) * F a0 beta0 p1 p2 p3 lam := by
        dsimp only [F]
        have hdiff :
            ((iv.hi : ℤ) - iv.lo) *
              (((bk.A + 1 : ℕ) : ℤ) * ((W_cur : ℤ) * yR - b7014 * yN + yI0) -
                (((bk.A + 1 : ℕ) : ℤ) - (a0 : ℤ)) *
                  (pR * ((W_cur : ℤ) - lam + 3 * (mHi : ℤ)) - b7014 * pN + pI0 +
                    cofactorLossDirect L_bk mLo D2 w2 u2 d r W_cur lam) -
                evalMcost mLo iv.bonusMode beta0 p1 p2 p3 lam - (mHi : ℤ) * fee) -
            (((iv.hi : ℤ) - lam) *
              (((bk.A + 1 : ℕ) : ℤ) * ((W_lo : ℤ) * yR - b7014 * yN + yI0) -
                (((bk.A + 1 : ℕ) : ℤ) - (a0 : ℤ)) *
                  (pR * ((W_lo : ℤ) - iv.lo + 3 * (mHi : ℤ)) - b7014 * pN + pI0 +
                    cofactorLossDirect L_bk mLo D2 w2 u2 d r W_lo iv.lo) -
                evalMcost mLo iv.bonusMode beta0 p1 p2 p3 iv.lo - (mHi : ℤ) * fee) +
             ((lam : ℤ) - iv.lo) *
              (((bk.A + 1 : ℕ) : ℤ) * ((W_hi : ℤ) * yR - b7014 * yN + yI0) -
                (((bk.A + 1 : ℕ) : ℤ) - (a0 : ℤ)) *
                  (pR * ((W_hi : ℤ) - iv.hi + 3 * (mHi : ℤ)) - b7014 * pN + pI0 +
                    cofactorLossDirect L_bk mLo D2 w2 u2 d r W_hi iv.hi) -
                evalMcost mLo iv.bonusMode beta0 p1 p2 p3 iv.hi - (mHi : ℤ) * fee)) =
            ((((bk.A + 1 : ℕ) : ℤ) - (a0 : ℤ)) *
              (((iv.hi : ℤ) - lam) * cofactorLossDirect L_bk mLo D2 w2 u2 d r W_lo iv.lo +
               ((lam : ℤ) - iv.lo) * cofactorLossDirect L_bk mLo D2 w2 u2 d r W_hi iv.hi) -
            (((bk.A + 1 : ℕ) : ℤ) - (a0 : ℤ)) *
              (((iv.hi : ℤ) - iv.lo) * cofactorLossDirect L_bk mLo D2 w2 u2 d r W_cur lam)) +
            (((iv.hi : ℤ) - lam) * evalMcost mLo iv.bonusMode beta0 p1 p2 p3 iv.lo +
             ((lam : ℤ) - iv.lo) * evalMcost mLo iv.bonusMode beta0 p1 p2 p3 iv.hi -
             ((iv.hi : ℤ) - iv.lo) * evalMcost mLo iv.bonusMode beta0 p1 p2 p3 lam) := by
          rw [hW_cur_Z, hW_lo_Z, hW_hi_Z]; ring
        have hnn : 0 ≤
            ((((bk.A + 1 : ℕ) : ℤ) - (a0 : ℤ)) *
              (((iv.hi : ℤ) - lam) * cofactorLossDirect L_bk mLo D2 w2 u2 d r W_lo iv.lo +
               ((lam : ℤ) - iv.lo) * cofactorLossDirect L_bk mLo D2 w2 u2 d r W_hi iv.hi) -
            (((bk.A + 1 : ℕ) : ℤ) - (a0 : ℤ)) *
              (((iv.hi : ℤ) - iv.lo) * cofactorLossDirect L_bk mLo D2 w2 u2 d r W_cur lam)) +
            (((iv.hi : ℤ) - lam) * evalMcost mLo iv.bonusMode beta0 p1 p2 p3 iv.lo +
             ((lam : ℤ) - iv.lo) * evalMcost mLo iv.bonusMode beta0 p1 p2 p3 iv.hi -
             ((iv.hi : ℤ) - iv.lo) * evalMcost mLo iv.bonusMode beta0 p1 p2 p3 lam) :=
          add_nonneg (sub_nonneg.mpr hmul_loss) (sub_nonneg.mpr hmc_conv)
        exact sub_nonneg.mp (hdiff.symm ▸ hnn)
      have h1 : (0 : ℤ) ≤ (iv.hi : ℤ) - lam := by omega
      have h2 : (0 : ℤ) ≤ (lam : ℤ) - iv.lo := by omega
      have hrhs_pos : 0 < ((iv.hi : ℤ) - lam) * F a0 beta0 p1 p2 p3 iv.lo +
          ((lam : ℤ) - iv.lo) * F a0 beta0 p1 p2 p3 iv.hi := by
        by_cases hhh : lam = iv.hi
        · have h2p : (0 : ℤ) < (lam : ℤ) - iv.lo := by omega
          exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hlo.le) (mul_pos h2p hhi)
        · have h1p : (0 : ℤ) < (iv.hi : ℤ) - lam := by omega
          exact add_pos_of_pos_of_nonneg (mul_pos h1p hlo) (mul_nonneg h2 hhi.le)
      exact pos_of_mul_pos_right (lt_of_lt_of_le hrhs_pos hcomb) hspan.le
  -- Rewrite endpoint hypotheses to `F`:
  unfold evalEndpointDelta at hd1Lo hd1Hi hd2Lo hd2Hi
  dsimp only at hd1Lo hd1Hi hd2Lo hd2Hi
  rw [← cofactorLossDirect_eq_sum] at hd1Lo hd1Hi hd2Lo hd2Hi
  set α : ℤ := (aMax7014 : ℤ) - a
  set β : ℤ := (a : ℤ) - 1
  have hα : 0 ≤ α := by dsimp only [α]; omega
  have hβ : 0 ≤ β := by dsimp only [β]; omega
  have hαβ : α + β = 397 := by dsimp only [α, β, aMax7014]; omega
  have hcomb_pos : ∀ (v1 v2 : ℤ), 0 < v1 → 0 < v2 → 0 < α * v1 + β * v2 := by
    intro v1 v2 hv1 hv2
    by_cases ha_eq : a = aMax7014
    · have hβp : 0 < β := by dsimp only [β, aMax7014] at *; omega
      exact add_pos_of_nonneg_of_pos (mul_nonneg hα hv1.le) (mul_pos hβp hv2)
    · have hαp : 0 < α := by dsimp only [α, aMax7014] at *; omega
      exact add_pos_of_pos_of_nonneg (mul_pos hαp hv1) (mul_nonneg hβ hv2.le)
  have hpc1_nn : (0 : ℤ) ≤ ((bk.A + 1 : ℕ) : ℤ) - (1 : ℕ) := by unfold aMax7014 at haM_bk; omega
  have hpc2_nn : (0 : ℤ) ≤ ((bk.A + 1 : ℕ) : ℤ) - (aMax7014 : ℕ) := by omega
  have hfv_lin : ∀ v : ℕ,
      397 * (((bk.A + 1 : ℕ) : ℤ) * (triRank (iv.s - iv.c * v) bk.D bk.w bk.w bk.u : ℤ) -
        (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) * (triRank (iv.s - iv.c * v - v) D2 w2 w2 u2 : ℤ)) =
      α * evalFv yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 iv.s iv.c 1 v +
      β * evalFv yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 iv.s iv.c aMax7014 v := by
    intro v; rw [hfv_eq 1 v, hfv_eq aMax7014 v]; dsimp only [α, β, aMax7014]; push_cast; ring
  -- Now split on `iv.bonusMode = 0 | 1 | 2`!
  rcases hbonus_prop with hbm0 | ⟨hisHi, hr2, hh1, ⟨hbm1, hd4⟩ | ⟨hbm2, hd45⟩⟩
  · -- `bonusMode = 0` (supporting line):
    set mp1 := evalMaxPair yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1 iv.b0
    set mp2 := evalMaxPair yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014 iv.b1
    have h1s := evalMaxPair_spec yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1 iv.b0
    have h2s := evalMaxPair_spec yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014 iv.b1
    have hF1 : 0 < F 1 iv.b0 mp1.1 mp1.2 0 lam :=
      hF_convex 1 iv.b0 mp1.1 mp1.2 0 hpc1_nn h1s.2.1 le_rfl (by simpa [F, t1, hbm0, mp1] using hd1Lo) (by simpa [F, t1, hbm0, mp1] using hd1Hi)
    have hF2 : 0 < F aMax7014 iv.b1 mp2.1 mp2.2 0 lam :=
      hF_convex aMax7014 iv.b1 mp2.1 mp2.2 0 hpc2_nn h2s.2.1 le_rfl (by simpa [F, t2, hbm0, mp2] using hd2Lo) (by simpa [F, t2, hbm0, mp2] using hd2Hi)
    refine ⟨bk, iv.s, iv.c, 0, α * mp1.1 + β * mp2.1, α * mp1.2 + β * mp2.2,
      α * (iv.b0 : ℤ) + β * (iv.b1 : ℤ),
      hD_t, hw_t, hu_t, hA_t, hd_bk, hr_bk, hh_bk, hwD_bk, hwD2, haM_bk, hda, Or.inl rfl,
      add_nonneg (mul_nonneg hα h1s.1) (mul_nonneg hβ h2s.1),
      add_nonneg (mul_nonneg hα h1s.2.1) (mul_nonneg hβ h2s.2.1),
      add_nonneg (mul_nonneg hα (Nat.cast_nonneg _)) (mul_nonneg hβ (Nat.cast_nonneg _)),
      hW_pos, hW_lt_p, ?_, ?_⟩
    · refine ⟨fun v hv => ?_, fun _ v hv => ?_, fun h => by omega, fun h => by omega⟩
      · rw [hfv_lin v]
        exact add_le_add (mul_le_mul_of_nonneg_left (h1s.2.2 v hv).1 hα)
          (mul_le_mul_of_nonneg_left (h2s.2.2 v hv).1 hβ)
      · rw [hfv_lin v]
        have hlin2 : α * evalFv yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 iv.s iv.c 1 v +
            β * evalFv yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 iv.s iv.c aMax7014 v -
            (α * (iv.b0 : ℤ) + β * (iv.b1 : ℤ)) * (v : ℤ) =
            α * (evalFv yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 iv.s iv.c 1 v - (iv.b0 : ℤ) * v) +
            β * (evalFv yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 iv.s iv.c aMax7014 v - (iv.b1 : ℤ) * v) := by ring
        rw [hlin2]
        exact add_le_add (mul_le_mul_of_nonneg_left (h1s.2.2 v hv).2 hα)
          (mul_le_mul_of_nonneg_left (h2s.2.2 v hv).2 hβ)
    · have heq :
          397 * (((bk.A + 1 : ℕ) : ℤ) * ((W_cur : ℤ) * yR - b7014 * yN + yI0) -
            (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) *
              (pR * ((W_cur : ℤ) - lam + 3 * (mHi : ℤ)) - b7014 * pN + pI0 +
                cofactorLossDirect L_bk mLo D2 w2 u2 d r W_cur lam) -
            (mHi : ℤ) * fee) -
          (((n7014 - T7014 : ℕ) : ℤ) * (α * mp1.1 + β * mp2.1) + (T7014 : ℤ) * (α * mp1.2 + β * mp2.2) +
            (lam : ℤ) * (α * (iv.b0 : ℤ) + β * (iv.b1 : ℤ))) =
          α * F 1 iv.b0 mp1.1 mp1.2 0 lam + β * F aMax7014 iv.b1 mp2.1 mp2.2 0 lam := by
        dsimp only [F, α, β, aMax7014]; rw [hbm0]; simp only [evalMcost]; push_cast; ring
      simp only [↓reduceIte]
      change 0 < 397 * (((bk.A + 1 : ℕ) : ℤ) * ((W_cur : ℤ) * yR - b7014 * yN + yI0) -
          (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) *
            (pR * ((W_cur : ℤ) - lam + 3 * (mHi : ℤ)) - b7014 * pN + pI0 +
              cofactorLossDirect L_bk mLo D2 w2 u2 d r W_cur lam) -
          (mHi : ℤ) * fee) -
        (((n7014 - T7014 : ℕ) : ℤ) * (α * mp1.1 + β * mp2.1) + (T7014 : ℤ) * (α * mp1.2 + β * mp2.2) +
          (lam : ℤ) * (α * (iv.b0 : ℤ) + β * (iv.b1 : ℤ)))
      rw [heq]; exact hcomb_pos _ _ hF1 hF2
  · -- `bonusMode = 1` (Index-2 `i = 1`, `r = 2, h = 1, d ≤ 4`):
    set b1 := evalBonus1 yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1
    set b2 := evalBonus1 yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014
    have h1s := evalBonus1_spec yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1 (by omega)
    have h2s := evalBonus1_spec yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014 (by omega)
    have hF1 : 0 < F 1 iv.b0 b1.1 b1.2 0 lam :=
      hF_convex 1 iv.b0 b1.1 b1.2 0 hpc1_nn h1s.2.1 le_rfl (by simpa [F, t1, hbm1, b1] using hd1Lo) (by simpa [F, t1, hbm1, b1] using hd1Hi)
    have hF2 : 0 < F aMax7014 iv.b1 b2.1 b2.2 0 lam :=
      hF_convex aMax7014 iv.b1 b2.1 b2.2 0 hpc2_nn h2s.2.1 le_rfl (by simpa [F, t2, hbm1, b2] using hd2Lo) (by simpa [F, t2, hbm1, b2] using hd2Hi)
    refine ⟨bk, iv.s, iv.c, 1, α * b1.1 + β * b2.1, α * b1.2 + β * b2.2, 0,
      hD_t, hw_t, hu_t, hA_t, hd_bk, hr_bk, hh_bk, hwD_bk, hwD2, haM_bk, hda,
      Or.inr ⟨hisHi, hr2, hh1, Or.inl ⟨rfl, hd4⟩⟩,
      add_nonneg (mul_nonneg hα h1s.1) (mul_nonneg hβ h2s.1),
      add_nonneg (mul_nonneg hα h1s.2.1) (mul_nonneg hβ h2s.2.1), le_rfl,
      hW_pos, hW_lt_p, ?_, ?_⟩
    · refine ⟨fun v hv => ?_, fun h => by omega, fun _ => ?_, fun h => by omega⟩
      · rw [hfv_lin v]
        exact add_le_add (mul_le_mul_of_nonneg_left (h1s.2.2.1 v hv) hα)
          (mul_le_mul_of_nonneg_left (h2s.2.2.1 v hv) hβ)
      · refine ⟨?_, ?_, ?_⟩
        · rw [hfv_lin 0]
          have h1 := mul_le_mul_of_nonneg_left h1s.2.2.2.1 hα
          have h2 := mul_le_mul_of_nonneg_left h2s.2.2.2.1 hβ
          linarith
        · rw [hfv_lin 1]
          have h1 := mul_le_mul_of_nonneg_left h1s.2.2.2.2.1 hα
          have h2 := mul_le_mul_of_nonneg_left h2s.2.2.2.2.1 hβ
          linarith
        · rw [hfv_lin 2]
          have h1 := mul_le_mul_of_nonneg_left h1s.2.2.2.2.2 hα
          have h2 := mul_le_mul_of_nonneg_left h2s.2.2.2.2.2 hβ
          linarith
    · have heq :
          397 * (((bk.A + 1 : ℕ) : ℤ) * ((W_cur : ℤ) * yR - b7014 * yN + yI0) -
            (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) *
              (pR * ((W_cur : ℤ) - lam + 3 * (mHi : ℤ)) - b7014 * pN + pI0 +
                cofactorLossDirect L_bk mLo D2 w2 u2 d r W_cur lam) -
            (mHi : ℤ) * fee) -
          ((n7014 : ℤ) * (α * b1.1 + β * b2.1) + (α * b1.2 + β * b2.2) *
            (max (0 : ℤ) ((lam : ℤ) - b7014 + 2) - ((n7014 + T7014 : ℕ) : ℤ))) =
          α * F 1 iv.b0 b1.1 b1.2 0 lam + β * F aMax7014 iv.b1 b2.1 b2.2 0 lam := by
        dsimp only [F, α, β, aMax7014]; rw [hbm1]; simp only [evalMcost]; push_cast; ring
      simp only [OfNat.one_ne_ofNat, ↓reduceIte]
      change 0 < 397 * (((bk.A + 1 : ℕ) : ℤ) * ((W_cur : ℤ) * yR - b7014 * yN + yI0) -
          (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) *
            (pR * ((W_cur : ℤ) - lam + 3 * (mHi : ℤ)) - b7014 * pN + pI0 +
              cofactorLossDirect L_bk mLo D2 w2 u2 d r W_cur lam) -
          (mHi : ℤ) * fee) -
        ((n7014 : ℤ) * (α * b1.1 + β * b2.1) + (α * b1.2 + β * b2.2) *
          (max (0 : ℤ) ((lam : ℤ) - b7014 + 2) - ((n7014 + T7014 : ℕ) : ℤ)))
      rw [heq]; exact hcomb_pos _ _ hF1 hF2
  · -- `bonusMode = 2` (Index-2 `i = 2`, `r = 2, h = 1, d ∈ {4, 5}`):
    set b1 := evalBonus2 yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1
    set b2 := evalBonus2 yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014
    have h1s := evalBonus2_spec yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1 (by omega)
    have h2s := evalBonus2_spec yT.1 yT.2 pT.1 pT.2 bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014 (by omega)
    have hF1 : 0 < F 1 iv.b0 b1.1 b1.2.1 b1.2.2 lam :=
      hF_convex 1 iv.b0 b1.1 b1.2.1 b1.2.2 hpc1_nn h1s.2.1 h1s.2.2.1 (by simpa [F, t1, hbm2, b1] using hd1Lo) (by simpa [F, t1, hbm2, b1] using hd1Hi)
    have hF2 : 0 < F aMax7014 iv.b1 b2.1 b2.2.1 b2.2.2 lam :=
      hF_convex aMax7014 iv.b1 b2.1 b2.2.1 b2.2.2 hpc2_nn h2s.2.1 h2s.2.2.1 (by simpa [F, t2, hbm2, b2] using hd2Lo) (by simpa [F, t2, hbm2, b2] using hd2Hi)
    refine ⟨bk, iv.s, iv.c, 2, α * b1.1 + β * b2.1, α * b1.2.1 + β * b2.2.1, α * b1.2.2 + β * b2.2.2,
      hD_t, hw_t, hu_t, hA_t, hd_bk, hr_bk, hh_bk, hwD_bk, hwD2, haM_bk, hda,
      Or.inr ⟨hisHi, hr2, hh1, Or.inr ⟨rfl, hd45⟩⟩,
      add_nonneg (mul_nonneg hα h1s.1) (mul_nonneg hβ h2s.1),
      add_nonneg (mul_nonneg hα h1s.2.1) (mul_nonneg hβ h2s.2.1),
      add_nonneg (mul_nonneg hα h1s.2.2.1) (mul_nonneg hβ h2s.2.2.1),
      hW_pos, hW_lt_p, ?_, ?_⟩
    · refine ⟨fun v hv => ?_, fun h => by omega, fun h => by omega, fun _ => ?_⟩
      · rw [hfv_lin v]
        exact add_le_add (mul_le_mul_of_nonneg_left (h1s.2.2.2.1 v hv) hα)
          (mul_le_mul_of_nonneg_left (h2s.2.2.2.1 v hv) hβ)
      · rcases h1s.2.2.2.2 with ⟨h1a0, h1a1, h1a2, h1a3, h1f0, h1f1, h1f2, h1f3⟩
        rcases h2s.2.2.2.2 with ⟨h2a0, h2a1, h2a2, h2a3, h2f0, h2f1, h2f2, h2f3⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hfv_lin 0]; linarith [mul_le_mul_of_nonneg_left h1a0 hα, mul_le_mul_of_nonneg_left h2a0 hβ]
        · rw [hfv_lin 1]; linarith [mul_le_mul_of_nonneg_left h1a1 hα, mul_le_mul_of_nonneg_left h2a1 hβ]
        · rw [hfv_lin 2]; linarith [mul_le_mul_of_nonneg_left h1a2 hα, mul_le_mul_of_nonneg_left h2a2 hβ]
        · rw [hfv_lin 3]; linarith [mul_le_mul_of_nonneg_left h1a3 hα, mul_le_mul_of_nonneg_left h2a3 hβ]
        · rw [hfv_lin 0]; linarith [mul_le_mul_of_nonneg_left h1f0 hα, mul_le_mul_of_nonneg_left h2f0 hβ]
        · rw [hfv_lin 1]; linarith [mul_le_mul_of_nonneg_left h1f1 hα, mul_le_mul_of_nonneg_left h2f1 hβ]
        · rw [hfv_lin 2]; linarith [mul_le_mul_of_nonneg_left h1f2 hα, mul_le_mul_of_nonneg_left h2f2 hβ]
        · rw [hfv_lin 3]; linarith [mul_le_mul_of_nonneg_left h1f3 hα, mul_le_mul_of_nonneg_left h2f3 hβ]
    · set cA : ℤ := max (0 : ℤ) ((lam : ℤ) - b7014 + 2) - ((n7014 + 2 * T7014 : ℕ) : ℤ)
      set cF : ℤ := max (0 : ℤ) ((lam : ℤ) - 3 * b7014 + 2 - (mLo : ℤ)) - ((2 * T7014 : ℕ) : ℤ)
      have hmax_sub :
          max ((α * b1.2.1 + β * b2.2.1) * cA) ((α * b1.2.2 + β * b2.2.2) * cF) ≤
          α * max (b1.2.1 * cA) (b1.2.2 * cF) + β * max (b2.2.1 * cA) (b2.2.2 * cF) := by
        apply max_le
        · have : (α * b1.2.1 + β * b2.2.1) * cA = α * (b1.2.1 * cA) + β * (b2.2.1 * cA) := by ring
          rw [this]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ)
        · have : (α * b1.2.2 + β * b2.2.2) * cF = α * (b1.2.2 * cF) + β * (b2.2.2 * cF) := by ring
          rw [this]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hα)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ)
      have hcomb_eq :
          397 * (((bk.A + 1 : ℕ) : ℤ) * ((W_cur : ℤ) * yR - b7014 * yN + yI0) -
            (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) *
              (pR * ((W_cur : ℤ) - lam + 3 * (mHi : ℤ)) - b7014 * pN + pI0 +
                cofactorLossDirect L_bk mLo D2 w2 u2 d r W_cur lam) -
            (mHi : ℤ) * fee) -
          ((n7014 : ℤ) * (α * b1.1 + β * b2.1) +
            (α * max (b1.2.1 * cA) (b1.2.2 * cF) + β * max (b2.2.1 * cA) (b2.2.2 * cF))) =
          α * F 1 iv.b0 b1.1 b1.2.1 b1.2.2 lam + β * F aMax7014 iv.b1 b2.1 b2.2.1 b2.2.2 lam := by
        dsimp only [F, α, β, aMax7014, cA, cF]; rw [hbm2]; simp only [evalMcost]; push_cast; ring
      have hpos_lin := hcomb_pos _ _ hF1 hF2
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      change 0 < 397 * (((bk.A + 1 : ℕ) : ℤ) * ((W_cur : ℤ) * yR - b7014 * yN + yI0) -
          (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) *
            (pR * ((W_cur : ℤ) - lam + 3 * (mHi : ℤ)) - b7014 * pN + pI0 +
              cofactorLossDirect L_bk mLo D2 w2 u2 d r W_cur lam) -
          (mHi : ℤ) * fee) -
        ((n7014 : ℤ) * (α * b1.1 + β * b2.1) +
          max ((α * b1.2.1 + β * b2.2.1) * cA) ((α * b1.2.2 + β * b2.2.2) * cF))
      linarith

theorem cert_covers_lo (m : ℕ) {d r h a lam : ℕ}
    (hh1 : 1 ≤ h) (hh4 : h ≤ 4) (hr1 : 2 * h ≤ r) (hr9 : r ≤ 9)
    (hd1 : r - h ≤ d) (hd2 : d ≤ 29)
    (ha1 : 1 ≤ a) (ha2 : a ≤ aMax7014)
    (hlam1 : lamStartExact d r mLoLo (loEnd m d r h) ≤ lam) (hlam2 : lam ≤ hMaxLo) :
    CertWitness m false d r h a lam := by
  have hex : ∃ ivs, checkProfileFor m false d r h ivs = true := by
    by_cases hsmall : r = 2 ∧ h = 1 ∧ d ≤ 7
    · obtain ⟨rfl,rfl,h7⟩ := hsmall
      by_cases z2110 : m ≤ 2110
      · obtain ⟨ivs,hprof⟩ := groupLo2110_ok d (by omega) h7
        refine ⟨ivs,?_⟩
        have e2110 : (m ≤ 2110) ↔ ((2110 : ℕ) ≤ 2110) := by omega
        have e2280 : (m ≤ 2280) ↔ ((2110 : ℕ) ≤ 2280) := by omega
        have e2450 : (m ≤ 2450) ↔ ((2110 : ℕ) ≤ 2450) := by omega
        simp only [checkProfileFor, loEnd, tierBankLo, e2110, e2280, e2450] at hprof ⊢
        exact hprof
      by_cases z2280 : m ≤ 2280
      · obtain ⟨ivs,hprof⟩ := groupLo2280_ok d (by omega) h7
        refine ⟨ivs,?_⟩
        have e2110 : (m ≤ 2110) ↔ ((2280 : ℕ) ≤ 2110) := by omega
        have e2280 : (m ≤ 2280) ↔ ((2280 : ℕ) ≤ 2280) := by omega
        have e2450 : (m ≤ 2450) ↔ ((2280 : ℕ) ≤ 2450) := by omega
        simp only [checkProfileFor, loEnd, tierBankLo, e2110, e2280, e2450] at hprof ⊢
        exact hprof
      by_cases z2450 : m ≤ 2450
      · obtain ⟨ivs,hprof⟩ := groupLo2450_ok d (by omega) h7
        refine ⟨ivs,?_⟩
        have e2110 : (m ≤ 2110) ↔ ((2450 : ℕ) ≤ 2110) := by omega
        have e2280 : (m ≤ 2280) ↔ ((2450 : ℕ) ≤ 2280) := by omega
        have e2450 : (m ≤ 2450) ↔ ((2450 : ℕ) ≤ 2450) := by omega
        simp only [checkProfileFor, loEnd, tierBankLo, e2110, e2280, e2450] at hprof ⊢
        exact hprof
      obtain ⟨ivs,hprof⟩ := groupLo_2_1_a_ok d (by omega) h7
      refine ⟨ivs,?_⟩
      have e2110 : (m ≤ 2110) ↔ ((2550 : ℕ) ≤ 2110) := by omega
      have e2280 : (m ≤ 2280) ↔ ((2550 : ℕ) ≤ 2280) := by omega
      have e2450 : (m ≤ 2450) ↔ ((2550 : ℕ) ≤ 2450) := by omega
      simp only [checkProfileFor, loEnd, tierBankLo, e2110, e2280, e2450] at hprof ⊢
      exact hprof
    · obtain ⟨ivs,hprof⟩ := lookupProfileLo_ok hh1 hh4 hr1 hr9 hd1 hd2
      refine ⟨ivs,?_⟩
      have h5 : ¬ (r = 2 ∧ h = 1 ∧ d ≤ 5) := by omega
      simp only [checkProfileFor, loEnd, tierBankLo, if_neg hsmall, if_neg h5] at hprof ⊢
      exact hprof
  obtain ⟨ivs, hprof⟩ := hex
  exact cert_covers_of_checkProfileCanon hprof ha1 ha2 hlam1 hlam2

theorem cert_covers_hi (m : ℕ) {d r h a lam : ℕ}
    (hh1 : 1 ≤ h) (hh4 : h ≤ 5) (hr1 : 2 * h ≤ r) (hr9 : r ≤ 11)
    (hd1 : r - h ≤ d) (hd2 : d ≤ 34)
    (ha1 : 1 ≤ a) (ha2 : a ≤ aMax7014)
    (hlam1 : lamStartExact d r (hiStart m d r h) (hiEnd m d r h) ≤ lam) (hlam2 : lam ≤ hMaxHi) :
    CertWitness m true d r h a lam := by
  have hex : ∃ ivs, checkProfileFor m true d r h ivs = true := by
    by_cases b6_3570 : r = 2 ∧ h = 1 ∧ d = 6 ∧ 3570 ≤ m
    · obtain ⟨ivs,hprof⟩ := group3570d6_ok
      refine ⟨ivs,?_⟩
      obtain ⟨rfl,rfl,rfl,_⟩ := b6_3570
      have z3301 : (3301 ≤ m) ↔ ((3301 : ℕ) ≤ 3570) := by omega
      have z3451 : (3451 ≤ m) ↔ ((3451 : ℕ) ≤ 3570) := by omega
      have z3511 : (3511 ≤ m) ↔ ((3511 : ℕ) ≤ 3570) := by omega
      have z3550 : (3550 ≤ m) ↔ ((3550 : ℕ) ≤ 3570) := by omega
      have z3570 : (3570 ≤ m) ↔ ((3570 : ℕ) ≤ 3570) := by omega
      simp [checkProfileFor, hiStart, hiEnd, tierBankHi, z3301, z3451, z3511, z3550, z3570] at hprof ⊢
      exact hprof
    by_cases b5_3570 : r = 2 ∧ h = 1 ∧ d = 5 ∧ 3570 ≤ m
    · obtain ⟨ivs,hprof⟩ := group3570d5_ok
      refine ⟨ivs,?_⟩
      obtain ⟨rfl,rfl,rfl,_⟩ := b5_3570
      have z3301 : (3301 ≤ m) ↔ ((3301 : ℕ) ≤ 3570) := by omega
      have z3570 : (3570 ≤ m) ↔ ((3570 : ℕ) ≤ 3570) := by omega
      simp [checkProfileFor, hiStart, hiEnd, tierBankHi, z3301, z3570] at hprof ⊢
      exact hprof
    by_cases b6_3550 : r = 2 ∧ h = 1 ∧ d = 6 ∧ 3550 ≤ m
    · obtain ⟨ivs,hprof⟩ := group3550d6_ok
      refine ⟨ivs,?_⟩
      obtain ⟨rfl,rfl,rfl,_⟩ := b6_3550
      have z3301 : (3301 ≤ m) ↔ ((3301 : ℕ) ≤ 3550) := by omega
      have z3451 : (3451 ≤ m) ↔ ((3451 : ℕ) ≤ 3550) := by omega
      have z3511 : (3511 ≤ m) ↔ ((3511 : ℕ) ≤ 3550) := by omega
      have z3550 : (3550 ≤ m) ↔ ((3550 : ℕ) ≤ 3550) := by omega
      have z3570 : (3570 ≤ m) ↔ ((3570 : ℕ) ≤ 3550) := by omega
      simp [checkProfileFor, hiStart, hiEnd, tierBankHi, z3301, z3451, z3511, z3550, z3570] at hprof ⊢
      exact hprof
    by_cases b2_3531 : r = 2 ∧ h = 1 ∧ d = 2 ∧ 3531 ≤ m
    · obtain ⟨ivs,hprof⟩ := group3531d2_ok
      refine ⟨ivs,?_⟩
      obtain ⟨rfl,rfl,rfl,_⟩ := b2_3531
      have z3301 : (3301 ≤ m) ↔ ((3301 : ℕ) ≤ 3531) := by omega
      have z3531 : (3531 ≤ m) ↔ ((3531 : ℕ) ≤ 3531) := by omega
      simp [checkProfileFor, hiStart, hiEnd, tierBankHi, z3301, z3531] at hprof ⊢
      exact hprof
    by_cases b6_3511 : r = 2 ∧ h = 1 ∧ d = 6 ∧ 3511 ≤ m
    · obtain ⟨ivs,hprof⟩ := group3511d6_ok
      refine ⟨ivs,?_⟩
      obtain ⟨rfl,rfl,rfl,_⟩ := b6_3511
      have z3301 : (3301 ≤ m) ↔ ((3301 : ℕ) ≤ 3511) := by omega
      have z3451 : (3451 ≤ m) ↔ ((3451 : ℕ) ≤ 3511) := by omega
      have z3511 : (3511 ≤ m) ↔ ((3511 : ℕ) ≤ 3511) := by omega
      have z3550 : (3550 ≤ m) ↔ ((3550 : ℕ) ≤ 3511) := by omega
      have z3570 : (3570 ≤ m) ↔ ((3570 : ℕ) ≤ 3511) := by omega
      simp [checkProfileFor, hiStart, hiEnd, tierBankHi, z3301, z3451, z3511, z3550, z3570] at hprof ⊢
      exact hprof
    by_cases b6_3451 : r = 2 ∧ h = 1 ∧ d = 6 ∧ 3451 ≤ m
    · obtain ⟨ivs,hprof⟩ := group3451d6_ok
      refine ⟨ivs,?_⟩
      obtain ⟨rfl,rfl,rfl,_⟩ := b6_3451
      have z3301 : (3301 ≤ m) ↔ ((3301 : ℕ) ≤ 3451) := by omega
      have z3451 : (3451 ≤ m) ↔ ((3451 : ℕ) ≤ 3451) := by omega
      have z3511 : (3511 ≤ m) ↔ ((3511 : ℕ) ≤ 3451) := by omega
      have z3550 : (3550 ≤ m) ↔ ((3550 : ℕ) ≤ 3451) := by omega
      have z3570 : (3570 ≤ m) ↔ ((3570 : ℕ) ≤ 3451) := by omega
      simp [checkProfileFor, hiStart, hiEnd, tierBankHi, z3301, z3451, z3511, z3550, z3570] at hprof ⊢
      exact hprof
    by_cases hlate : 3301 ≤ m
    · obtain ⟨ivs,hprof⟩ := lookupProfileUp_ok hh1 hh4 hr1 hr9 hd1 hd2
      refine ⟨ivs,?_⟩
      have e6_3570 : (r = 2 ∧ h = 1 ∧ d = 6 ∧ 3570 ≤ m) ↔ (r = 2 ∧ h = 1 ∧ d = 6 ∧ (3570 : ℕ) ≤ 3301) := by omega
      have e5_3570 : (r = 2 ∧ h = 1 ∧ d = 5 ∧ 3570 ≤ m) ↔ (r = 2 ∧ h = 1 ∧ d = 5 ∧ (3570 : ℕ) ≤ 3301) := by omega
      have e6_3550 : (r = 2 ∧ h = 1 ∧ d = 6 ∧ 3550 ≤ m) ↔ (r = 2 ∧ h = 1 ∧ d = 6 ∧ (3550 : ℕ) ≤ 3301) := by omega
      have e2_3531 : (r = 2 ∧ h = 1 ∧ d = 2 ∧ 3531 ≤ m) ↔ (r = 2 ∧ h = 1 ∧ d = 2 ∧ (3531 : ℕ) ≤ 3301) := by omega
      have e6_3511 : (r = 2 ∧ h = 1 ∧ d = 6 ∧ 3511 ≤ m) ↔ (r = 2 ∧ h = 1 ∧ d = 6 ∧ (3511 : ℕ) ≤ 3301) := by omega
      have e6_3451 : (r = 2 ∧ h = 1 ∧ d = 6 ∧ 3451 ≤ m) ↔ (r = 2 ∧ h = 1 ∧ d = 6 ∧ (3451 : ℕ) ≤ 3301) := by omega
      have e0_3301 : (3301 ≤ m) ↔ ((3301 : ℕ) ≤ 3301) := by omega
      simp only [checkProfileFor, hiStart, hiEnd, tierBankHi, e6_3570, e5_3570, e6_3550, e2_3531, e6_3511, e6_3451, e0_3301] at hprof ⊢
      exact hprof
    · obtain ⟨ivs,hprof⟩ := lookupProfileHi_ok hh1 hh4 hr1 hr9 hd1 hd2
      refine ⟨ivs,?_⟩
      unfold checkProfileCanon at hprof
      have e6_3570 : (r = 2 ∧ h = 1 ∧ d = 6 ∧ 3570 ≤ m) ↔ (r = 2 ∧ h = 1 ∧ d = 6 ∧ (3570 : ℕ) ≤ 0) := by omega
      have e5_3570 : (r = 2 ∧ h = 1 ∧ d = 5 ∧ 3570 ≤ m) ↔ (r = 2 ∧ h = 1 ∧ d = 5 ∧ (3570 : ℕ) ≤ 0) := by omega
      have e6_3550 : (r = 2 ∧ h = 1 ∧ d = 6 ∧ 3550 ≤ m) ↔ (r = 2 ∧ h = 1 ∧ d = 6 ∧ (3550 : ℕ) ≤ 0) := by omega
      have e2_3531 : (r = 2 ∧ h = 1 ∧ d = 2 ∧ 3531 ≤ m) ↔ (r = 2 ∧ h = 1 ∧ d = 2 ∧ (3531 : ℕ) ≤ 0) := by omega
      have e6_3511 : (r = 2 ∧ h = 1 ∧ d = 6 ∧ 3511 ≤ m) ↔ (r = 2 ∧ h = 1 ∧ d = 6 ∧ (3511 : ℕ) ≤ 0) := by omega
      have e6_3451 : (r = 2 ∧ h = 1 ∧ d = 6 ∧ 3451 ≤ m) ↔ (r = 2 ∧ h = 1 ∧ d = 6 ∧ (3451 : ℕ) ≤ 0) := by omega
      have e0_3301 : (3301 ≤ m) ↔ ((3301 : ℕ) ≤ 0) := by omega
      simp only [checkProfileFor, hiStart, hiEnd, tierBankHi, e6_3570, e5_3570, e6_3550, e2_3531, e6_3511, e6_3451, e0_3301] at hprof ⊢
      exact hprof
  obtain ⟨ivs, hprof⟩ := hex
  exact cert_covers_of_checkProfileCanon hprof ha1 ha2 hlam1 hlam2

end Koala7000.Anchor25QCert
