import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77AncSupply
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24BDefs

/-! Adapted from SinatrasC's graded submission a4fbcd5d. The 69.77 receipt proposals come from the PXI numerical scout. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2b77AncR3

open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4Weff)
open Koala6978.Jet4.Subcase2bBudgets (RungNoAncTree rungZeroAncLeafCost)
open Koala6978.Jet4.Subcase2b77AncSupply (layerSupply77)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)

abbrev need24K22_77 : ℕ := 657460150063305702

theorem need24K22_77_eq : layerSupply77 - 22 * 1911342284634230 = need24K22_77 := by decide

def checkRungR3Leaf77 (tb0 tb1 tj0 tj1 t0 tt1 mode bk M we : ℕ) : Bool :=
  if mode == 0 then
    decide (tj1 ≤ 10 ∧ tt1 ≤ 3 ∧ tb1 ≤ maxPersistentB24B tj1)
  else if mode == 2 then
    decide (bk = 2 ∧ 1 ≤ M ∧ 1 ≤ we) &&
    checkFactorFailBox4Weff 32160 13920 4320 tb0 tj0 t0 1911342284634230 need24K22_77 M we &&
    decide (rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 ≤ 1367000000000 * (tb0 + 7 * tj0))
  else false

def checkRungR3Tree77 (b0 b1 j0 j1 t0 t1 : ℕ) : RungNoAncTree → Bool
  | .empty =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (600 - 7 * tj0)
    let tj1 := min j1 ((600 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    (tb1 < tb0) || (tj1 < tj0) || (tt1 < t0) || (600 < tb0 + 7 * tj0)
  | .leaf mode bk M we =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (600 - 7 * tj0)
    let tj1 := min j1 ((600 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Leaf77 tb0 tb1 tj0 tj1 t0 tt1 mode bk M we
  | .splitB mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (600 - 7 * tj0)
    let tj1 := min j1 ((600 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Tree77 tb0 mid tj0 tj1 t0 tt1 lo &&
    checkRungR3Tree77 (mid + 1) tb1 tj0 tj1 t0 tt1 hi
  | .splitJ mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (600 - 7 * tj0)
    let tj1 := min j1 ((600 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Tree77 tb0 tb1 tj0 mid t0 tt1 lo &&
    checkRungR3Tree77 tb0 tb1 (mid + 1) tj1 t0 tt1 hi
  | .splitT mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (600 - 7 * tj0)
    let tj1 := min j1 ((600 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Tree77 tb0 tb1 tj0 tj1 t0 mid lo &&
    checkRungR3Tree77 tb0 tb1 tj0 tj1 (mid + 1) tt1 hi

theorem checkRungR3Tree77_sound : ∀ (tree : RungNoAncTree) (b0 b1 j0 j1 t0 t1 b j t : ℕ),
    checkRungR3Tree77 b0 b1 j0 j1 t0 t1 tree = true →
    b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
    1 ≤ b → 1 ≤ t0 → 3 * t ≤ j → j - t ≤ 2 * b → b + 7 * j ≤ 600 →
    ∃ tb0 tb1 tj0 tj1 tt0 tt1 mode M we : ℕ,
      tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ tt0 ≤ t ∧ t ≤ tt1 ∧
      tb1 ≤ 600 ∧ tj1 ≤ 85 ∧ 3 * tt1 ≤ tj1 ∧ 1 ≤ tb0 ∧ 3 ≤ tj0 ∧ 1 ≤ tt0 ∧
      ((mode = 0 ∧ tj1 ≤ 10 ∧ tt1 ≤ 3 ∧ tb1 ≤ maxPersistentB24B tj1) ∨
       (mode = 2 ∧ 1 ≤ M ∧ 1 ≤ we ∧
        checkFactorFailBox4Weff 32160 13920 4320 tb0 tj0 tt0 1911342284634230
          (layerSupply77 - 22 * 1911342284634230) M we = true ∧
        rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 ≤
          1367000000000 * (b + 7 * j))) := by
  intro tree; induction tree with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree77 at h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  | leaf mode bk M we =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree77 checkRungR3Leaf77 at h
    set tj0 := max j0 (3 * t0)
    set tb1 := min b1 (600 - 7 * tj0)
    set tj1 := min j1 ((600 - max b0 1) / 7)
    set tt1 := min t1 (tj1 / 3)
    set tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    have htb0 : tb0 ≤ b := by omega
    have htb1 : b ≤ tb1 := by omega
    have htj0 : tj0 ≤ j := by omega
    have htj1 : j ≤ tj1 := by omega
    have htt1 : t ≤ tt1 := by omega
    have hw_le : tb0 + 7 * tj0 ≤ b + 7 * j := by omega
    refine ⟨tb0, tb1, tj0, tj1, t0, tt1, mode, M, we, htb0, htb1, htj0, htj1, ht0, htt1,
      by omega, by omega, by omega, by omega, by omega, ht0p, ?_⟩
    by_cases hm0 : mode = 0
    · subst hm0
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      exact Or.inl ⟨rfl, h.1, h.2.1, h.2.2⟩
    · by_cases hm2 : mode = 2
      · subst hm2
        simp only [show (2 == 0) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
          Bool.and_eq_true, decide_eq_true_eq] at h
        rw [need24K22_77_eq]
        exact Or.inr ⟨rfl, h.1.1.2.1, h.1.1.2.2, h.1.2, h.2.trans (Nat.mul_le_mul_left _ hw_le)⟩
      · simp [beq_false_of_ne hm0, beq_false_of_ne hm2] at h
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree77 at h; simp only [Bool.and_eq_true] at h
    by_cases hbm : b ≤ mid
    · exact ihlo _ _ _ _ _ _ b j t h.1 (by omega) hbm (by omega) (by omega) ht0 (by omega) h1 ht0p h3t hjt hw
    · exact ihhi _ _ _ _ _ _ b j t h.2 (by omega) (by omega) (by omega) (by omega) ht0 (by omega) h1 ht0p h3t hjt hw
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree77 at h; simp only [Bool.and_eq_true] at h
    by_cases hjm : j ≤ mid
    · exact ihlo _ _ _ _ _ _ b j t h.1 (by omega) (by omega) (by omega) hjm ht0 (by omega) h1 ht0p h3t hjt hw
    · exact ihhi _ _ _ _ _ _ b j t h.2 (by omega) (by omega) (by omega) (by omega) ht0 (by omega) h1 ht0p h3t hjt hw
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree77 at h; simp only [Bool.and_eq_true] at h
    by_cases htm : t ≤ mid
    · exact ihlo _ _ _ _ _ _ b j t h.1 (by omega) (by omega) (by omega) (by omega) ht0 htm h1 ht0p h3t hjt hw
    · exact ihhi _ _ _ _ _ _ b j t h.2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 (by omega) h3t hjt hw

private def r3node5 : RungNoAncTree := (.splitB 28 (.leaf 0 0 0 0) (.splitJ 4 (.splitB 33 (.leaf 0 0 0 0) (.splitJ 3 (.leaf 0 0 0 0) (.leaf 2 2 1 21))) (.splitB 33 (.splitB 31 (.leaf 0 0 0 0) (.leaf 2 2 1 22)) (.leaf 2 2 1 36))))

private theorem r3node5_ok : checkRungR3Tree77 20 37 3 5 1 2 r3node5 = true := by decide +kernel

private def r3node11 : RungNoAncTree := (.splitB 24 (.leaf 0 0 0 0) (.splitT 1 (.splitJ 6 (.leaf 0 0 0 0) (.splitB 26 (.leaf 0 0 0 0) (.leaf 2 2 1 23))) (.splitJ 6 (.leaf 0 0 0 0) (.splitB 26 (.leaf 0 0 0 0) (.leaf 2 2 1 23)))))

private theorem r3node11_ok : checkRungR3Tree77 20 28 6 7 1 2 r3node11 = true := by decide +kernel

private def r3node16 : RungNoAncTree := (.splitB 24 (.splitT 1 (.splitB 22 (.leaf 0 0 0 0) (.leaf 2 2 1 20)) (.splitB 22 (.leaf 0 0 0 0) (.splitB 23 (.leaf 0 0 0 0) (.leaf 2 2 1 26)))) (.leaf 2 2 1 31))

private theorem r3node16_ok : checkRungR3Tree77 20 28 8 8 1 2 r3node16 = true := by decide +kernel

private def r3node17 : RungNoAncTree := .splitJ 7 r3node11 r3node16

private theorem r3node17_ok : checkRungR3Tree77 20 28 6 8 1 2 r3node17 = true := by
  unfold checkRungR3Tree77 r3node17
  exact Bool.and_eq_true_iff.mpr ⟨r3node11_ok, r3node16_ok⟩

private def r3node19 : RungNoAncTree := (.splitB 33 (.splitJ 6 (.leaf 2 2 1 17) (.leaf 2 2 1 36)) (.leaf 2 2 1 51))

private theorem r3node19_ok : checkRungR3Tree77 29 37 6 7 1 1 r3node19 = true := by decide +kernel

private def r3node24 : RungNoAncTree := (.splitB 33 (.splitJ 6 (.splitB 31 (.splitB 30 (.splitB 29 (.leaf 0 0 0 0) (.leaf 2 2 1 25)) (.leaf 2 2 1 32)) (.leaf 2 2 1 38)) (.leaf 2 2 1 36)) (.leaf 2 2 1 51))

private theorem r3node24_ok : checkRungR3Tree77 29 37 6 7 2 2 r3node24 = true := by decide +kernel

private def r3node25 : RungNoAncTree := .splitT 1 r3node19 r3node24

private theorem r3node25_ok : checkRungR3Tree77 29 37 6 7 1 2 r3node25 = true := by
  unfold checkRungR3Tree77 r3node25
  exact Bool.and_eq_true_iff.mpr ⟨r3node19_ok, r3node24_ok⟩

private def r3node26 : RungNoAncTree := .splitJ 7 r3node25 (.leaf 2 2 1 53)

private theorem r3node26_ok : checkRungR3Tree77 29 37 6 8 1 2 r3node26 = true := by
  unfold checkRungR3Tree77 r3node26
  exact Bool.and_eq_true_iff.mpr ⟨r3node25_ok, (by decide +kernel)⟩

private def r3node27 : RungNoAncTree := .splitB 28 r3node17 r3node26

private theorem r3node27_ok : checkRungR3Tree77 20 37 6 8 1 2 r3node27 = true := by
  unfold checkRungR3Tree77 r3node27
  exact Bool.and_eq_true_iff.mpr ⟨r3node17_ok, r3node26_ok⟩

private def r3node28 : RungNoAncTree := .splitJ 5 r3node5 r3node27

private theorem r3node28_ok : checkRungR3Tree77 20 37 3 8 1 2 r3node28 = true := by
  unfold checkRungR3Tree77 r3node28
  exact Bool.and_eq_true_iff.mpr ⟨r3node5_ok, r3node27_ok⟩

private def r3node29 : RungNoAncTree := .splitB 19 (.leaf 0 0 0 0) r3node28

private theorem r3node29_ok : checkRungR3Tree77 1 37 3 8 1 4 r3node29 = true := by
  unfold checkRungR3Tree77 r3node29
  exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel), r3node28_ok⟩

private def r3node33 : RungNoAncTree := (.splitJ 11 (.splitT 1 (.splitJ 10 (.leaf 0 0 0 0) (.leaf 2 2 1 25)) (.splitJ 10 (.leaf 0 0 0 0) (.leaf 2 2 1 25))) (.leaf 2 2 1 50))

private theorem r3node33_ok : checkRungR3Tree77 4 7 9 13 1 2 r3node33 = true := by decide +kernel

private def r3node37 : RungNoAncTree := (.splitJ 11 (.splitT 1 (.splitJ 10 (.leaf 0 0 0 0) (.leaf 2 2 1 34)) (.splitJ 10 (.leaf 0 0 0 0) (.leaf 2 2 1 34))) (.leaf 2 2 1 58))

private theorem r3node37_ok : checkRungR3Tree77 8 11 9 13 1 2 r3node37 = true := by decide +kernel

private def r3node38 : RungNoAncTree := .splitB 7 r3node33 r3node37

private theorem r3node38_ok : checkRungR3Tree77 3 11 9 13 1 2 r3node38 = true := by
  unfold checkRungR3Tree77 r3node38
  exact Bool.and_eq_true_iff.mpr ⟨r3node33_ok, r3node37_ok⟩

private def r3node45 : RungNoAncTree := (.splitB 7 (.splitJ 11 (.splitB 5 (.splitJ 10 (.leaf 0 0 0 0) (.leaf 2 2 1 22)) (.splitJ 10 (.leaf 0 0 0 0) (.leaf 2 2 1 28))) (.leaf 2 2 1 48)) (.splitJ 11 (.splitJ 10 (.leaf 0 0 0 0) (.leaf 2 2 1 34)) (.leaf 2 2 1 58)))

private theorem r3node45_ok : checkRungR3Tree77 3 11 9 13 3 4 r3node45 = true := by decide +kernel

private def r3node46 : RungNoAncTree := .splitT 2 r3node38 r3node45

private theorem r3node46_ok : checkRungR3Tree77 3 11 9 13 1 4 r3node46 = true := by
  unfold checkRungR3Tree77 r3node46
  exact Bool.and_eq_true_iff.mpr ⟨r3node38_ok, r3node45_ok⟩

private def r3node50 : RungNoAncTree := (.splitJ 10 (.splitB 14 (.splitJ 9 (.leaf 0 0 0 0) (.leaf 2 2 1 21)) (.splitJ 9 (.leaf 0 0 0 0) (.leaf 2 2 1 33))) (.leaf 2 2 1 47))

private theorem r3node50_ok : checkRungR3Tree77 12 16 9 11 1 1 r3node50 = true := by decide +kernel

private def r3node54 : RungNoAncTree := (.splitJ 10 (.splitB 14 (.splitJ 9 (.leaf 0 0 0 0) (.leaf 2 2 1 21)) (.splitJ 9 (.leaf 0 0 0 0) (.leaf 2 2 1 33))) (.leaf 2 2 1 47))

private theorem r3node54_ok : checkRungR3Tree77 12 16 9 11 2 2 r3node54 = true := by decide +kernel

private def r3node55 : RungNoAncTree := .splitT 1 r3node50 r3node54

private theorem r3node55_ok : checkRungR3Tree77 12 16 9 11 1 2 r3node55 = true := by
  unfold checkRungR3Tree77 r3node55
  exact Bool.and_eq_true_iff.mpr ⟨r3node50_ok, r3node54_ok⟩

private def r3node58 : RungNoAncTree := (.splitJ 10 (.splitB 18 (.splitJ 9 (.leaf 0 0 0 0) (.leaf 2 2 1 40)) (.leaf 2 2 1 24)) (.leaf 2 2 1 63))

private theorem r3node58_ok : checkRungR3Tree77 17 20 9 11 1 1 r3node58 = true := by decide +kernel

private def r3node62 : RungNoAncTree := (.splitJ 10 (.splitB 18 (.splitJ 9 (.leaf 0 0 0 0) (.leaf 2 2 1 40)) (.splitJ 9 (.leaf 2 2 1 24) (.leaf 2 2 1 48))) (.leaf 2 2 1 63))

private theorem r3node62_ok : checkRungR3Tree77 17 20 9 11 2 2 r3node62 = true := by decide +kernel

private def r3node63 : RungNoAncTree := .splitT 1 r3node58 r3node62

private theorem r3node63_ok : checkRungR3Tree77 17 20 9 11 1 2 r3node63 = true := by
  unfold checkRungR3Tree77 r3node63
  exact Bool.and_eq_true_iff.mpr ⟨r3node58_ok, r3node62_ok⟩

private def r3node64 : RungNoAncTree := .splitB 16 r3node55 r3node63

private theorem r3node64_ok : checkRungR3Tree77 12 20 9 11 1 2 r3node64 = true := by
  unfold checkRungR3Tree77 r3node64
  exact Bool.and_eq_true_iff.mpr ⟨r3node55_ok, r3node63_ok⟩

private def r3node65 : RungNoAncTree := .splitJ 11 r3node64 (.leaf 2 2 1 69)

private theorem r3node65_ok : checkRungR3Tree77 12 20 9 13 1 2 r3node65 = true := by
  unfold checkRungR3Tree77 r3node65
  exact Bool.and_eq_true_iff.mpr ⟨r3node64_ok, (by decide +kernel)⟩

private def r3node69 : RungNoAncTree := (.splitJ 10 (.splitB 14 (.splitJ 9 (.leaf 0 0 0 0) (.leaf 2 2 1 21)) (.splitJ 9 (.leaf 0 0 0 0) (.leaf 2 2 1 33))) (.leaf 2 2 1 47))

private theorem r3node69_ok : checkRungR3Tree77 12 16 9 11 3 3 r3node69 = true := by decide +kernel

private def r3node73 : RungNoAncTree := (.splitJ 10 (.splitB 18 (.splitJ 9 (.leaf 0 0 0 0) (.leaf 2 2 1 40)) (.splitJ 9 (.leaf 2 2 1 24) (.leaf 2 2 1 48))) (.leaf 2 2 1 63))

private theorem r3node73_ok : checkRungR3Tree77 17 20 9 11 3 3 r3node73 = true := by decide +kernel

private def r3node74 : RungNoAncTree := .splitB 16 r3node69 r3node73

private theorem r3node74_ok : checkRungR3Tree77 12 20 9 11 3 4 r3node74 = true := by
  unfold checkRungR3Tree77 r3node74
  exact Bool.and_eq_true_iff.mpr ⟨r3node69_ok, r3node73_ok⟩

private def r3node75 : RungNoAncTree := .splitJ 11 r3node74 (.leaf 2 2 1 69)

private theorem r3node75_ok : checkRungR3Tree77 12 20 9 13 3 4 r3node75 = true := by
  unfold checkRungR3Tree77 r3node75
  exact Bool.and_eq_true_iff.mpr ⟨r3node74_ok, (by decide +kernel)⟩

private def r3node76 : RungNoAncTree := .splitT 2 r3node65 r3node75

private theorem r3node76_ok : checkRungR3Tree77 12 20 9 13 1 4 r3node76 = true := by
  unfold checkRungR3Tree77 r3node76
  exact Bool.and_eq_true_iff.mpr ⟨r3node65_ok, r3node75_ok⟩

private def r3node77 : RungNoAncTree := .splitB 11 r3node46 r3node76

private theorem r3node77_ok : checkRungR3Tree77 3 20 9 13 1 4 r3node77 = true := by
  unfold checkRungR3Tree77 r3node77
  exact Bool.and_eq_true_iff.mpr ⟨r3node46_ok, r3node76_ok⟩

private def r3node84 : RungNoAncTree := (.splitT 2 (.splitB 29 (.splitJ 11 (.splitB 25 (.leaf 2 2 1 33) (.leaf 2 2 1 56)) (.leaf 2 2 1 93)) (.leaf 2 2 1 75)) (.splitB 29 (.splitJ 11 (.splitB 25 (.leaf 2 2 1 33) (.leaf 2 2 1 57)) (.leaf 2 2 1 93)) (.leaf 2 2 1 75)))

private theorem r3node84_ok : checkRungR3Tree77 21 37 9 13 1 4 r3node84 = true := by decide +kernel

private def r3node85 : RungNoAncTree := .splitB 20 r3node77 r3node84

private theorem r3node85_ok : checkRungR3Tree77 1 37 9 13 1 4 r3node85 = true := by
  unfold checkRungR3Tree77 r3node85
  exact Bool.and_eq_true_iff.mpr ⟨r3node77_ok, r3node84_ok⟩

private def r3node86 : RungNoAncTree := .splitJ 8 r3node29 r3node85

private theorem r3node86_ok : checkRungR3Tree77 1 37 3 13 1 4 r3node86 = true := by
  unfold checkRungR3Tree77 r3node86
  exact Bool.and_eq_true_iff.mpr ⟨r3node29_ok, r3node85_ok⟩

private def r3node88 : RungNoAncTree := (.splitJ 8 (.splitJ 5 (.leaf 2 2 1 37) (.leaf 2 2 1 74)) (.leaf 2 2 1 107))

private theorem r3node88_ok : checkRungR3Tree77 38 73 3 13 1 4 r3node88 = true := by decide +kernel

private def r3node89 : RungNoAncTree := .splitB 37 r3node86 r3node88

private theorem r3node89_ok : checkRungR3Tree77 1 73 3 13 1 4 r3node89 = true := by
  unfold checkRungR3Tree77 r3node89
  exact Bool.and_eq_true_iff.mpr ⟨r3node86_ok, r3node88_ok⟩

private def r3node90 : RungNoAncTree := .splitB 73 r3node89 (.leaf 2 2 1 177)

private theorem r3node90_ok : checkRungR3Tree77 1 145 3 13 1 4 r3node90 = true := by
  unfold checkRungR3Tree77 r3node90
  exact Bool.and_eq_true_iff.mpr ⟨r3node89_ok, (by decide +kernel)⟩

private def r3node91 : RungNoAncTree := .splitB 145 r3node90 (.leaf 2 2 2 249)

private theorem r3node91_ok : checkRungR3Tree77 1 290 3 13 1 4 r3node91 = true := by
  unfold checkRungR3Tree77 r3node91
  exact Bool.and_eq_true_iff.mpr ⟨r3node90_ok, (by decide +kernel)⟩

private def r3node92 : RungNoAncTree := .splitB 290 r3node91 (.leaf 2 2 4 296)

private theorem r3node92_ok : checkRungR3Tree77 1 579 3 13 1 7 r3node92 = true := by
  unfold checkRungR3Tree77 r3node92
  exact Bool.and_eq_true_iff.mpr ⟨r3node91_ok, (by decide +kernel)⟩

private def r3node96 : RungNoAncTree := (.splitB 128 (.splitB 66 (.splitB 35 (.splitB 19 (.leaf 2 2 1 89) (.leaf 2 2 1 120)) (.leaf 2 2 1 151)) (.leaf 2 2 1 204)) (.leaf 2 2 2 247))

private theorem r3node96_ok : checkRungR3Tree77 4 253 14 23 1 7 r3node96 = true := by decide +kernel

private def r3node99 : RungNoAncTree := (.splitT 4 (.splitB 378 (.leaf 2 2 3 297) (.leaf 2 2 5 310)) (.splitB 374 (.leaf 2 2 3 297) (.leaf 2 2 5 310)))

private theorem r3node99_ok : checkRungR3Tree77 254 502 14 23 1 7 r3node99 = true := by decide +kernel

private def r3node100 : RungNoAncTree := .splitB 253 r3node96 r3node99

private theorem r3node100_ok : checkRungR3Tree77 1 579 14 23 1 7 r3node100 = true := by
  unfold checkRungR3Tree77 r3node100
  exact Bool.and_eq_true_iff.mpr ⟨r3node96_ok, r3node99_ok⟩

private def r3node101 : RungNoAncTree := .splitJ 13 r3node92 r3node100

private theorem r3node101_ok : checkRungR3Tree77 1 579 3 23 1 14 r3node101 = true := by
  unfold checkRungR3Tree77 r3node101
  exact Bool.and_eq_true_iff.mpr ⟨r3node92_ok, r3node100_ok⟩

private def r3node106 : RungNoAncTree := (.splitT 7 (.splitJ 34 (.leaf 2 2 1 197) (.leaf 2 2 2 215)) (.splitB 18 (.splitJ 34 (.leaf 2 2 1 196) (.leaf 2 2 2 213)) (.splitJ 34 (.leaf 2 2 1 204) (.leaf 2 2 2 218))))

private theorem r3node106_ok : checkRungR3Tree77 5 31 24 44 1 14 r3node106 = true := by decide +kernel

private def r3node109 : RungNoAncTree := (.splitT 7 (.splitJ 34 (.leaf 2 2 1 212) (.leaf 2 2 2 226)) (.splitJ 34 (.leaf 2 2 1 212) (.leaf 2 2 2 226)))

private theorem r3node109_ok : checkRungR3Tree77 32 58 24 44 1 14 r3node109 = true := by decide +kernel

private def r3node110 : RungNoAncTree := .splitB 31 r3node106 r3node109

private theorem r3node110_ok : checkRungR3Tree77 5 58 24 44 1 14 r3node110 = true := by
  unfold checkRungR3Tree77 r3node110
  exact Bool.and_eq_true_iff.mpr ⟨r3node106_ok, r3node109_ok⟩

private def r3node117 : RungNoAncTree := (.splitT 7 (.splitJ 34 (.splitT 4 (.splitB 85 (.leaf 2 2 2 182) (.leaf 2 2 2 221)) (.splitB 85 (.leaf 2 2 2 182) (.leaf 2 2 2 221))) (.leaf 2 2 2 241)) (.splitJ 34 (.splitB 85 (.leaf 2 2 2 182) (.leaf 2 2 2 222)) (.leaf 2 2 2 241)))

private theorem r3node117_ok : checkRungR3Tree77 59 111 24 44 1 14 r3node117 = true := by decide +kernel

private def r3node118 : RungNoAncTree := .splitB 58 r3node110 r3node117

private theorem r3node118_ok : checkRungR3Tree77 5 111 24 44 1 14 r3node118 = true := by
  unfold checkRungR3Tree77 r3node118
  exact Bool.and_eq_true_iff.mpr ⟨r3node110_ok, r3node117_ok⟩

private def r3node125 : RungNoAncTree := (.splitJ 34 (.splitT 4 (.splitB 165 (.leaf 2 2 2 249) (.leaf 2 2 3 261)) (.splitB 165 (.leaf 2 2 2 249) (.leaf 2 2 3 261))) (.splitT 4 (.splitB 165 (.leaf 2 2 2 268) (.leaf 2 2 3 275)) (.splitB 165 (.leaf 2 2 2 268) (.leaf 2 2 3 275))))

private theorem r3node125_ok : checkRungR3Tree77 112 218 24 44 1 7 r3node125 = true := by decide +kernel

private def r3node130 : RungNoAncTree := (.splitJ 34 (.splitB 165 (.leaf 2 2 2 249) (.leaf 2 2 3 261)) (.splitB 165 (.splitB 138 (.leaf 2 2 2 268) (.leaf 2 2 3 258)) (.splitT 11 (.leaf 2 2 3 275) (.leaf 2 2 3 276))))

private theorem r3node130_ok : checkRungR3Tree77 112 218 24 44 8 14 r3node130 = true := by decide +kernel

private def r3node131 : RungNoAncTree := .splitT 7 r3node125 r3node130

private theorem r3node131_ok : checkRungR3Tree77 112 218 24 44 1 14 r3node131 = true := by
  unfold checkRungR3Tree77 r3node131
  exact Bool.and_eq_true_iff.mpr ⟨r3node125_ok, r3node130_ok⟩

private def r3node132 : RungNoAncTree := .splitB 111 r3node118 r3node131

private theorem r3node132_ok : checkRungR3Tree77 5 218 24 44 1 14 r3node132 = true := by
  unfold checkRungR3Tree77 r3node132
  exact Bool.and_eq_true_iff.mpr ⟨r3node118_ok, r3node131_ok⟩

private def r3node136 : RungNoAncTree := (.splitT 4 (.splitB 325 (.leaf 2 2 3 290) (.leaf 2 2 5 300)) (.splitB 325 (.splitJ 29 (.leaf 2 2 3 290) (.leaf 2 2 3 293)) (.leaf 2 2 5 300)))

private theorem r3node136_ok : checkRungR3Tree77 219 432 24 34 1 7 r3node136 = true := by decide +kernel

private def r3node141 : RungNoAncTree := (.splitT 2 (.splitB 287 (.leaf 2 2 3 295) (.leaf 2 2 4 304)) (.splitB 287 (.splitJ 39 (.leaf 2 2 4 280) (.leaf 2 2 4 284)) (.splitJ 39 (.leaf 2 2 4 304) (.leaf 2 2 4 305))))

private theorem r3node141_ok : checkRungR3Tree77 219 355 35 44 1 4 r3node141 = true := by decide +kernel

private def r3node144 : RungNoAncTree := (.splitB 287 (.splitJ 39 (.leaf 2 2 4 280) (.leaf 2 2 4 284)) (.splitJ 39 (.leaf 2 2 4 304) (.leaf 2 2 4 305)))

private theorem r3node144_ok : checkRungR3Tree77 219 355 35 44 5 7 r3node144 = true := by decide +kernel

private def r3node145 : RungNoAncTree := .splitT 4 r3node141 r3node144

private theorem r3node145_ok : checkRungR3Tree77 219 432 35 44 1 7 r3node145 = true := by
  unfold checkRungR3Tree77 r3node145
  exact Bool.and_eq_true_iff.mpr ⟨r3node141_ok, r3node144_ok⟩

private def r3node146 : RungNoAncTree := .splitJ 34 r3node136 r3node145

private theorem r3node146_ok : checkRungR3Tree77 219 432 24 44 1 7 r3node146 = true := by
  unfold checkRungR3Tree77 r3node146
  exact Bool.and_eq_true_iff.mpr ⟨r3node136_ok, r3node145_ok⟩

private def r3node148 : RungNoAncTree := (.splitB 325 (.splitJ 29 (.leaf 2 2 3 290) (.leaf 2 2 3 293)) (.leaf 2 2 5 300))

private theorem r3node148_ok : checkRungR3Tree77 219 432 24 34 8 14 r3node148 = true := by decide +kernel

private def r3node155 : RungNoAncTree := (.splitB 287 (.splitT 11 (.splitJ 39 (.leaf 2 2 4 280) (.leaf 2 2 4 284)) (.splitJ 40 (.leaf 2 2 4 280) (.leaf 2 2 4 284))) (.splitT 11 (.splitJ 39 (.leaf 2 2 4 304) (.leaf 2 2 4 305)) (.splitJ 40 (.leaf 2 2 4 304) (.leaf 2 2 4 305))))

private theorem r3node155_ok : checkRungR3Tree77 219 432 35 44 8 14 r3node155 = true := by decide +kernel

private def r3node156 : RungNoAncTree := .splitJ 34 r3node148 r3node155

private theorem r3node156_ok : checkRungR3Tree77 219 432 24 44 8 14 r3node156 = true := by
  unfold checkRungR3Tree77 r3node156
  exact Bool.and_eq_true_iff.mpr ⟨r3node148_ok, r3node155_ok⟩

private def r3node157 : RungNoAncTree := .splitT 7 r3node146 r3node156

private theorem r3node157_ok : checkRungR3Tree77 219 432 24 44 1 14 r3node157 = true := by
  unfold checkRungR3Tree77 r3node157
  exact Bool.and_eq_true_iff.mpr ⟨r3node146_ok, r3node156_ok⟩

private def r3node158 : RungNoAncTree := .splitB 218 r3node132 r3node157

private theorem r3node158_ok : checkRungR3Tree77 1 579 24 44 1 14 r3node158 = true := by
  unfold checkRungR3Tree77 r3node158
  exact Bool.and_eq_true_iff.mpr ⟨r3node132_ok, r3node157_ok⟩

private def r3node159 : RungNoAncTree := .splitJ 23 r3node101 r3node158

private theorem r3node159_ok : checkRungR3Tree77 1 579 3 44 1 28 r3node159 = true := by
  unfold checkRungR3Tree77 r3node159
  exact Bool.and_eq_true_iff.mpr ⟨r3node101_ok, r3node158_ok⟩

private def r3node165 : RungNoAncTree := (.splitT 4 (.splitB 32 (.splitJ 54 (.leaf 2 2 2 258) (.leaf 2 2 3 257)) (.leaf 2 2 2 261)) (.splitB 31 (.splitJ 54 (.leaf 2 2 2 257) (.leaf 2 2 3 256)) (.splitJ 54 (.leaf 2 2 2 261) (.leaf 2 2 3 259))))

private theorem r3node165_ok : checkRungR3Tree77 16 43 45 64 1 7 r3node165 = true := by decide +kernel

private def r3node168 : RungNoAncTree := (.splitB 29 (.splitJ 54 (.leaf 2 2 2 256) (.leaf 2 2 3 255)) (.splitJ 54 (.leaf 2 2 2 260) (.leaf 2 2 3 258)))

private theorem r3node168_ok : checkRungR3Tree77 16 43 45 64 8 14 r3node168 = true := by decide +kernel

private def r3node169 : RungNoAncTree := .splitT 7 r3node165 r3node168

private theorem r3node169_ok : checkRungR3Tree77 16 43 45 64 1 14 r3node169 = true := by
  unfold checkRungR3Tree77 r3node169
  exact Bool.and_eq_true_iff.mpr ⟨r3node165_ok, r3node168_ok⟩

private def r3node173 : RungNoAncTree := (.splitT 4 (.splitT 2 (.leaf 2 2 3 280) (.splitJ 73 (.leaf 2 2 3 280) (.leaf 2 2 4 275))) (.splitJ 73 (.leaf 2 2 3 280) (.leaf 2 2 4 275)))

private theorem r3node173_ok : checkRungR3Tree77 26 43 65 83 1 7 r3node173 = true := by decide +kernel

private def r3node177 : RungNoAncTree := (.splitT 11 (.splitJ 73 (.leaf 2 2 3 280) (.leaf 2 2 4 274)) (.splitJ 73 (.leaf 2 2 3 279) (.splitJ 78 (.leaf 2 2 3 292) (.leaf 2 2 4 283))))

private theorem r3node177_ok : checkRungR3Tree77 26 34 65 82 8 14 r3node177 = true := by decide +kernel

private def r3node180 : RungNoAncTree := (.splitT 11 (.splitJ 72 (.leaf 2 2 3 281) (.leaf 2 2 4 273)) (.splitJ 72 (.leaf 2 2 3 281) (.leaf 2 2 4 273)))

private theorem r3node180_ok : checkRungR3Tree77 35 43 65 82 8 14 r3node180 = true := by decide +kernel

private def r3node181 : RungNoAncTree := .splitB 34 r3node177 r3node180

private theorem r3node181_ok : checkRungR3Tree77 26 43 65 83 8 14 r3node181 = true := by
  unfold checkRungR3Tree77 r3node181
  exact Bool.and_eq_true_iff.mpr ⟨r3node177_ok, r3node180_ok⟩

private def r3node182 : RungNoAncTree := .splitT 7 r3node173 r3node181

private theorem r3node182_ok : checkRungR3Tree77 16 43 65 84 1 14 r3node182 = true := by
  unfold checkRungR3Tree77 r3node182
  exact Bool.and_eq_true_iff.mpr ⟨r3node173_ok, r3node181_ok⟩

private def r3node183 : RungNoAncTree := .splitJ 64 r3node169 r3node182

private theorem r3node183_ok : checkRungR3Tree77 9 43 45 84 1 14 r3node183 = true := by
  unfold checkRungR3Tree77 r3node183
  exact Bool.and_eq_true_iff.mpr ⟨r3node169_ok, r3node182_ok⟩

private def r3node186 : RungNoAncTree := (.splitB 27 (.splitJ 54 (.leaf 2 2 2 256) (.leaf 2 2 3 254)) (.splitJ 54 (.leaf 2 2 2 260) (.leaf 2 2 3 258)))

private theorem r3node186_ok : checkRungR3Tree77 9 43 45 64 15 28 r3node186 = true := by decide +kernel

private def r3node194 : RungNoAncTree := (.splitT 21 (.splitJ 74 (.leaf 2 2 3 279) (.splitT 18 (.leaf 2 2 4 276) (.leaf 2 2 4 275))) (.splitJ 74 (.leaf 2 2 3 280) (.splitB 27 (.splitT 24 (.splitJ 78 (.leaf 2 2 4 275) .empty) (.splitJ 78 (.leaf 2 2 4 275) (.leaf 2 2 4 282))) (.leaf 2 2 4 276))))

private theorem r3node194_ok : checkRungR3Tree77 19 31 65 84 15 28 r3node194 = true := by decide +kernel

private def r3node197 : RungNoAncTree := (.splitT 21 (.splitJ 73 (.leaf 2 2 3 280) (.leaf 2 2 4 274)) (.splitJ 73 (.leaf 2 2 3 282) (.leaf 2 2 4 274)))

private theorem r3node197_ok : checkRungR3Tree77 32 43 65 84 15 28 r3node197 = true := by decide +kernel

private def r3node198 : RungNoAncTree := .splitB 31 r3node194 r3node197

private theorem r3node198_ok : checkRungR3Tree77 9 43 65 84 15 28 r3node198 = true := by
  unfold checkRungR3Tree77 r3node198
  exact Bool.and_eq_true_iff.mpr ⟨r3node194_ok, r3node197_ok⟩

private def r3node199 : RungNoAncTree := .splitJ 64 r3node186 r3node198

private theorem r3node199_ok : checkRungR3Tree77 9 43 45 84 15 28 r3node199 = true := by
  unfold checkRungR3Tree77 r3node199
  exact Bool.and_eq_true_iff.mpr ⟨r3node186_ok, r3node198_ok⟩

private def r3node200 : RungNoAncTree := .splitT 14 r3node183 r3node199

private theorem r3node200_ok : checkRungR3Tree77 9 43 45 84 1 28 r3node200 = true := by
  unfold checkRungR3Tree77 r3node200
  exact Bool.and_eq_true_iff.mpr ⟨r3node183_ok, r3node199_ok⟩

private def r3node206 : RungNoAncTree := (.splitJ 62 (.splitT 4 (.leaf 2 2 2 264) (.splitB 61 (.leaf 2 2 2 264) (.leaf 2 2 2 269))) (.splitT 4 (.leaf 2 2 3 279) (.splitB 61 (.splitJ 71 (.leaf 2 2 3 279) (.leaf 2 2 3 291)) (.leaf 2 2 3 282))))

private theorem r3node206_ok : checkRungR3Tree77 44 78 45 79 1 7 r3node206 = true := by decide +kernel

private def r3node210 : RungNoAncTree := (.splitJ 62 (.splitB 61 (.leaf 2 2 2 264) (.leaf 2 2 2 269)) (.splitB 61 (.splitJ 71 (.leaf 2 2 3 279) (.leaf 2 2 3 291)) (.leaf 2 2 3 282)))

private theorem r3node210_ok : checkRungR3Tree77 44 78 45 79 8 13 r3node210 = true := by decide +kernel

private def r3node211 : RungNoAncTree := .splitT 7 r3node206 r3node210

private theorem r3node211_ok : checkRungR3Tree77 44 78 45 79 1 13 r3node211 = true := by
  unfold checkRungR3Tree77 r3node211
  exact Bool.and_eq_true_iff.mpr ⟨r3node206_ok, r3node210_ok⟩

private def r3node218 : RungNoAncTree := (.splitJ 62 (.splitB 61 (.leaf 2 2 2 264) (.splitJ 53 (.leaf 2 2 2 269) (.leaf 2 2 3 265))) (.splitB 61 (.splitT 20 (.splitJ 71 (.leaf 2 2 3 279) (.leaf 2 2 3 291)) (.splitJ 71 (.leaf 2 2 3 279) (.leaf 2 2 3 291))) (.leaf 2 2 3 282)))

private theorem r3node218_ok : checkRungR3Tree77 44 78 45 79 14 26 r3node218 = true := by decide +kernel

private def r3node219 : RungNoAncTree := .splitT 13 r3node211 r3node218

private theorem r3node219_ok : checkRungR3Tree77 44 78 45 84 1 28 r3node219 = true := by
  unfold checkRungR3Tree77 r3node219
  exact Bool.and_eq_true_iff.mpr ⟨r3node211_ok, r3node218_ok⟩

private def r3node220 : RungNoAncTree := .splitB 43 r3node200 r3node219

private theorem r3node220_ok : checkRungR3Tree77 9 78 45 84 1 28 r3node220 = true := by
  unfold checkRungR3Tree77 r3node220
  exact Bool.and_eq_true_iff.mpr ⟨r3node200_ok, r3node219_ok⟩

private def r3node227 : RungNoAncTree := (.splitT 3 (.splitB 113 (.splitJ 52 (.leaf 2 2 3 246) (.leaf 2 2 3 267)) (.splitJ 52 (.leaf 2 2 3 263) (.leaf 2 2 3 278))) (.splitB 113 (.splitJ 52 (.leaf 2 2 3 246) (.leaf 2 2 3 267)) (.splitJ 52 (.leaf 2 2 3 263) (.leaf 2 2 3 278))))

private theorem r3node227_ok : checkRungR3Tree77 79 147 45 59 1 6 r3node227 = true := by decide +kernel

private def r3node232 : RungNoAncTree := (.splitB 113 (.splitT 2 (.leaf 2 2 3 281) (.splitB 96 (.leaf 2 2 3 281) (.leaf 2 2 3 284))) (.splitT 2 (.leaf 2 2 3 287) (.splitB 130 (.leaf 2 2 3 287) (.leaf 2 2 4 271))))

private theorem r3node232_ok : checkRungR3Tree77 79 147 60 74 1 3 r3node232 = true := by decide +kernel

private def r3node235 : RungNoAncTree := (.splitB 113 (.splitB 96 (.leaf 2 2 3 281) (.leaf 2 2 3 284)) (.splitB 130 (.leaf 2 2 3 287) (.leaf 2 2 4 271)))

private theorem r3node235_ok : checkRungR3Tree77 79 147 60 74 4 6 r3node235 = true := by decide +kernel

private def r3node236 : RungNoAncTree := .splitT 3 r3node232 r3node235

private theorem r3node236_ok : checkRungR3Tree77 79 147 60 74 1 6 r3node236 = true := by
  unfold checkRungR3Tree77 r3node236
  exact Bool.and_eq_true_iff.mpr ⟨r3node232_ok, r3node235_ok⟩

private def r3node237 : RungNoAncTree := .splitJ 59 r3node227 r3node236

private theorem r3node237_ok : checkRungR3Tree77 79 147 45 74 1 6 r3node237 = true := by
  unfold checkRungR3Tree77 r3node237
  exact Bool.and_eq_true_iff.mpr ⟨r3node227_ok, r3node236_ok⟩

private def r3node240 : RungNoAncTree := (.splitB 113 (.splitJ 52 (.leaf 2 2 3 246) (.leaf 2 2 3 267)) (.splitJ 52 (.leaf 2 2 3 263) (.leaf 2 2 3 278)))

private theorem r3node240_ok : checkRungR3Tree77 79 147 45 59 7 12 r3node240 = true := by decide +kernel

private def r3node247 : RungNoAncTree := (.splitT 9 (.splitB 96 (.splitJ 67 (.leaf 2 2 3 281) (.leaf 2 2 3 291)) (.splitJ 65 (.leaf 2 2 3 284) (.leaf 2 2 4 273))) (.splitB 96 (.splitJ 67 (.leaf 2 2 3 281) (.leaf 2 2 3 291)) (.splitJ 65 (.leaf 2 2 3 284) (.leaf 2 2 4 273))))

private theorem r3node247_ok : checkRungR3Tree77 79 113 60 74 7 12 r3node247 = true := by decide +kernel

private def r3node254 : RungNoAncTree := (.splitT 9 (.splitB 130 (.splitJ 64 (.leaf 2 2 3 287) (.leaf 2 2 4 275)) (.splitJ 63 (.leaf 2 2 3 291) (.leaf 2 2 4 278))) (.splitB 130 (.splitJ 64 (.leaf 2 2 3 287) (.leaf 2 2 4 275)) (.splitJ 63 (.leaf 2 2 3 291) (.leaf 2 2 4 278))))

private theorem r3node254_ok : checkRungR3Tree77 114 147 60 74 7 12 r3node254 = true := by decide +kernel

private def r3node255 : RungNoAncTree := .splitB 113 r3node247 r3node254

private theorem r3node255_ok : checkRungR3Tree77 79 147 60 74 7 12 r3node255 = true := by
  unfold checkRungR3Tree77 r3node255
  exact Bool.and_eq_true_iff.mpr ⟨r3node247_ok, r3node254_ok⟩

private def r3node256 : RungNoAncTree := .splitJ 59 r3node240 r3node255

private theorem r3node256_ok : checkRungR3Tree77 79 147 45 74 7 12 r3node256 = true := by
  unfold checkRungR3Tree77 r3node256
  exact Bool.and_eq_true_iff.mpr ⟨r3node240_ok, r3node255_ok⟩

private def r3node257 : RungNoAncTree := .splitT 6 r3node237 r3node256

private theorem r3node257_ok : checkRungR3Tree77 79 147 45 74 1 12 r3node257 = true := by
  unfold checkRungR3Tree77 r3node257
  exact Bool.and_eq_true_iff.mpr ⟨r3node237_ok, r3node256_ok⟩

private def r3node263 : RungNoAncTree := (.splitB 113 (.splitJ 52 (.leaf 2 2 3 246) (.leaf 2 2 3 267)) (.splitJ 52 (.leaf 2 2 3 263) (.splitT 16 (.splitB 130 (.leaf 2 2 3 278) (.leaf 2 2 3 283)) (.splitB 130 (.leaf 2 2 3 278) (.leaf 2 2 3 283)))))

private theorem r3node263_ok : checkRungR3Tree77 79 147 45 59 13 24 r3node263 = true := by decide +kernel

private def r3node270 : RungNoAncTree := (.splitT 18 (.splitB 96 (.splitJ 67 (.leaf 2 2 3 281) (.leaf 2 2 3 291)) (.splitJ 65 (.leaf 2 2 3 284) (.leaf 2 2 4 273))) (.splitB 96 (.splitJ 67 (.leaf 2 2 3 281) (.leaf 2 2 3 291)) (.splitJ 65 (.leaf 2 2 3 284) (.leaf 2 2 4 273))))

private theorem r3node270_ok : checkRungR3Tree77 79 113 60 74 13 24 r3node270 = true := by decide +kernel

private def r3node275 : RungNoAncTree := (.splitT 15 (.splitJ 64 (.leaf 2 2 3 287) (.splitB 122 (.leaf 2 2 4 275) (.leaf 2 2 4 278))) (.splitJ 64 (.leaf 2 2 3 287) (.splitB 122 (.leaf 2 2 4 275) (.leaf 2 2 4 278))))

private theorem r3node275_ok : checkRungR3Tree77 114 130 60 69 13 18 r3node275 = true := by decide +kernel

private def r3node280 : RungNoAncTree := (.splitT 15 (.splitJ 63 (.leaf 2 2 3 291) (.splitB 139 (.leaf 2 2 4 278) (.leaf 2 2 4 281))) (.splitJ 63 (.leaf 2 2 3 291) (.splitB 139 (.leaf 2 2 4 278) (.leaf 2 2 4 281))))

private theorem r3node280_ok : checkRungR3Tree77 131 147 60 69 13 18 r3node280 = true := by decide +kernel

private def r3node281 : RungNoAncTree := .splitB 130 r3node275 r3node280

private theorem r3node281_ok : checkRungR3Tree77 114 147 60 69 13 18 r3node281 = true := by
  unfold checkRungR3Tree77 r3node281
  exact Bool.and_eq_true_iff.mpr ⟨r3node275_ok, r3node280_ok⟩

private def r3node288 : RungNoAncTree := (.splitB 130 (.splitJ 64 (.leaf 2 2 3 287) (.splitT 21 (.splitB 122 (.leaf 2 2 4 275) (.leaf 2 2 4 278)) (.splitB 122 (.leaf 2 2 4 277) (.leaf 2 2 4 280)))) (.splitJ 63 (.leaf 2 2 3 291) (.splitB 139 (.leaf 2 2 4 278) (.leaf 2 2 4 281))))

private theorem r3node288_ok : checkRungR3Tree77 114 147 60 69 19 23 r3node288 = true := by decide +kernel

private def r3node289 : RungNoAncTree := .splitT 18 r3node281 r3node288

private theorem r3node289_ok : checkRungR3Tree77 114 147 60 74 13 24 r3node289 = true := by
  unfold checkRungR3Tree77 r3node289
  exact Bool.and_eq_true_iff.mpr ⟨r3node281_ok, r3node288_ok⟩

private def r3node290 : RungNoAncTree := .splitB 113 r3node270 r3node289

private theorem r3node290_ok : checkRungR3Tree77 79 147 60 74 13 24 r3node290 = true := by
  unfold checkRungR3Tree77 r3node290
  exact Bool.and_eq_true_iff.mpr ⟨r3node270_ok, r3node289_ok⟩

private def r3node291 : RungNoAncTree := .splitJ 59 r3node263 r3node290

private theorem r3node291_ok : checkRungR3Tree77 79 147 45 74 13 24 r3node291 = true := by
  unfold checkRungR3Tree77 r3node291
  exact Bool.and_eq_true_iff.mpr ⟨r3node263_ok, r3node290_ok⟩

private def r3node292 : RungNoAncTree := .splitT 12 r3node257 r3node291

private theorem r3node292_ok : checkRungR3Tree77 79 147 45 84 1 28 r3node292 = true := by
  unfold checkRungR3Tree77 r3node292
  exact Bool.and_eq_true_iff.mpr ⟨r3node257_ok, r3node291_ok⟩

private def r3node293 : RungNoAncTree := .splitB 78 r3node220 r3node292

private theorem r3node293_ok : checkRungR3Tree77 9 147 45 85 1 28 r3node293 = true := by
  unfold checkRungR3Tree77 r3node293
  exact Bool.and_eq_true_iff.mpr ⟨r3node220_ok, r3node292_ok⟩

private def r3node296 : RungNoAncTree := (.splitT 2 (.splitB 182 (.leaf 2 2 3 278) (.leaf 2 2 3 291)) (.splitB 182 (.leaf 2 2 3 278) (.leaf 2 2 3 291)))

private theorem r3node296_ok : checkRungR3Tree77 148 216 45 54 1 3 r3node296 = true := by decide +kernel

private def r3node300 : RungNoAncTree := (.splitT 2 (.splitB 181 (.leaf 2 2 3 289) (.leaf 2 2 4 282)) (.splitB 181 (.splitJ 59 (.leaf 2 2 3 289) (.leaf 2 2 4 277)) (.leaf 2 2 4 282)))

private theorem r3node300_ok : checkRungR3Tree77 148 216 55 64 1 3 r3node300 = true := by decide +kernel

private def r3node301 : RungNoAncTree := .splitJ 54 r3node296 r3node300

private theorem r3node301_ok : checkRungR3Tree77 148 216 45 64 1 3 r3node301 = true := by
  unfold checkRungR3Tree77 r3node301
  exact Bool.and_eq_true_iff.mpr ⟨r3node296_ok, r3node300_ok⟩

private def r3node305 : RungNoAncTree := (.splitT 2 (.splitB 251 (.leaf 2 2 4 287) (.leaf 2 2 4 298)) (.splitB 251 (.splitJ 49 (.leaf 2 2 4 287) (.leaf 2 2 4 291)) (.leaf 2 2 4 298)))

private theorem r3node305_ok : checkRungR3Tree77 217 285 45 64 1 3 r3node305 = true := by decide +kernel

private def r3node306 : RungNoAncTree := .splitB 216 r3node301 r3node305

private theorem r3node306_ok : checkRungR3Tree77 148 285 45 64 1 3 r3node306 = true := by
  unfold checkRungR3Tree77 r3node306
  exact Bool.and_eq_true_iff.mpr ⟨r3node301_ok, r3node305_ok⟩

private def r3node309 : RungNoAncTree := (.splitB 182 (.splitJ 49 (.leaf 2 2 3 278) (.leaf 2 2 3 284)) (.splitJ 49 (.leaf 2 2 3 291) (.leaf 2 2 4 277)))

private theorem r3node309_ok : checkRungR3Tree77 148 216 45 54 4 6 r3node309 = true := by decide +kernel

private def r3node314 : RungNoAncTree := (.splitT 5 (.splitJ 59 (.leaf 2 2 3 289) (.splitB 164 (.leaf 2 2 4 277) (.leaf 2 2 4 283))) (.splitJ 59 (.leaf 2 2 3 289) (.splitB 164 (.leaf 2 2 4 277) (.leaf 2 2 4 283))))

private theorem r3node314_ok : checkRungR3Tree77 148 181 55 64 4 6 r3node314 = true := by decide +kernel

private def r3node317 : RungNoAncTree := (.splitT 5 (.splitB 198 (.leaf 2 2 4 282) (.leaf 2 2 4 288)) (.splitB 198 (.leaf 2 2 4 282) (.leaf 2 2 4 288)))

private theorem r3node317_ok : checkRungR3Tree77 182 215 55 64 4 6 r3node317 = true := by decide +kernel

private def r3node318 : RungNoAncTree := .splitB 181 r3node314 r3node317

private theorem r3node318_ok : checkRungR3Tree77 148 216 55 64 4 6 r3node318 = true := by
  unfold checkRungR3Tree77 r3node318
  exact Bool.and_eq_true_iff.mpr ⟨r3node314_ok, r3node317_ok⟩

private def r3node319 : RungNoAncTree := .splitJ 54 r3node309 r3node318

private theorem r3node319_ok : checkRungR3Tree77 148 216 45 64 4 6 r3node319 = true := by
  unfold checkRungR3Tree77 r3node319
  exact Bool.and_eq_true_iff.mpr ⟨r3node309_ok, r3node318_ok⟩

private def r3node321 : RungNoAncTree := (.splitB 251 (.splitJ 49 (.leaf 2 2 4 287) (.leaf 2 2 4 291)) (.leaf 2 2 4 298))

private theorem r3node321_ok : checkRungR3Tree77 217 285 45 64 4 6 r3node321 = true := by decide +kernel

private def r3node322 : RungNoAncTree := .splitB 216 r3node319 r3node321

private theorem r3node322_ok : checkRungR3Tree77 148 285 45 64 4 6 r3node322 = true := by
  unfold checkRungR3Tree77 r3node322
  exact Bool.and_eq_true_iff.mpr ⟨r3node319_ok, r3node321_ok⟩

private def r3node323 : RungNoAncTree := .splitT 3 r3node306 r3node322

private theorem r3node323_ok : checkRungR3Tree77 148 285 45 64 1 6 r3node323 = true := by
  unfold checkRungR3Tree77 r3node323
  exact Bool.and_eq_true_iff.mpr ⟨r3node306_ok, r3node322_ok⟩

private def r3node326 : RungNoAncTree := (.splitT 9 (.splitJ 49 (.leaf 2 2 3 278) (.leaf 2 2 3 284)) (.splitJ 49 (.leaf 2 2 3 278) (.leaf 2 2 3 284)))

private theorem r3node326_ok : checkRungR3Tree77 148 182 45 54 7 11 r3node326 = true := by decide +kernel

private def r3node330 : RungNoAncTree := (.splitT 9 (.splitJ 49 (.leaf 2 2 3 291) (.leaf 2 2 4 277)) (.splitJ 49 (.leaf 2 2 3 291) (.splitB 199 (.leaf 2 2 4 277) (.leaf 2 2 4 284))))

private theorem r3node330_ok : checkRungR3Tree77 183 216 45 54 7 11 r3node330 = true := by decide +kernel

private def r3node331 : RungNoAncTree := .splitB 182 r3node326 r3node330

private theorem r3node331_ok : checkRungR3Tree77 148 216 45 54 7 11 r3node331 = true := by
  unfold checkRungR3Tree77 r3node331
  exact Bool.and_eq_true_iff.mpr ⟨r3node326_ok, r3node330_ok⟩

private def r3node334 : RungNoAncTree := (.splitJ 59 (.splitB 164 (.leaf 2 2 3 289) (.leaf 2 2 4 276)) (.splitB 164 (.leaf 2 2 4 277) (.leaf 2 2 4 283)))

private theorem r3node334_ok : checkRungR3Tree77 148 181 55 64 7 9 r3node334 = true := by decide +kernel

private def r3node338 : RungNoAncTree := (.splitJ 59 (.splitB 164 (.leaf 2 2 3 289) (.leaf 2 2 4 276)) (.splitB 164 (.splitB 156 (.leaf 2 2 4 277) (.leaf 2 2 4 280)) (.leaf 2 2 4 283)))

private theorem r3node338_ok : checkRungR3Tree77 148 181 55 64 10 11 r3node338 = true := by decide +kernel

private def r3node339 : RungNoAncTree := .splitT 9 r3node334 r3node338

private theorem r3node339_ok : checkRungR3Tree77 148 181 55 64 7 11 r3node339 = true := by
  unfold checkRungR3Tree77 r3node339
  exact Bool.and_eq_true_iff.mpr ⟨r3node334_ok, r3node338_ok⟩

private def r3node343 : RungNoAncTree := (.splitT 9 (.splitB 198 (.leaf 2 2 4 282) (.leaf 2 2 4 288)) (.splitB 198 (.splitJ 57 (.leaf 2 2 4 282) (.leaf 2 2 4 286)) (.leaf 2 2 4 288)))

private theorem r3node343_ok : checkRungR3Tree77 182 215 55 64 7 11 r3node343 = true := by decide +kernel

private def r3node344 : RungNoAncTree := .splitB 181 r3node339 r3node343

private theorem r3node344_ok : checkRungR3Tree77 148 216 55 64 7 11 r3node344 = true := by
  unfold checkRungR3Tree77 r3node344
  exact Bool.and_eq_true_iff.mpr ⟨r3node339_ok, r3node343_ok⟩

private def r3node345 : RungNoAncTree := .splitJ 54 r3node331 r3node344

private theorem r3node345_ok : checkRungR3Tree77 148 216 45 64 7 11 r3node345 = true := by
  unfold checkRungR3Tree77 r3node345
  exact Bool.and_eq_true_iff.mpr ⟨r3node331_ok, r3node344_ok⟩

private def r3node350 : RungNoAncTree := (.splitB 251 (.splitJ 49 (.leaf 2 2 4 287) (.splitT 8 (.splitB 233 (.leaf 2 2 4 291) (.leaf 2 2 4 296)) (.splitB 233 (.leaf 2 2 4 291) (.leaf 2 2 4 296)))) (.leaf 2 2 4 298))

private theorem r3node350_ok : checkRungR3Tree77 217 285 45 54 7 9 r3node350 = true := by decide +kernel

private def r3node353 : RungNoAncTree := (.splitB 251 (.splitJ 49 (.leaf 2 2 4 287) (.splitB 233 (.leaf 2 2 4 291) (.leaf 2 2 4 296))) (.leaf 2 2 4 298))

private theorem r3node353_ok : checkRungR3Tree77 217 285 45 54 10 11 r3node353 = true := by decide +kernel

private def r3node354 : RungNoAncTree := .splitT 9 r3node350 r3node353

private theorem r3node354_ok : checkRungR3Tree77 217 285 45 64 7 11 r3node354 = true := by
  unfold checkRungR3Tree77 r3node354
  exact Bool.and_eq_true_iff.mpr ⟨r3node350_ok, r3node353_ok⟩

private def r3node355 : RungNoAncTree := .splitB 216 r3node345 r3node354

private theorem r3node355_ok : checkRungR3Tree77 148 285 45 64 7 11 r3node355 = true := by
  unfold checkRungR3Tree77 r3node355
  exact Bool.and_eq_true_iff.mpr ⟨r3node345_ok, r3node354_ok⟩

private def r3node356 : RungNoAncTree := .splitT 6 r3node323 r3node355

private theorem r3node356_ok : checkRungR3Tree77 148 285 45 64 1 11 r3node356 = true := by
  unfold checkRungR3Tree77 r3node356
  exact Bool.and_eq_true_iff.mpr ⟨r3node323_ok, r3node355_ok⟩

private def r3node359 : RungNoAncTree := (.splitT 15 (.splitJ 49 (.leaf 2 2 3 278) (.leaf 2 2 3 284)) (.splitB 165 (.leaf 2 2 3 282) (.leaf 2 2 3 288)))

private theorem r3node359_ok : checkRungR3Tree77 148 182 45 54 12 18 r3node359 = true := by decide +kernel

private def r3node363 : RungNoAncTree := (.splitT 15 (.splitJ 49 (.leaf 2 2 3 291) (.splitB 199 (.leaf 2 2 4 277) (.leaf 2 2 4 284))) (.splitJ 51 (.leaf 2 2 4 275) (.leaf 2 2 4 280)))

private theorem r3node363_ok : checkRungR3Tree77 183 216 45 54 12 18 r3node363 = true := by decide +kernel

private def r3node364 : RungNoAncTree := .splitB 182 r3node359 r3node363

private theorem r3node364_ok : checkRungR3Tree77 148 216 45 54 12 21 r3node364 = true := by
  unfold checkRungR3Tree77 r3node364
  exact Bool.and_eq_true_iff.mpr ⟨r3node359_ok, r3node363_ok⟩

private def r3node370 : RungNoAncTree := (.splitT 14 (.splitB 164 (.leaf 2 2 3 289) (.splitT 13 (.leaf 2 2 4 276) (.splitJ 57 (.leaf 2 2 4 276) (.leaf 2 2 4 280)))) (.splitB 164 (.leaf 2 2 3 289) (.splitJ 57 (.leaf 2 2 4 276) (.leaf 2 2 4 280))))

private theorem r3node370_ok : checkRungR3Tree77 148 181 55 59 12 16 r3node370 = true := by decide +kernel

private def r3node377 : RungNoAncTree := (.splitB 164 (.splitT 13 (.splitB 156 (.leaf 2 2 4 277) (.leaf 2 2 4 280)) (.splitB 156 (.leaf 2 2 4 277) (.leaf 2 2 4 280))) (.splitT 13 (.splitB 172 (.leaf 2 2 4 283) (.leaf 2 2 4 285)) (.splitB 172 (.leaf 2 2 4 283) (.leaf 2 2 4 285))))

private theorem r3node377_ok : checkRungR3Tree77 148 180 60 64 12 14 r3node377 = true := by decide +kernel

private def r3node381 : RungNoAncTree := (.splitB 164 (.splitB 156 (.splitJ 62 (.leaf 2 2 4 277) (.leaf 2 2 4 281)) (.leaf 2 2 4 280)) (.splitB 172 (.leaf 2 2 4 283) (.leaf 2 2 4 285)))

private theorem r3node381_ok : checkRungR3Tree77 148 180 60 64 15 16 r3node381 = true := by decide +kernel

private def r3node382 : RungNoAncTree := .splitT 14 r3node377 r3node381

private theorem r3node382_ok : checkRungR3Tree77 148 181 60 64 12 16 r3node382 = true := by
  unfold checkRungR3Tree77 r3node382
  exact Bool.and_eq_true_iff.mpr ⟨r3node377_ok, r3node381_ok⟩

private def r3node383 : RungNoAncTree := .splitJ 59 r3node370 r3node382

private theorem r3node383_ok : checkRungR3Tree77 148 181 55 64 12 16 r3node383 = true := by
  unfold checkRungR3Tree77 r3node383
  exact Bool.and_eq_true_iff.mpr ⟨r3node370_ok, r3node382_ok⟩

private def r3node387 : RungNoAncTree := (.splitB 198 (.splitT 13 (.splitJ 57 (.leaf 2 2 4 282) (.leaf 2 2 4 286)) (.splitJ 57 (.leaf 2 2 4 282) (.leaf 2 2 4 286))) (.leaf 2 2 4 288))

private theorem r3node387_ok : checkRungR3Tree77 182 215 55 59 12 14 r3node387 = true := by decide +kernel

private def r3node390 : RungNoAncTree := (.splitB 198 (.splitJ 57 (.leaf 2 2 4 282) (.leaf 2 2 4 286)) (.splitB 207 (.leaf 2 2 4 288) (.leaf 2 2 4 291)))

private theorem r3node390_ok : checkRungR3Tree77 182 215 55 59 15 16 r3node390 = true := by decide +kernel

private def r3node391 : RungNoAncTree := .splitT 14 r3node387 r3node390

private theorem r3node391_ok : checkRungR3Tree77 182 215 55 64 12 16 r3node391 = true := by
  unfold checkRungR3Tree77 r3node391
  exact Bool.and_eq_true_iff.mpr ⟨r3node387_ok, r3node390_ok⟩

private def r3node392 : RungNoAncTree := .splitB 181 r3node383 r3node391

private theorem r3node392_ok : checkRungR3Tree77 148 215 55 64 12 16 r3node392 = true := by
  unfold checkRungR3Tree77 r3node392
  exact Bool.and_eq_true_iff.mpr ⟨r3node383_ok, r3node391_ok⟩

private def r3node394 : RungNoAncTree := (.splitB 164 (.leaf 2 2 3 289) (.splitJ 57 (.leaf 2 2 4 276) (.leaf 2 2 4 280)))

private theorem r3node394_ok : checkRungR3Tree77 148 181 55 59 17 21 r3node394 = true := by decide +kernel

private def r3node399 : RungNoAncTree := (.splitT 19 (.splitB 156 (.splitJ 62 (.leaf 2 2 4 277) (.leaf 2 2 4 281)) (.leaf 2 2 4 280)) (.splitB 156 (.splitJ 62 (.leaf 2 2 4 277) (.leaf 2 2 4 281)) (.leaf 2 2 4 280)))

private theorem r3node399_ok : checkRungR3Tree77 148 164 60 64 17 21 r3node399 = true := by decide +kernel

private def r3node402 : RungNoAncTree := (.splitT 18 (.splitB 172 (.leaf 2 2 4 283) (.leaf 2 2 4 285)) (.splitB 172 (.leaf 2 2 4 283) (.leaf 2 2 4 285)))

private theorem r3node402_ok : checkRungR3Tree77 165 180 60 64 17 21 r3node402 = true := by decide +kernel

private def r3node403 : RungNoAncTree := .splitB 164 r3node399 r3node402

private theorem r3node403_ok : checkRungR3Tree77 148 181 60 64 17 21 r3node403 = true := by
  unfold checkRungR3Tree77 r3node403
  exact Bool.and_eq_true_iff.mpr ⟨r3node399_ok, r3node402_ok⟩

private def r3node404 : RungNoAncTree := .splitJ 59 r3node394 r3node403

private theorem r3node404_ok : checkRungR3Tree77 148 181 55 64 17 21 r3node404 = true := by
  unfold checkRungR3Tree77 r3node404
  exact Bool.and_eq_true_iff.mpr ⟨r3node394_ok, r3node403_ok⟩

private def r3node408 : RungNoAncTree := (.splitB 198 (.splitJ 57 (.leaf 2 2 4 283) (.leaf 2 2 4 286)) (.splitT 18 (.splitB 207 (.leaf 2 2 4 288) (.leaf 2 2 4 291)) (.leaf 2 2 4 290)))

private theorem r3node408_ok : checkRungR3Tree77 182 215 55 64 17 21 r3node408 = true := by decide +kernel

private def r3node409 : RungNoAncTree := .splitB 181 r3node404 r3node408

private theorem r3node409_ok : checkRungR3Tree77 148 215 55 64 17 21 r3node409 = true := by
  unfold checkRungR3Tree77 r3node409
  exact Bool.and_eq_true_iff.mpr ⟨r3node404_ok, r3node408_ok⟩

private def r3node410 : RungNoAncTree := .splitT 16 r3node392 r3node409

private theorem r3node410_ok : checkRungR3Tree77 148 216 55 64 12 21 r3node410 = true := by
  unfold checkRungR3Tree77 r3node410
  exact Bool.and_eq_true_iff.mpr ⟨r3node392_ok, r3node409_ok⟩

private def r3node411 : RungNoAncTree := .splitJ 54 r3node364 r3node410

private theorem r3node411_ok : checkRungR3Tree77 148 216 45 64 12 21 r3node411 = true := by
  unfold checkRungR3Tree77 r3node411
  exact Bool.and_eq_true_iff.mpr ⟨r3node364_ok, r3node410_ok⟩

private def r3node416 : RungNoAncTree := (.splitB 251 (.splitJ 49 (.leaf 2 2 4 287) (.splitT 13 (.splitB 233 (.leaf 2 2 4 291) (.leaf 2 2 4 296)) (.splitB 233 (.leaf 2 2 4 291) (.leaf 2 2 4 296)))) (.leaf 2 2 4 298))

private theorem r3node416_ok : checkRungR3Tree77 217 285 45 54 12 15 r3node416 = true := by decide +kernel

private def r3node418 : RungNoAncTree := (.splitB 240 (.splitJ 51 (.leaf 2 2 4 289) (.leaf 2 2 4 292)) (.leaf 2 2 4 297))

private theorem r3node418_ok : checkRungR3Tree77 217 285 45 54 16 18 r3node418 = true := by decide +kernel

private def r3node419 : RungNoAncTree := .splitT 15 r3node416 r3node418

private theorem r3node419_ok : checkRungR3Tree77 217 285 45 64 12 21 r3node419 = true := by
  unfold checkRungR3Tree77 r3node419
  exact Bool.and_eq_true_iff.mpr ⟨r3node416_ok, r3node418_ok⟩

private def r3node420 : RungNoAncTree := .splitB 216 r3node411 r3node419

private theorem r3node420_ok : checkRungR3Tree77 148 285 45 64 12 21 r3node420 = true := by
  unfold checkRungR3Tree77 r3node420
  exact Bool.and_eq_true_iff.mpr ⟨r3node411_ok, r3node419_ok⟩

private def r3node421 : RungNoAncTree := .splitT 11 r3node356 r3node420

private theorem r3node421_ok : checkRungR3Tree77 148 285 45 85 1 28 r3node421 = true := by
  unfold checkRungR3Tree77 r3node421
  exact Bool.and_eq_true_iff.mpr ⟨r3node356_ok, r3node420_ok⟩

private def r3node422 : RungNoAncTree := .splitB 147 r3node293 r3node421

private theorem r3node422_ok : checkRungR3Tree77 1 579 45 85 1 28 r3node422 = true := by
  unfold checkRungR3Tree77 r3node422
  exact Bool.and_eq_true_iff.mpr ⟨r3node293_ok, r3node421_ok⟩

private def r3node423 : RungNoAncTree := .splitJ 44 r3node159 r3node422

private theorem r3node423_ok : checkRungR3Tree77 1 579 3 85 1 28 r3node423 = true := by
  unfold checkRungR3Tree77 r3node423
  exact Bool.and_eq_true_iff.mpr ⟨r3node159_ok, r3node422_ok⟩

def treeR3_zeroAnc_77 : RungNoAncTree := r3node423

theorem treeR3_zeroAnc_77_ok :
    checkRungR3Tree77 1 579 3 85 1 28 treeR3_zeroAnc_77 = true :=
  r3node423_ok

end Koala6978.Jet4.Subcase2b77AncR3
