import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncAuxDefs
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_6976
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24BDefs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bBudgetsR3_76

open Koala6978.Jet4.Case2C (BJHCap bjhLiftedCap)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4Weff)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast cdivNat bvpTerm RungNoAncTree rungZeroAncLeafCost)
open Koala6978.Jet4.Subcase2bAncAuxDefs (row3R3Cost)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)

abbrev need24K22_76 : ℕ := 640246623438991781

theorem need24K22_76_eq : layerNeed24000_6976 - 7 * 1911342284634230 = need24K22_76 := by decide

-- The surcharge accounts for the small nonpersistent cases.
-- A list of total weight at most 524 pays at most seven surcharges.
def r3Price77 (w : ℕ) : ℕ :=
  1300000000000 * w + 90000000000000 * (w / 75)

theorem r3Price77_mono {w w' : ℕ} (h : w ≤ w') : r3Price77 w ≤ r3Price77 w' := by
  unfold r3Price77
  omega

theorem r3Price77_sum {α : Type _} (l : List α) (w : α → ℕ) :
    (l.map fun a => r3Price77 (w a)).sum ≤ r3Price77 (l.map w).sum := by
  induction l with
  | nil => simp [r3Price77]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Nat.le_trans (Nat.add_le_add_left ih (r3Price77 (w a))) ?_
    unfold r3Price77
    omega

def checkRungR3Leaf76 (tb0 tb1 tj0 tj1 t0 tt1 mode bk M we : ℕ) : Bool :=
  if mode == 0 then
    decide (tj1 ≤ 10 ∧ tt1 ≤ 3 ∧ tb1 ≤ maxPersistentB24B tj1)
  else if mode == 2 then
    decide (bk = 2 ∧ 1 ≤ M ∧ 1 ≤ we) &&
    checkFactorFailBox4Weff 32160 13920 4320 tb0 tj0 t0 1911342284634230 need24K22_76 M we &&
    decide (rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 ≤ r3Price77 (tb0 + 7 * tj0))
  else false

def checkRungR3Tree76 (b0 b1 j0 j1 t0 t1 : ℕ) : RungNoAncTree → Bool
  | .empty =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (580 - 7 * tj0)
    let tj1 := min j1 ((580 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    (tb1 < tb0) || (tj1 < tj0) || (tt1 < t0) || (580 < tb0 + 7 * tj0)
  | .leaf mode bk M we =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (580 - 7 * tj0)
    let tj1 := min j1 ((580 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Leaf76 tb0 tb1 tj0 tj1 t0 tt1 mode bk M we
  | .splitB mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (580 - 7 * tj0)
    let tj1 := min j1 ((580 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Tree76 tb0 mid tj0 tj1 t0 tt1 lo &&
    checkRungR3Tree76 (mid + 1) tb1 tj0 tj1 t0 tt1 hi
  | .splitJ mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (580 - 7 * tj0)
    let tj1 := min j1 ((580 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Tree76 tb0 tb1 tj0 mid t0 tt1 lo &&
    checkRungR3Tree76 tb0 tb1 (mid + 1) tj1 t0 tt1 hi
  | .splitT mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (580 - 7 * tj0)
    let tj1 := min j1 ((580 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Tree76 tb0 tb1 tj0 tj1 t0 mid lo &&
    checkRungR3Tree76 tb0 tb1 tj0 tj1 (mid + 1) tt1 hi

theorem checkRungR3Tree76_sound : ∀ (tree : RungNoAncTree) (b0 b1 j0 j1 t0 t1 b j t : ℕ),
    checkRungR3Tree76 b0 b1 j0 j1 t0 t1 tree = true →
    b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
    1 ≤ b → 1 ≤ t0 → 3 * t ≤ j → j - t ≤ 2 * b → b + 7 * j ≤ 580 →
    ∃ tb0 tb1 tj0 tj1 tt0 tt1 mode M we : ℕ,
      tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ tt0 ≤ t ∧ t ≤ tt1 ∧
      tb1 ≤ 580 ∧ tj1 ≤ 82 ∧ 3 * tt1 ≤ tj1 ∧ 1 ≤ tb0 ∧ 3 ≤ tj0 ∧ 1 ≤ tt0 ∧
      ((mode = 0 ∧ tj1 ≤ 10 ∧ tt1 ≤ 3 ∧ tb1 ≤ maxPersistentB24B tj1) ∨
       (mode = 2 ∧ 1 ≤ M ∧ 1 ≤ we ∧
        checkFactorFailBox4Weff 32160 13920 4320 tb0 tj0 tt0 1911342284634230
          (layerNeed24000_6976 - 7 * 1911342284634230) M we = true ∧
        rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 ≤
          r3Price77 (b + 7 * j))) := by
  intro tree; induction tree with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree76 at h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  | leaf mode bk M we =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree76 checkRungR3Leaf76 at h
    set tj0 := max j0 (3 * t0)
    set tb1 := min b1 (580 - 7 * tj0)
    set tj1 := min j1 ((580 - max b0 1) / 7)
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
        rw [need24K22_76_eq]
        exact Or.inr ⟨rfl, h.1.1.2.1, h.1.1.2.2, h.1.2, Nat.le_trans h.2 (r3Price77_mono hw_le)⟩
      · simp [beq_false_of_ne hm0, beq_false_of_ne hm2] at h
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree76 at h; simp only [Bool.and_eq_true] at h
    by_cases hbm : b ≤ mid
    · exact ihlo _ _ _ _ _ _ b j t h.1 (by omega) hbm (by omega) (by omega) ht0 (by omega) h1 ht0p h3t hjt hw
    · exact ihhi _ _ _ _ _ _ b j t h.2 (by omega) (by omega) (by omega) (by omega) ht0 (by omega) h1 ht0p h3t hjt hw
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree76 at h; simp only [Bool.and_eq_true] at h
    by_cases hjm : j ≤ mid
    · exact ihlo _ _ _ _ _ _ b j t h.1 (by omega) (by omega) (by omega) hjm ht0 (by omega) h1 ht0p h3t hjt hw
    · exact ihhi _ _ _ _ _ _ b j t h.2 (by omega) (by omega) (by omega) (by omega) ht0 (by omega) h1 ht0p h3t hjt hw
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree76 at h; simp only [Bool.and_eq_true] at h
    by_cases htm : t ≤ mid
    · exact ihlo _ _ _ _ _ _ b j t h.1 (by omega) (by omega) (by omega) (by omega) ht0 htm h1 ht0p h3t hjt hw
    · exact ihhi _ _ _ _ _ _ b j t h.2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 (by omega) h3t hjt hw

private def treeR3_zeroAnc_76_c0 : RungNoAncTree :=
  (.leaf 0 2 1 1)

private theorem treeR3_zeroAnc_76_c0_ok :
    checkRungR3Tree76 1 18 3 7 1 2 treeR3_zeroAnc_76_c0 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c1 : RungNoAncTree :=
  (.leaf 0 2 1 1)

private theorem treeR3_zeroAnc_76_c1_ok :
    checkRungR3Tree76 19 27 3 5 1 1 treeR3_zeroAnc_76_c1 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c2 : RungNoAncTree :=
  (.leaf 0 2 1 1)

private theorem treeR3_zeroAnc_76_c2_ok :
    checkRungR3Tree76 28 35 3 4 1 1 treeR3_zeroAnc_76_c2 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c3 : RungNoAncTree :=
  (.leaf 0 2 1 1)

private theorem treeR3_zeroAnc_76_c3_ok :
    checkRungR3Tree76 28 31 5 5 1 1 treeR3_zeroAnc_76_c3 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c4 : RungNoAncTree :=
  (.splitB 32 (.leaf 0 2 1 1) (.leaf 2 2 1 20))

private theorem treeR3_zeroAnc_76_c4_ok :
    checkRungR3Tree76 32 33 5 5 1 1 treeR3_zeroAnc_76_c4 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c5 : RungNoAncTree :=
  (.leaf 2 2 1 27)

private theorem treeR3_zeroAnc_76_c5_ok :
    checkRungR3Tree76 34 35 5 5 1 1 treeR3_zeroAnc_76_c5 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n6 : RungNoAncTree :=
  .splitB 33 treeR3_zeroAnc_76_c4 treeR3_zeroAnc_76_c5

private theorem treeR3_zeroAnc_76_n6_ok :
    checkRungR3Tree76 32 35 5 5 1 1 treeR3_zeroAnc_76_n6 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n6; dsimp only
  rw [show max 5 (3 * 1) = 5 by rfl, show min 35 (580 - 7 * 5) = 35 by rfl,
      show min 5 ((580 - max 32 1) / 7) = 5 by rfl, show min 1 (5 / 3) = 1 by rfl,
      show max 32 (max 1 ((5 - 1 + 1) / 2)) = 32 by rfl]
  rw [treeR3_zeroAnc_76_c4_ok, treeR3_zeroAnc_76_c5_ok]; rfl

private def treeR3_zeroAnc_76_n7 : RungNoAncTree :=
  .splitB 31 treeR3_zeroAnc_76_c3 treeR3_zeroAnc_76_n6

private theorem treeR3_zeroAnc_76_n7_ok :
    checkRungR3Tree76 28 35 5 5 1 1 treeR3_zeroAnc_76_n7 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n7; dsimp only
  rw [show max 5 (3 * 1) = 5 by rfl, show min 35 (580 - 7 * 5) = 35 by rfl,
      show min 5 ((580 - max 28 1) / 7) = 5 by rfl, show min 1 (5 / 3) = 1 by rfl,
      show max 28 (max 1 ((5 - 1 + 1) / 2)) = 28 by rfl]
  rw [treeR3_zeroAnc_76_c3_ok, treeR3_zeroAnc_76_n6_ok]; rfl

private def treeR3_zeroAnc_76_n8 : RungNoAncTree :=
  .splitJ 4 treeR3_zeroAnc_76_c2 treeR3_zeroAnc_76_n7

private theorem treeR3_zeroAnc_76_n8_ok :
    checkRungR3Tree76 28 35 3 5 1 1 treeR3_zeroAnc_76_n8 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n8; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 35 (580 - 7 * 3) = 35 by rfl,
      show min 5 ((580 - max 28 1) / 7) = 5 by rfl, show min 1 (5 / 3) = 1 by rfl,
      show max 28 (max 1 ((3 - 1 + 1) / 2)) = 28 by rfl]
  rw [treeR3_zeroAnc_76_c2_ok, treeR3_zeroAnc_76_n7_ok]; rfl

private def treeR3_zeroAnc_76_n9 : RungNoAncTree :=
  .splitB 27 treeR3_zeroAnc_76_c1 treeR3_zeroAnc_76_n8

private theorem treeR3_zeroAnc_76_n9_ok :
    checkRungR3Tree76 19 35 3 5 1 2 treeR3_zeroAnc_76_n9 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n9; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 35 (580 - 7 * 3) = 35 by rfl,
      show min 5 ((580 - max 19 1) / 7) = 5 by rfl, show min 2 (5 / 3) = 1 by rfl,
      show max 19 (max 1 ((3 - 1 + 1) / 2)) = 19 by rfl]
  rw [treeR3_zeroAnc_76_c1_ok, treeR3_zeroAnc_76_n8_ok]; rfl

private def treeR3_zeroAnc_76_c10 : RungNoAncTree :=
  (.leaf 0 2 1 1)

private theorem treeR3_zeroAnc_76_c10_ok :
    checkRungR3Tree76 19 27 6 7 1 2 treeR3_zeroAnc_76_c10 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c11 : RungNoAncTree :=
  (.leaf 0 2 1 1)

private theorem treeR3_zeroAnc_76_c11_ok :
    checkRungR3Tree76 28 29 6 6 1 1 treeR3_zeroAnc_76_c11 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c12 : RungNoAncTree :=
  (.splitB 30 (.leaf 0 2 1 1) (.leaf 2 2 1 22))

private theorem treeR3_zeroAnc_76_c12_ok :
    checkRungR3Tree76 30 31 6 6 1 1 treeR3_zeroAnc_76_c12 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n13 : RungNoAncTree :=
  .splitB 29 treeR3_zeroAnc_76_c11 treeR3_zeroAnc_76_c12

private theorem treeR3_zeroAnc_76_n13_ok :
    checkRungR3Tree76 28 31 6 6 1 1 treeR3_zeroAnc_76_n13 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n13; dsimp only
  rw [show max 6 (3 * 1) = 6 by rfl, show min 31 (580 - 7 * 6) = 31 by rfl,
      show min 6 ((580 - max 28 1) / 7) = 6 by rfl, show min 1 (6 / 3) = 1 by rfl,
      show max 28 (max 1 ((6 - 1 + 1) / 2)) = 28 by rfl]
  rw [treeR3_zeroAnc_76_c11_ok, treeR3_zeroAnc_76_c12_ok]; rfl

private def treeR3_zeroAnc_76_c14 : RungNoAncTree :=
  (.leaf 0 2 1 1)

private theorem treeR3_zeroAnc_76_c14_ok :
    checkRungR3Tree76 28 29 6 6 2 2 treeR3_zeroAnc_76_c14 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c15 : RungNoAncTree :=
  (.splitB 30 (.leaf 0 2 1 1) (.leaf 2 2 1 23))

private theorem treeR3_zeroAnc_76_c15_ok :
    checkRungR3Tree76 30 31 6 6 2 2 treeR3_zeroAnc_76_c15 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n16 : RungNoAncTree :=
  .splitB 29 treeR3_zeroAnc_76_c14 treeR3_zeroAnc_76_c15

private theorem treeR3_zeroAnc_76_n16_ok :
    checkRungR3Tree76 28 31 6 6 2 2 treeR3_zeroAnc_76_n16 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n16; dsimp only
  rw [show max 6 (3 * 2) = 6 by rfl, show min 31 (580 - 7 * 6) = 31 by rfl,
      show min 6 ((580 - max 28 1) / 7) = 6 by rfl, show min 2 (6 / 3) = 2 by rfl,
      show max 28 (max 1 ((6 - 2 + 1) / 2)) = 28 by rfl]
  rw [treeR3_zeroAnc_76_c14_ok, treeR3_zeroAnc_76_c15_ok]; rfl

private def treeR3_zeroAnc_76_n17 : RungNoAncTree :=
  .splitT 1 treeR3_zeroAnc_76_n13 treeR3_zeroAnc_76_n16

private theorem treeR3_zeroAnc_76_n17_ok :
    checkRungR3Tree76 28 31 6 6 1 2 treeR3_zeroAnc_76_n17 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n17; dsimp only
  rw [show max 6 (3 * 1) = 6 by rfl, show min 31 (580 - 7 * 6) = 31 by rfl,
      show min 6 ((580 - max 28 1) / 7) = 6 by rfl, show min 2 (6 / 3) = 2 by rfl,
      show max 28 (max 1 ((6 - 2 + 1) / 2)) = 28 by rfl]
  rw [treeR3_zeroAnc_76_n13_ok, treeR3_zeroAnc_76_n16_ok]; rfl

private def treeR3_zeroAnc_76_c18 : RungNoAncTree :=
  (.leaf 2 2 1 20)

private theorem treeR3_zeroAnc_76_c18_ok :
    checkRungR3Tree76 28 31 7 7 1 2 treeR3_zeroAnc_76_c18 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n19 : RungNoAncTree :=
  .splitJ 6 treeR3_zeroAnc_76_n17 treeR3_zeroAnc_76_c18

private theorem treeR3_zeroAnc_76_n19_ok :
    checkRungR3Tree76 28 31 6 7 1 2 treeR3_zeroAnc_76_n19 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n19; dsimp only
  rw [show max 6 (3 * 1) = 6 by rfl, show min 31 (580 - 7 * 6) = 31 by rfl,
      show min 7 ((580 - max 28 1) / 7) = 7 by rfl, show min 2 (7 / 3) = 2 by rfl,
      show max 28 (max 1 ((6 - 2 + 1) / 2)) = 28 by rfl]
  rw [treeR3_zeroAnc_76_n17_ok, treeR3_zeroAnc_76_c18_ok]; rfl

private def treeR3_zeroAnc_76_c20 : RungNoAncTree :=
  (.leaf 2 2 1 29)

private theorem treeR3_zeroAnc_76_c20_ok :
    checkRungR3Tree76 32 35 6 7 1 2 treeR3_zeroAnc_76_c20 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n21 : RungNoAncTree :=
  .splitB 31 treeR3_zeroAnc_76_n19 treeR3_zeroAnc_76_c20

private theorem treeR3_zeroAnc_76_n21_ok :
    checkRungR3Tree76 28 35 6 7 1 2 treeR3_zeroAnc_76_n21 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n21; dsimp only
  rw [show max 6 (3 * 1) = 6 by rfl, show min 35 (580 - 7 * 6) = 35 by rfl,
      show min 7 ((580 - max 28 1) / 7) = 7 by rfl, show min 2 (7 / 3) = 2 by rfl,
      show max 28 (max 1 ((6 - 2 + 1) / 2)) = 28 by rfl]
  rw [treeR3_zeroAnc_76_n19_ok, treeR3_zeroAnc_76_c20_ok]; rfl

private def treeR3_zeroAnc_76_n22 : RungNoAncTree :=
  .splitB 27 treeR3_zeroAnc_76_c10 treeR3_zeroAnc_76_n21

private theorem treeR3_zeroAnc_76_n22_ok :
    checkRungR3Tree76 19 35 6 7 1 2 treeR3_zeroAnc_76_n22 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n22; dsimp only
  rw [show max 6 (3 * 1) = 6 by rfl, show min 35 (580 - 7 * 6) = 35 by rfl,
      show min 7 ((580 - max 19 1) / 7) = 7 by rfl, show min 2 (7 / 3) = 2 by rfl,
      show max 19 (max 1 ((6 - 2 + 1) / 2)) = 19 by rfl]
  rw [treeR3_zeroAnc_76_c10_ok, treeR3_zeroAnc_76_n21_ok]; rfl

private def treeR3_zeroAnc_76_n23 : RungNoAncTree :=
  .splitJ 5 treeR3_zeroAnc_76_n9 treeR3_zeroAnc_76_n22

private theorem treeR3_zeroAnc_76_n23_ok :
    checkRungR3Tree76 19 35 3 7 1 2 treeR3_zeroAnc_76_n23 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n23; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 35 (580 - 7 * 3) = 35 by rfl,
      show min 7 ((580 - max 19 1) / 7) = 7 by rfl, show min 2 (7 / 3) = 2 by rfl,
      show max 19 (max 1 ((3 - 2 + 1) / 2)) = 19 by rfl]
  rw [treeR3_zeroAnc_76_n9_ok, treeR3_zeroAnc_76_n22_ok]; rfl

private def treeR3_zeroAnc_76_n24 : RungNoAncTree :=
  .splitB 18 treeR3_zeroAnc_76_c0 treeR3_zeroAnc_76_n23

private theorem treeR3_zeroAnc_76_n24_ok :
    checkRungR3Tree76 1 35 3 7 1 4 treeR3_zeroAnc_76_n24 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n24; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 35 (580 - 7 * 3) = 35 by rfl,
      show min 7 ((580 - max 1 1) / 7) = 7 by rfl, show min 4 (7 / 3) = 2 by rfl,
      show max 1 (max 1 ((3 - 2 + 1) / 2)) = 1 by rfl]
  rw [treeR3_zeroAnc_76_c0_ok, treeR3_zeroAnc_76_n23_ok]; rfl

private def treeR3_zeroAnc_76_c25 : RungNoAncTree :=
  (.leaf 0 2 1 1)

private theorem treeR3_zeroAnc_76_c25_ok :
    checkRungR3Tree76 3 10 8 10 1 3 treeR3_zeroAnc_76_c25 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c26 : RungNoAncTree :=
  (.leaf 0 2 1 1)

private theorem treeR3_zeroAnc_76_c26_ok :
    checkRungR3Tree76 11 18 8 9 1 3 treeR3_zeroAnc_76_c26 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c27 : RungNoAncTree :=
  (.splitB 11 (.leaf 0 2 1 1) (.leaf 2 2 1 12))

private theorem treeR3_zeroAnc_76_c27_ok :
    checkRungR3Tree76 11 12 10 10 1 1 treeR3_zeroAnc_76_c27 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c28 : RungNoAncTree :=
  (.leaf 2 2 1 16)

private theorem treeR3_zeroAnc_76_c28_ok :
    checkRungR3Tree76 13 14 10 10 1 1 treeR3_zeroAnc_76_c28 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n29 : RungNoAncTree :=
  .splitB 12 treeR3_zeroAnc_76_c27 treeR3_zeroAnc_76_c28

private theorem treeR3_zeroAnc_76_n29_ok :
    checkRungR3Tree76 11 14 10 10 1 1 treeR3_zeroAnc_76_n29 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n29; dsimp only
  rw [show max 10 (3 * 1) = 10 by rfl, show min 14 (580 - 7 * 10) = 14 by rfl,
      show min 10 ((580 - max 11 1) / 7) = 10 by rfl, show min 1 (10 / 3) = 1 by rfl,
      show max 11 (max 1 ((10 - 1 + 1) / 2)) = 11 by rfl]
  rw [treeR3_zeroAnc_76_c27_ok, treeR3_zeroAnc_76_c28_ok]; rfl

private def treeR3_zeroAnc_76_c30 : RungNoAncTree :=
  (.splitB 11 (.leaf 0 2 1 1) (.leaf 2 2 1 12))

private theorem treeR3_zeroAnc_76_c30_ok :
    checkRungR3Tree76 11 12 10 10 2 2 treeR3_zeroAnc_76_c30 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c31 : RungNoAncTree :=
  (.leaf 2 2 1 16)

private theorem treeR3_zeroAnc_76_c31_ok :
    checkRungR3Tree76 13 14 10 10 2 2 treeR3_zeroAnc_76_c31 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n32 : RungNoAncTree :=
  .splitB 12 treeR3_zeroAnc_76_c30 treeR3_zeroAnc_76_c31

private theorem treeR3_zeroAnc_76_n32_ok :
    checkRungR3Tree76 11 14 10 10 2 2 treeR3_zeroAnc_76_n32 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n32; dsimp only
  rw [show max 10 (3 * 2) = 10 by rfl, show min 14 (580 - 7 * 10) = 14 by rfl,
      show min 10 ((580 - max 11 1) / 7) = 10 by rfl, show min 2 (10 / 3) = 2 by rfl,
      show max 11 (max 1 ((10 - 2 + 1) / 2)) = 11 by rfl]
  rw [treeR3_zeroAnc_76_c30_ok, treeR3_zeroAnc_76_c31_ok]; rfl

private def treeR3_zeroAnc_76_n33 : RungNoAncTree :=
  .splitT 1 treeR3_zeroAnc_76_n29 treeR3_zeroAnc_76_n32

private theorem treeR3_zeroAnc_76_n33_ok :
    checkRungR3Tree76 11 14 10 10 1 2 treeR3_zeroAnc_76_n33 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n33; dsimp only
  rw [show max 10 (3 * 1) = 10 by rfl, show min 14 (580 - 7 * 10) = 14 by rfl,
      show min 10 ((580 - max 11 1) / 7) = 10 by rfl, show min 2 (10 / 3) = 2 by rfl,
      show max 11 (max 1 ((10 - 2 + 1) / 2)) = 11 by rfl]
  rw [treeR3_zeroAnc_76_n29_ok, treeR3_zeroAnc_76_n32_ok]; rfl

private def treeR3_zeroAnc_76_c34 : RungNoAncTree :=
  (.leaf 2 2 1 24)

private theorem treeR3_zeroAnc_76_c34_ok :
    checkRungR3Tree76 15 18 10 10 1 2 treeR3_zeroAnc_76_c34 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n35 : RungNoAncTree :=
  .splitB 14 treeR3_zeroAnc_76_n33 treeR3_zeroAnc_76_c34

private theorem treeR3_zeroAnc_76_n35_ok :
    checkRungR3Tree76 11 18 10 10 1 2 treeR3_zeroAnc_76_n35 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n35; dsimp only
  rw [show max 10 (3 * 1) = 10 by rfl, show min 18 (580 - 7 * 10) = 18 by rfl,
      show min 10 ((580 - max 11 1) / 7) = 10 by rfl, show min 2 (10 / 3) = 2 by rfl,
      show max 11 (max 1 ((10 - 2 + 1) / 2)) = 11 by rfl]
  rw [treeR3_zeroAnc_76_n33_ok, treeR3_zeroAnc_76_c34_ok]; rfl

private def treeR3_zeroAnc_76_c36 : RungNoAncTree :=
  (.splitB 11 (.leaf 0 2 1 1) (.leaf 2 2 1 12))

private theorem treeR3_zeroAnc_76_c36_ok :
    checkRungR3Tree76 11 12 10 10 3 3 treeR3_zeroAnc_76_c36 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c37 : RungNoAncTree :=
  (.leaf 2 2 1 16)

private theorem treeR3_zeroAnc_76_c37_ok :
    checkRungR3Tree76 13 14 10 10 3 3 treeR3_zeroAnc_76_c37 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n38 : RungNoAncTree :=
  .splitB 12 treeR3_zeroAnc_76_c36 treeR3_zeroAnc_76_c37

private theorem treeR3_zeroAnc_76_n38_ok :
    checkRungR3Tree76 11 14 10 10 3 3 treeR3_zeroAnc_76_n38 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n38; dsimp only
  rw [show max 10 (3 * 3) = 10 by rfl, show min 14 (580 - 7 * 10) = 14 by rfl,
      show min 10 ((580 - max 11 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 11 (max 1 ((10 - 3 + 1) / 2)) = 11 by rfl]
  rw [treeR3_zeroAnc_76_c36_ok, treeR3_zeroAnc_76_c37_ok]; rfl

private def treeR3_zeroAnc_76_c39 : RungNoAncTree :=
  (.leaf 2 2 1 24)

private theorem treeR3_zeroAnc_76_c39_ok :
    checkRungR3Tree76 15 18 10 10 3 3 treeR3_zeroAnc_76_c39 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n40 : RungNoAncTree :=
  .splitB 14 treeR3_zeroAnc_76_n38 treeR3_zeroAnc_76_c39

private theorem treeR3_zeroAnc_76_n40_ok :
    checkRungR3Tree76 11 18 10 10 3 3 treeR3_zeroAnc_76_n40 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n40; dsimp only
  rw [show max 10 (3 * 3) = 10 by rfl, show min 18 (580 - 7 * 10) = 18 by rfl,
      show min 10 ((580 - max 11 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 11 (max 1 ((10 - 3 + 1) / 2)) = 11 by rfl]
  rw [treeR3_zeroAnc_76_n38_ok, treeR3_zeroAnc_76_c39_ok]; rfl

private def treeR3_zeroAnc_76_n41 : RungNoAncTree :=
  .splitT 2 treeR3_zeroAnc_76_n35 treeR3_zeroAnc_76_n40

private theorem treeR3_zeroAnc_76_n41_ok :
    checkRungR3Tree76 11 18 10 10 1 3 treeR3_zeroAnc_76_n41 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n41; dsimp only
  rw [show max 10 (3 * 1) = 10 by rfl, show min 18 (580 - 7 * 10) = 18 by rfl,
      show min 10 ((580 - max 11 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 11 (max 1 ((10 - 3 + 1) / 2)) = 11 by rfl]
  rw [treeR3_zeroAnc_76_n35_ok, treeR3_zeroAnc_76_n40_ok]; rfl

private def treeR3_zeroAnc_76_n42 : RungNoAncTree :=
  .splitJ 9 treeR3_zeroAnc_76_c26 treeR3_zeroAnc_76_n41

private theorem treeR3_zeroAnc_76_n42_ok :
    checkRungR3Tree76 11 18 8 10 1 3 treeR3_zeroAnc_76_n42 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n42; dsimp only
  rw [show max 8 (3 * 1) = 8 by rfl, show min 18 (580 - 7 * 8) = 18 by rfl,
      show min 10 ((580 - max 11 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 11 (max 1 ((8 - 3 + 1) / 2)) = 11 by rfl]
  rw [treeR3_zeroAnc_76_c26_ok, treeR3_zeroAnc_76_n41_ok]; rfl

private def treeR3_zeroAnc_76_n43 : RungNoAncTree :=
  .splitB 10 treeR3_zeroAnc_76_c25 treeR3_zeroAnc_76_n42

private theorem treeR3_zeroAnc_76_n43_ok :
    checkRungR3Tree76 2 18 8 10 1 4 treeR3_zeroAnc_76_n43 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n43; dsimp only
  rw [show max 8 (3 * 1) = 8 by rfl, show min 18 (580 - 7 * 8) = 18 by rfl,
      show min 10 ((580 - max 2 1) / 7) = 10 by rfl, show min 4 (10 / 3) = 3 by rfl,
      show max 2 (max 1 ((8 - 3 + 1) / 2)) = 3 by rfl]
  rw [treeR3_zeroAnc_76_c25_ok, treeR3_zeroAnc_76_n42_ok]; rfl

private def treeR3_zeroAnc_76_c44 : RungNoAncTree :=
  (.splitB 11 (.leaf 2 2 1 16) (.leaf 2 2 1 38))

private theorem treeR3_zeroAnc_76_c44_ok :
    checkRungR3Tree76 4 18 11 12 1 2 treeR3_zeroAnc_76_c44 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c45 : RungNoAncTree :=
  (.splitJ 11 (.leaf 2 2 1 13) (.leaf 2 2 1 39))

private theorem treeR3_zeroAnc_76_c45_ok :
    checkRungR3Tree76 4 7 11 12 3 4 treeR3_zeroAnc_76_c45 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c46 : RungNoAncTree :=
  (.leaf 2 2 1 25)

private theorem treeR3_zeroAnc_76_c46_ok :
    checkRungR3Tree76 8 11 11 12 3 4 treeR3_zeroAnc_76_c46 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n47 : RungNoAncTree :=
  .splitB 7 treeR3_zeroAnc_76_c45 treeR3_zeroAnc_76_c46

private theorem treeR3_zeroAnc_76_n47_ok :
    checkRungR3Tree76 4 11 11 12 3 4 treeR3_zeroAnc_76_n47 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n47; dsimp only
  rw [show max 11 (3 * 3) = 11 by rfl, show min 11 (580 - 7 * 11) = 11 by rfl,
      show min 12 ((580 - max 4 1) / 7) = 12 by rfl, show min 4 (12 / 3) = 4 by rfl,
      show max 4 (max 1 ((11 - 4 + 1) / 2)) = 4 by rfl]
  rw [treeR3_zeroAnc_76_c45_ok, treeR3_zeroAnc_76_c46_ok]; rfl

private def treeR3_zeroAnc_76_c48 : RungNoAncTree :=
  (.leaf 2 2 1 38)

private theorem treeR3_zeroAnc_76_c48_ok :
    checkRungR3Tree76 12 18 11 12 3 4 treeR3_zeroAnc_76_c48 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n49 : RungNoAncTree :=
  .splitB 11 treeR3_zeroAnc_76_n47 treeR3_zeroAnc_76_c48

private theorem treeR3_zeroAnc_76_n49_ok :
    checkRungR3Tree76 4 18 11 12 3 4 treeR3_zeroAnc_76_n49 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n49; dsimp only
  rw [show max 11 (3 * 3) = 11 by rfl, show min 18 (580 - 7 * 11) = 18 by rfl,
      show min 12 ((580 - max 4 1) / 7) = 12 by rfl, show min 4 (12 / 3) = 4 by rfl,
      show max 4 (max 1 ((11 - 4 + 1) / 2)) = 4 by rfl]
  rw [treeR3_zeroAnc_76_n47_ok, treeR3_zeroAnc_76_c48_ok]; rfl

private def treeR3_zeroAnc_76_n50 : RungNoAncTree :=
  .splitT 2 treeR3_zeroAnc_76_c44 treeR3_zeroAnc_76_n49

private theorem treeR3_zeroAnc_76_n50_ok :
    checkRungR3Tree76 2 18 11 12 1 4 treeR3_zeroAnc_76_n50 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n50; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 18 (580 - 7 * 11) = 18 by rfl,
      show min 12 ((580 - max 2 1) / 7) = 12 by rfl, show min 4 (12 / 3) = 4 by rfl,
      show max 2 (max 1 ((11 - 4 + 1) / 2)) = 4 by rfl]
  rw [treeR3_zeroAnc_76_c44_ok, treeR3_zeroAnc_76_n49_ok]; rfl

private def treeR3_zeroAnc_76_n51 : RungNoAncTree :=
  .splitJ 10 treeR3_zeroAnc_76_n43 treeR3_zeroAnc_76_n50

private theorem treeR3_zeroAnc_76_n51_ok :
    checkRungR3Tree76 2 18 8 12 1 4 treeR3_zeroAnc_76_n51 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n51; dsimp only
  rw [show max 8 (3 * 1) = 8 by rfl, show min 18 (580 - 7 * 8) = 18 by rfl,
      show min 12 ((580 - max 2 1) / 7) = 12 by rfl, show min 4 (12 / 3) = 4 by rfl,
      show max 2 (max 1 ((8 - 4 + 1) / 2)) = 2 by rfl]
  rw [treeR3_zeroAnc_76_n43_ok, treeR3_zeroAnc_76_n50_ok]; rfl

private def treeR3_zeroAnc_76_c52 : RungNoAncTree :=
  (.splitJ 8 (.leaf 0 2 1 1) (.leaf 2 2 1 15))

private theorem treeR3_zeroAnc_76_c52_ok :
    checkRungR3Tree76 19 23 8 9 1 2 treeR3_zeroAnc_76_c52 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c53 : RungNoAncTree :=
  (.leaf 2 2 1 17)

private theorem treeR3_zeroAnc_76_c53_ok :
    checkRungR3Tree76 24 27 8 9 1 2 treeR3_zeroAnc_76_c53 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n54 : RungNoAncTree :=
  .splitB 23 treeR3_zeroAnc_76_c52 treeR3_zeroAnc_76_c53

private theorem treeR3_zeroAnc_76_n54_ok :
    checkRungR3Tree76 19 27 8 9 1 2 treeR3_zeroAnc_76_n54 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n54; dsimp only
  rw [show max 8 (3 * 1) = 8 by rfl, show min 27 (580 - 7 * 8) = 27 by rfl,
      show min 9 ((580 - max 19 1) / 7) = 9 by rfl, show min 2 (9 / 3) = 2 by rfl,
      show max 19 (max 1 ((8 - 2 + 1) / 2)) = 19 by rfl]
  rw [treeR3_zeroAnc_76_c52_ok, treeR3_zeroAnc_76_c53_ok]; rfl

private def treeR3_zeroAnc_76_c55 : RungNoAncTree :=
  (.leaf 2 2 1 15)

private theorem treeR3_zeroAnc_76_c55_ok :
    checkRungR3Tree76 19 27 8 9 3 3 treeR3_zeroAnc_76_c55 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n56 : RungNoAncTree :=
  .splitT 2 treeR3_zeroAnc_76_n54 treeR3_zeroAnc_76_c55

private theorem treeR3_zeroAnc_76_n56_ok :
    checkRungR3Tree76 19 27 8 9 1 3 treeR3_zeroAnc_76_n56 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n56; dsimp only
  rw [show max 8 (3 * 1) = 8 by rfl, show min 27 (580 - 7 * 8) = 27 by rfl,
      show min 9 ((580 - max 19 1) / 7) = 9 by rfl, show min 3 (9 / 3) = 3 by rfl,
      show max 19 (max 1 ((8 - 3 + 1) / 2)) = 19 by rfl]
  rw [treeR3_zeroAnc_76_n54_ok, treeR3_zeroAnc_76_c55_ok]; rfl

private def treeR3_zeroAnc_76_c57 : RungNoAncTree :=
  (.leaf 2 2 1 39)

private theorem treeR3_zeroAnc_76_c57_ok :
    checkRungR3Tree76 19 27 10 10 1 3 treeR3_zeroAnc_76_c57 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n58 : RungNoAncTree :=
  .splitJ 9 treeR3_zeroAnc_76_n56 treeR3_zeroAnc_76_c57

private theorem treeR3_zeroAnc_76_n58_ok :
    checkRungR3Tree76 19 27 8 10 1 3 treeR3_zeroAnc_76_n58 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n58; dsimp only
  rw [show max 8 (3 * 1) = 8 by rfl, show min 27 (580 - 7 * 8) = 27 by rfl,
      show min 10 ((580 - max 19 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 19 (max 1 ((8 - 3 + 1) / 2)) = 19 by rfl]
  rw [treeR3_zeroAnc_76_n56_ok, treeR3_zeroAnc_76_c57_ok]; rfl

private def treeR3_zeroAnc_76_c59 : RungNoAncTree :=
  (.leaf 2 2 1 39)

private theorem treeR3_zeroAnc_76_c59_ok :
    checkRungR3Tree76 28 35 8 10 1 3 treeR3_zeroAnc_76_c59 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n60 : RungNoAncTree :=
  .splitB 27 treeR3_zeroAnc_76_n58 treeR3_zeroAnc_76_c59

private theorem treeR3_zeroAnc_76_n60_ok :
    checkRungR3Tree76 19 35 8 10 1 4 treeR3_zeroAnc_76_n60 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n60; dsimp only
  rw [show max 8 (3 * 1) = 8 by rfl, show min 35 (580 - 7 * 8) = 35 by rfl,
      show min 10 ((580 - max 19 1) / 7) = 10 by rfl, show min 4 (10 / 3) = 3 by rfl,
      show max 19 (max 1 ((8 - 3 + 1) / 2)) = 19 by rfl]
  rw [treeR3_zeroAnc_76_n58_ok, treeR3_zeroAnc_76_c59_ok]; rfl

private def treeR3_zeroAnc_76_c61 : RungNoAncTree :=
  (.leaf 2 2 1 60)

private theorem treeR3_zeroAnc_76_c61_ok :
    checkRungR3Tree76 19 35 11 12 1 4 treeR3_zeroAnc_76_c61 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n62 : RungNoAncTree :=
  .splitJ 10 treeR3_zeroAnc_76_n60 treeR3_zeroAnc_76_c61

private theorem treeR3_zeroAnc_76_n62_ok :
    checkRungR3Tree76 19 35 8 12 1 4 treeR3_zeroAnc_76_n62 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n62; dsimp only
  rw [show max 8 (3 * 1) = 8 by rfl, show min 35 (580 - 7 * 8) = 35 by rfl,
      show min 12 ((580 - max 19 1) / 7) = 12 by rfl, show min 4 (12 / 3) = 4 by rfl,
      show max 19 (max 1 ((8 - 4 + 1) / 2)) = 19 by rfl]
  rw [treeR3_zeroAnc_76_n60_ok, treeR3_zeroAnc_76_c61_ok]; rfl

private def treeR3_zeroAnc_76_n63 : RungNoAncTree :=
  .splitB 18 treeR3_zeroAnc_76_n51 treeR3_zeroAnc_76_n62

private theorem treeR3_zeroAnc_76_n63_ok :
    checkRungR3Tree76 1 35 8 12 1 4 treeR3_zeroAnc_76_n63 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n63; dsimp only
  rw [show max 8 (3 * 1) = 8 by rfl, show min 35 (580 - 7 * 8) = 35 by rfl,
      show min 12 ((580 - max 1 1) / 7) = 12 by rfl, show min 4 (12 / 3) = 4 by rfl,
      show max 1 (max 1 ((8 - 4 + 1) / 2)) = 2 by rfl]
  rw [treeR3_zeroAnc_76_n51_ok, treeR3_zeroAnc_76_n62_ok]; rfl

private def treeR3_zeroAnc_76_n64 : RungNoAncTree :=
  .splitJ 7 treeR3_zeroAnc_76_n24 treeR3_zeroAnc_76_n63

private theorem treeR3_zeroAnc_76_n64_ok :
    checkRungR3Tree76 1 35 3 12 1 4 treeR3_zeroAnc_76_n64 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n64; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 35 (580 - 7 * 3) = 35 by rfl,
      show min 12 ((580 - max 1 1) / 7) = 12 by rfl, show min 4 (12 / 3) = 4 by rfl,
      show max 1 (max 1 ((3 - 4 + 1) / 2)) = 1 by rfl]
  rw [treeR3_zeroAnc_76_n24_ok, treeR3_zeroAnc_76_n63_ok]; rfl

private def treeR3_zeroAnc_76_c65 : RungNoAncTree :=
  (.splitB 38 (.leaf 0 2 1 1) (.leaf 2 2 1 35))

private theorem treeR3_zeroAnc_76_c65_ok :
    checkRungR3Tree76 36 40 3 3 1 1 treeR3_zeroAnc_76_c65 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c66 : RungNoAncTree :=
  (.leaf 2 2 1 27)

private theorem treeR3_zeroAnc_76_c66_ok :
    checkRungR3Tree76 36 40 4 4 1 1 treeR3_zeroAnc_76_c66 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n67 : RungNoAncTree :=
  .splitJ 3 treeR3_zeroAnc_76_c65 treeR3_zeroAnc_76_c66

private theorem treeR3_zeroAnc_76_n67_ok :
    checkRungR3Tree76 36 40 3 4 1 1 treeR3_zeroAnc_76_n67 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n67; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 40 (580 - 7 * 3) = 40 by rfl,
      show min 4 ((580 - max 36 1) / 7) = 4 by rfl, show min 1 (4 / 3) = 1 by rfl,
      show max 36 (max 1 ((3 - 1 + 1) / 2)) = 36 by rfl]
  rw [treeR3_zeroAnc_76_c65_ok, treeR3_zeroAnc_76_c66_ok]; rfl

private def treeR3_zeroAnc_76_c68 : RungNoAncTree :=
  (.leaf 2 2 1 48)

private theorem treeR3_zeroAnc_76_c68_ok :
    checkRungR3Tree76 41 44 3 4 1 1 treeR3_zeroAnc_76_c68 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n69 : RungNoAncTree :=
  .splitB 40 treeR3_zeroAnc_76_n67 treeR3_zeroAnc_76_c68

private theorem treeR3_zeroAnc_76_n69_ok :
    checkRungR3Tree76 36 44 3 4 1 1 treeR3_zeroAnc_76_n69 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n69; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 44 (580 - 7 * 3) = 44 by rfl,
      show min 4 ((580 - max 36 1) / 7) = 4 by rfl, show min 1 (4 / 3) = 1 by rfl,
      show max 36 (max 1 ((3 - 1 + 1) / 2)) = 36 by rfl]
  rw [treeR3_zeroAnc_76_n67_ok, treeR3_zeroAnc_76_c68_ok]; rfl

private def treeR3_zeroAnc_76_c70 : RungNoAncTree :=
  (.leaf 2 2 1 40)

private theorem treeR3_zeroAnc_76_c70_ok :
    checkRungR3Tree76 36 44 5 5 1 1 treeR3_zeroAnc_76_c70 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n71 : RungNoAncTree :=
  .splitJ 4 treeR3_zeroAnc_76_n69 treeR3_zeroAnc_76_c70

private theorem treeR3_zeroAnc_76_n71_ok :
    checkRungR3Tree76 36 44 3 5 1 1 treeR3_zeroAnc_76_n71 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n71; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 44 (580 - 7 * 3) = 44 by rfl,
      show min 5 ((580 - max 36 1) / 7) = 5 by rfl, show min 1 (5 / 3) = 1 by rfl,
      show max 36 (max 1 ((3 - 1 + 1) / 2)) = 36 by rfl]
  rw [treeR3_zeroAnc_76_n69_ok, treeR3_zeroAnc_76_c70_ok]; rfl

private def treeR3_zeroAnc_76_c72 : RungNoAncTree :=
  (.leaf 2 2 1 71)

private theorem treeR3_zeroAnc_76_c72_ok :
    checkRungR3Tree76 45 53 3 5 1 1 treeR3_zeroAnc_76_c72 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n73 : RungNoAncTree :=
  .splitB 44 treeR3_zeroAnc_76_n71 treeR3_zeroAnc_76_c72

private theorem treeR3_zeroAnc_76_n73_ok :
    checkRungR3Tree76 36 53 3 5 1 2 treeR3_zeroAnc_76_n73 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n73; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 53 (580 - 7 * 3) = 53 by rfl,
      show min 5 ((580 - max 36 1) / 7) = 5 by rfl, show min 2 (5 / 3) = 1 by rfl,
      show max 36 (max 1 ((3 - 1 + 1) / 2)) = 36 by rfl]
  rw [treeR3_zeroAnc_76_n71_ok, treeR3_zeroAnc_76_c72_ok]; rfl

private def treeR3_zeroAnc_76_c74 : RungNoAncTree :=
  (.leaf 2 2 1 54)

private theorem treeR3_zeroAnc_76_c74_ok :
    checkRungR3Tree76 36 53 6 7 1 2 treeR3_zeroAnc_76_c74 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n75 : RungNoAncTree :=
  .splitJ 5 treeR3_zeroAnc_76_n73 treeR3_zeroAnc_76_c74

private theorem treeR3_zeroAnc_76_n75_ok :
    checkRungR3Tree76 36 53 3 7 1 2 treeR3_zeroAnc_76_n75 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n75; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 53 (580 - 7 * 3) = 53 by rfl,
      show min 7 ((580 - max 36 1) / 7) = 7 by rfl, show min 2 (7 / 3) = 2 by rfl,
      show max 36 (max 1 ((3 - 2 + 1) / 2)) = 36 by rfl]
  rw [treeR3_zeroAnc_76_n73_ok, treeR3_zeroAnc_76_c74_ok]; rfl

private def treeR3_zeroAnc_76_c76 : RungNoAncTree :=
  (.leaf 2 2 1 111)

private theorem treeR3_zeroAnc_76_c76_ok :
    checkRungR3Tree76 54 70 3 7 1 2 treeR3_zeroAnc_76_c76 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n77 : RungNoAncTree :=
  .splitB 53 treeR3_zeroAnc_76_n75 treeR3_zeroAnc_76_c76

private theorem treeR3_zeroAnc_76_n77_ok :
    checkRungR3Tree76 36 70 3 7 1 4 treeR3_zeroAnc_76_n77 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n77; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 70 (580 - 7 * 3) = 70 by rfl,
      show min 7 ((580 - max 36 1) / 7) = 7 by rfl, show min 4 (7 / 3) = 2 by rfl,
      show max 36 (max 1 ((3 - 2 + 1) / 2)) = 36 by rfl]
  rw [treeR3_zeroAnc_76_n75_ok, treeR3_zeroAnc_76_c76_ok]; rfl

private def treeR3_zeroAnc_76_c78 : RungNoAncTree :=
  (.leaf 2 2 1 79)

private theorem treeR3_zeroAnc_76_c78_ok :
    checkRungR3Tree76 36 70 8 12 1 4 treeR3_zeroAnc_76_c78 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n79 : RungNoAncTree :=
  .splitJ 7 treeR3_zeroAnc_76_n77 treeR3_zeroAnc_76_c78

private theorem treeR3_zeroAnc_76_n79_ok :
    checkRungR3Tree76 36 70 3 12 1 4 treeR3_zeroAnc_76_n79 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n79; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 70 (580 - 7 * 3) = 70 by rfl,
      show min 12 ((580 - max 36 1) / 7) = 12 by rfl, show min 4 (12 / 3) = 4 by rfl,
      show max 36 (max 1 ((3 - 4 + 1) / 2)) = 36 by rfl]
  rw [treeR3_zeroAnc_76_n77_ok, treeR3_zeroAnc_76_c78_ok]; rfl

private def treeR3_zeroAnc_76_n80 : RungNoAncTree :=
  .splitB 35 treeR3_zeroAnc_76_n64 treeR3_zeroAnc_76_n79

private theorem treeR3_zeroAnc_76_n80_ok :
    checkRungR3Tree76 1 70 3 12 1 7 treeR3_zeroAnc_76_n80 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n80; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 70 (580 - 7 * 3) = 70 by rfl,
      show min 12 ((580 - max 1 1) / 7) = 12 by rfl, show min 7 (12 / 3) = 4 by rfl,
      show max 1 (max 1 ((3 - 4 + 1) / 2)) = 1 by rfl]
  rw [treeR3_zeroAnc_76_n64_ok, treeR3_zeroAnc_76_n79_ok]; rfl

private def treeR3_zeroAnc_76_c81 : RungNoAncTree :=
  (.splitJ 17 (.leaf 2 2 1 61) (.leaf 2 2 1 138))

private theorem treeR3_zeroAnc_76_c81_ok :
    checkRungR3Tree76 3 36 13 22 1 7 treeR3_zeroAnc_76_c81 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c82 : RungNoAncTree :=
  (.leaf 2 2 1 135)

private theorem treeR3_zeroAnc_76_c82_ok :
    checkRungR3Tree76 37 70 13 22 1 7 treeR3_zeroAnc_76_c82 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n83 : RungNoAncTree :=
  .splitB 36 treeR3_zeroAnc_76_c81 treeR3_zeroAnc_76_c82

private theorem treeR3_zeroAnc_76_n83_ok :
    checkRungR3Tree76 1 70 13 22 1 7 treeR3_zeroAnc_76_n83 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n83; dsimp only
  rw [show max 13 (3 * 1) = 13 by rfl, show min 70 (580 - 7 * 13) = 70 by rfl,
      show min 22 ((580 - max 1 1) / 7) = 22 by rfl, show min 7 (22 / 3) = 7 by rfl,
      show max 1 (max 1 ((13 - 7 + 1) / 2)) = 3 by rfl]
  rw [treeR3_zeroAnc_76_c81_ok, treeR3_zeroAnc_76_c82_ok]; rfl

private def treeR3_zeroAnc_76_n84 : RungNoAncTree :=
  .splitJ 12 treeR3_zeroAnc_76_n80 treeR3_zeroAnc_76_n83

private theorem treeR3_zeroAnc_76_n84_ok :
    checkRungR3Tree76 1 70 3 22 1 7 treeR3_zeroAnc_76_n84 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n84; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 70 (580 - 7 * 3) = 70 by rfl,
      show min 22 ((580 - max 1 1) / 7) = 22 by rfl, show min 7 (22 / 3) = 7 by rfl,
      show max 1 (max 1 ((3 - 7 + 1) / 2)) = 1 by rfl]
  rw [treeR3_zeroAnc_76_n80_ok, treeR3_zeroAnc_76_n83_ok]; rfl

private def treeR3_zeroAnc_76_c85 : RungNoAncTree :=
  (.splitJ 12 (.leaf 2 2 1 161) (.leaf 2 2 1 197))

private theorem treeR3_zeroAnc_76_c85_ok :
    checkRungR3Tree76 71 140 3 22 1 7 treeR3_zeroAnc_76_c85 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n86 : RungNoAncTree :=
  .splitB 70 treeR3_zeroAnc_76_n84 treeR3_zeroAnc_76_c85

private theorem treeR3_zeroAnc_76_n86_ok :
    checkRungR3Tree76 1 140 3 22 1 14 treeR3_zeroAnc_76_n86 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n86; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 140 (580 - 7 * 3) = 140 by rfl,
      show min 22 ((580 - max 1 1) / 7) = 22 by rfl, show min 14 (22 / 3) = 7 by rfl,
      show max 1 (max 1 ((3 - 7 + 1) / 2)) = 1 by rfl]
  rw [treeR3_zeroAnc_76_n84_ok, treeR3_zeroAnc_76_c85_ok]; rfl

private def treeR3_zeroAnc_76_c87 : RungNoAncTree :=
  (.splitJ 32 (.leaf 2 2 1 180) (.leaf 2 2 2 188))

private theorem treeR3_zeroAnc_76_c87_ok :
    checkRungR3Tree76 5 72 23 42 1 14 treeR3_zeroAnc_76_c87 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c88 : RungNoAncTree :=
  (.leaf 2 2 2 186)

private theorem treeR3_zeroAnc_76_c88_ok :
    checkRungR3Tree76 73 140 23 42 1 14 treeR3_zeroAnc_76_c88 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n89 : RungNoAncTree :=
  .splitB 72 treeR3_zeroAnc_76_c87 treeR3_zeroAnc_76_c88

private theorem treeR3_zeroAnc_76_n89_ok :
    checkRungR3Tree76 1 140 23 42 1 14 treeR3_zeroAnc_76_n89 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n89; dsimp only
  rw [show max 23 (3 * 1) = 23 by rfl, show min 140 (580 - 7 * 23) = 140 by rfl,
      show min 42 ((580 - max 1 1) / 7) = 42 by rfl, show min 14 (42 / 3) = 14 by rfl,
      show max 1 (max 1 ((23 - 14 + 1) / 2)) = 5 by rfl]
  rw [treeR3_zeroAnc_76_c87_ok, treeR3_zeroAnc_76_c88_ok]; rfl

private def treeR3_zeroAnc_76_n90 : RungNoAncTree :=
  .splitJ 22 treeR3_zeroAnc_76_n86 treeR3_zeroAnc_76_n89

private theorem treeR3_zeroAnc_76_n90_ok :
    checkRungR3Tree76 1 140 3 42 1 14 treeR3_zeroAnc_76_n90 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n90; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 140 (580 - 7 * 3) = 140 by rfl,
      show min 42 ((580 - max 1 1) / 7) = 42 by rfl, show min 14 (42 / 3) = 14 by rfl,
      show max 1 (max 1 ((3 - 14 + 1) / 2)) = 1 by rfl]
  rw [treeR3_zeroAnc_76_n86_ok, treeR3_zeroAnc_76_n89_ok]; rfl

private def treeR3_zeroAnc_76_c91 : RungNoAncTree :=
  (.splitJ 22 (.leaf 2 2 2 232) (.leaf 2 2 2 258))

private theorem treeR3_zeroAnc_76_c91_ok :
    checkRungR3Tree76 141 280 3 42 1 14 treeR3_zeroAnc_76_c91 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n92 : RungNoAncTree :=
  .splitB 140 treeR3_zeroAnc_76_n90 treeR3_zeroAnc_76_c91

private theorem treeR3_zeroAnc_76_n92_ok :
    checkRungR3Tree76 1 280 3 42 1 27 treeR3_zeroAnc_76_n92 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n92; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 280 (580 - 7 * 3) = 280 by rfl,
      show min 42 ((580 - max 1 1) / 7) = 42 by rfl, show min 27 (42 / 3) = 14 by rfl,
      show max 1 (max 1 ((3 - 14 + 1) / 2)) = 1 by rfl]
  rw [treeR3_zeroAnc_76_n90_ok, treeR3_zeroAnc_76_c91_ok]; rfl

private def treeR3_zeroAnc_76_c93 : RungNoAncTree :=
  (.splitB 78 (.leaf 2 2 2 239) (.leaf 2 2 3 226))

private theorem treeR3_zeroAnc_76_c93_ok :
    checkRungR3Tree76 12 145 43 62 1 20 treeR3_zeroAnc_76_c93 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c94 : RungNoAncTree :=
  (.splitB 212 (.leaf 2 2 3 264) (.leaf 2 2 4 272))

private theorem treeR3_zeroAnc_76_c94_ok :
    checkRungR3Tree76 146 279 43 62 1 20 treeR3_zeroAnc_76_c94 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n95 : RungNoAncTree :=
  .splitB 145 treeR3_zeroAnc_76_c93 treeR3_zeroAnc_76_c94

private theorem treeR3_zeroAnc_76_n95_ok :
    checkRungR3Tree76 8 279 43 62 1 27 treeR3_zeroAnc_76_n95 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n95; dsimp only
  rw [show max 43 (3 * 1) = 43 by rfl, show min 279 (580 - 7 * 43) = 279 by rfl,
      show min 62 ((580 - max 8 1) / 7) = 62 by rfl, show min 27 (62 / 3) = 20 by rfl,
      show max 8 (max 1 ((43 - 20 + 1) / 2)) = 12 by rfl]
  rw [treeR3_zeroAnc_76_c93_ok, treeR3_zeroAnc_76_c94_ok]; rfl

private def treeR3_zeroAnc_76_c96 : RungNoAncTree :=
  (.splitJ 71 (.leaf 2 2 3 265) (.leaf 2 2 3 280))

private theorem treeR3_zeroAnc_76_c96_ok :
    checkRungR3Tree76 18 139 63 81 1 14 treeR3_zeroAnc_76_c96 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c97 : RungNoAncTree :=
  (.splitB 79 (.leaf 2 2 3 264) (.leaf 2 2 3 275))

private theorem treeR3_zeroAnc_76_c97_ok :
    checkRungR3Tree76 18 139 63 81 15 27 treeR3_zeroAnc_76_c97 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n98 : RungNoAncTree :=
  .splitT 14 treeR3_zeroAnc_76_c96 treeR3_zeroAnc_76_c97

private theorem treeR3_zeroAnc_76_n98_ok :
    checkRungR3Tree76 8 279 63 82 1 27 treeR3_zeroAnc_76_n98 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n98; dsimp only
  rw [show max 63 (3 * 1) = 63 by rfl, show min 279 (580 - 7 * 63) = 139 by rfl,
      show min 82 ((580 - max 8 1) / 7) = 81 by rfl, show min 27 (81 / 3) = 27 by rfl,
      show max 8 (max 1 ((63 - 27 + 1) / 2)) = 18 by rfl]
  rw [treeR3_zeroAnc_76_c96_ok, treeR3_zeroAnc_76_c97_ok]; rfl

private def treeR3_zeroAnc_76_n99 : RungNoAncTree :=
  .splitJ 62 treeR3_zeroAnc_76_n95 treeR3_zeroAnc_76_n98

private theorem treeR3_zeroAnc_76_n99_ok :
    checkRungR3Tree76 1 280 43 82 1 27 treeR3_zeroAnc_76_n99 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n99; dsimp only
  rw [show max 43 (3 * 1) = 43 by rfl, show min 280 (580 - 7 * 43) = 279 by rfl,
      show min 82 ((580 - max 1 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 1 (max 1 ((43 - 27 + 1) / 2)) = 8 by rfl]
  rw [treeR3_zeroAnc_76_n95_ok, treeR3_zeroAnc_76_n98_ok]; rfl

private def treeR3_zeroAnc_76_n100 : RungNoAncTree :=
  .splitJ 42 treeR3_zeroAnc_76_n92 treeR3_zeroAnc_76_n99

private theorem treeR3_zeroAnc_76_n100_ok :
    checkRungR3Tree76 1 280 3 82 1 27 treeR3_zeroAnc_76_n100 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n100; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 280 (580 - 7 * 3) = 280 by rfl,
      show min 82 ((580 - max 1 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 1 (max 1 ((3 - 27 + 1) / 2)) = 1 by rfl]
  rw [treeR3_zeroAnc_76_n92_ok, treeR3_zeroAnc_76_n99_ok]; rfl

private def treeR3_zeroAnc_76_c101 : RungNoAncTree :=
  (.splitJ 22 (.leaf 2 2 4 281) (.leaf 2 2 4 288))

private theorem treeR3_zeroAnc_76_c101_ok :
    checkRungR3Tree76 281 420 3 42 1 14 treeR3_zeroAnc_76_c101 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_c102 : RungNoAncTree :=
  (.leaf 2 2 5 304)

private theorem treeR3_zeroAnc_76_c102_ok :
    checkRungR3Tree76 421 559 3 42 1 14 treeR3_zeroAnc_76_c102 = true := by
  decide +kernel

private def treeR3_zeroAnc_76_n103 : RungNoAncTree :=
  .splitB 420 treeR3_zeroAnc_76_c101 treeR3_zeroAnc_76_c102

private theorem treeR3_zeroAnc_76_n103_ok :
    checkRungR3Tree76 281 559 3 82 1 27 treeR3_zeroAnc_76_n103 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n103; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 559 (580 - 7 * 3) = 559 by rfl,
      show min 82 ((580 - max 281 1) / 7) = 42 by rfl, show min 27 (42 / 3) = 14 by rfl,
      show max 281 (max 1 ((3 - 14 + 1) / 2)) = 281 by rfl]
  rw [treeR3_zeroAnc_76_c101_ok, treeR3_zeroAnc_76_c102_ok]; rfl

private def treeR3_zeroAnc_76_n104 : RungNoAncTree :=
  .splitB 280 treeR3_zeroAnc_76_n100 treeR3_zeroAnc_76_n103

private theorem treeR3_zeroAnc_76_n104_ok :
    checkRungR3Tree76 1 580 3 82 1 27 treeR3_zeroAnc_76_n104 = true := by
  unfold checkRungR3Tree76 treeR3_zeroAnc_76_n104; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 580 (580 - 7 * 3) = 559 by rfl,
      show min 82 ((580 - max 1 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 1 (max 1 ((3 - 27 + 1) / 2)) = 1 by rfl]
  rw [treeR3_zeroAnc_76_n100_ok, treeR3_zeroAnc_76_n103_ok]; rfl

def treeR3_zeroAnc_76 : RungNoAncTree := treeR3_zeroAnc_76_n104

theorem treeR3_zeroAnc_76_ok :
    checkRungR3Tree76 1 580 3 82 1 27 treeR3_zeroAnc_76 = true :=
  treeR3_zeroAnc_76_n104_ok

/-! ### `row3R3_tile_76` (`W ≤ 580`, `1,180 B/W17`) -/

private theorem r3_76_leaf_1 : row3R3Cost 71 12 ≤ 1300000000000 * 15 := by decide +kernel
private theorem r3_76_leaf_2 : row3R3Cost 71 22 ≤ 1300000000000 * 98 := by decide +kernel
private theorem r3_76_leaf_3 : row3R3Cost 142 22 ≤ 1300000000000 * 86 := by decide +kernel
private theorem r3_76_leaf_4 : row3R3Cost 142 32 ≤ 1300000000000 * 173 := by decide +kernel
private theorem r3_76_leaf_5 : row3R3Cost 142 42 ≤ 1300000000000 * 248 := by decide +kernel
private theorem r3_76_leaf_6 : row3R3Cost 283 22 ≤ 1300000000000 * 157 := by decide +kernel
private theorem r3_76_leaf_7 : row3R3Cost 213 32 ≤ 1300000000000 * 304 := by decide +kernel
private theorem r3_76_leaf_8 : row3R3Cost 213 42 ≤ 1300000000000 * 374 := by decide +kernel
private theorem r3_76_leaf_9 : row3R3Cost 283 32 ≤ 1300000000000 * 375 := by decide +kernel
private theorem r3_76_leaf_10 : row3R3Cost 248 42 ≤ 1300000000000 * 445 := by decide +kernel
private theorem r3_76_leaf_11 : row3R3Cost 283 42 ≤ 1300000000000 * 480 := by decide +kernel
private theorem r3_76_leaf_12 : row3R3Cost 86 61 ≤ 1300000000000 * 323 := by decide +kernel
private theorem r3_76_leaf_13 : row3R3Cost 118 52 ≤ 1300000000000 * 388 := by decide +kernel
private theorem r3_76_leaf_14 : row3R3Cost 150 52 ≤ 1300000000000 * 420 := by decide +kernel
private theorem r3_76_leaf_15 : row3R3Cost 118 61 ≤ 1300000000000 * 458 := by decide +kernel
private theorem r3_76_leaf_16 : row3R3Cost 150 57 ≤ 1300000000000 * 490 := by decide +kernel
private theorem r3_76_leaf_17 : row3R3Cost 134 61 ≤ 1300000000000 * 525 := by decide +kernel
private theorem r3_76_leaf_18a : row3R3Cost 142 61 ≤ 1300000000000 * 541 := by decide +kernel
private theorem r3_76_leaf_18b : row3R3Cost 150 61 ≤ 1300000000000 * 549 := by decide +kernel
private theorem r3_76_leaf_19 : row3R3Cost 88 70 ≤ 1300000000000 * 465 := by decide +kernel
private theorem r3_76_leaf_20 : row3R3Cost 83 77 ≤ 1300000000000 * 533 := by decide +kernel
private theorem r3_76_leaf_21 : row3R3Cost 117 66 ≤ 1300000000000 * 523 := by decide +kernel
private theorem r3_76_leaf_22 : row3R3Cost 111 70 ≤ 1300000000000 * 558 := by decide +kernel
private theorem r3_76_leaf_23 : row3R3Cost 132 64 ≤ 1300000000000 * 552 := by decide +kernel
private theorem r3_76_leaf_24 : row3R3Cost 125 66 ≤ 1300000000000 * 573 := by decide +kernel
private theorem r3_76_leaf_25 : row3R3Cost 146 63 ≤ 1300000000000 * 567 := by decide +kernel
private theorem r3_76_leaf_26 : row3R3Cost 183 47 ≤ 1300000000000 * 452 := by decide +kernel
private theorem r3_76_leaf_27 : row3R3Cost 183 52 ≤ 1300000000000 * 487 := by decide +kernel
private theorem r3_76_leaf_28 : row3R3Cost 215 47 ≤ 1300000000000 * 485 := by decide +kernel
private theorem r3_76_leaf_29 : row3R3Cost 199 52 ≤ 1300000000000 * 520 := by decide +kernel
private theorem r3_76_leaf_30 : row3R3Cost 215 50 ≤ 1300000000000 * 536 := by decide +kernel
private theorem r3_76_leaf_31 : row3R3Cost 215 52 ≤ 1300000000000 * 557 := by decide +kernel
private theorem r3_76_leaf_32 : row3R3Cost 165 57 ≤ 1300000000000 * 522 := by decide +kernel
private theorem r3_76_leaf_33 : row3R3Cost 180 55 ≤ 1300000000000 * 537 := by decide +kernel
private theorem r3_76_leaf_34 : row3R3Cost 173 57 ≤ 1300000000000 * 558 := by decide +kernel
private theorem r3_76_leaf_35 : row3R3Cost 180 57 ≤ 1300000000000 * 566 := by decide +kernel
private theorem r3_76_leaf_36 : row3R3Cost 162 59 ≤ 1300000000000 * 557 := by decide +kernel
private theorem r3_76_leaf_37 : row3R3Cost 155 61 ≤ 1300000000000 * 571 := by decide +kernel
private theorem r3_76_leaf_38 : row3R3Cost 160 60 ≤ 1300000000000 * 576 := by decide +kernel
private theorem r3_76_leaf_39 : row3R3Cost 168 59 ≤ 1300000000000 * 569 := by decide +kernel
private theorem r3_76_leaf_40 : row3R3Cost 174 58 ≤ 1300000000000 * 575 := by decide +kernel
private theorem r3_76_leaf_41 : row3R3Cost 188 55 ≤ 1300000000000 * 552 := by decide +kernel
private theorem r3_76_leaf_42 : row3R3Cost 195 54 ≤ 1300000000000 * 560 := by decide +kernel
private theorem r3_76_leaf_43 : row3R3Cost 195 55 ≤ 1300000000000 * 574 := by decide +kernel
private theorem r3_76_leaf_44 : row3R3Cost 184 57 ≤ 1300000000000 * 573 := by decide +kernel
private theorem r3_76_leaf_45 : row3R3Cost 188 56 ≤ 1300000000000 * 577 := by decide +kernel
private theorem r3_76_leaf_46 : row3R3Cost 202 54 ≤ 1300000000000 * 567 := by decide +kernel
private theorem r3_76_leaf_47 : row3R3Cost 209 53 ≤ 1300000000000 * 574 := by decide +kernel
private theorem r3_76_leaf_48 : row3R3Cost 247 47 ≤ 1300000000000 * 517 := by decide +kernel
private theorem r3_76_leaf_49 : row3R3Cost 230 50 ≤ 1300000000000 * 552 := by decide +kernel
private theorem r3_76_leaf_50 : row3R3Cost 223 52 ≤ 1300000000000 * 573 := by decide +kernel
private theorem r3_76_leaf_51 : row3R3Cost 244 49 ≤ 1300000000000 * 567 := by decide +kernel
private theorem r3_76_leaf_52 : row3R3Cost 263 47 ≤ 1300000000000 * 549 := by decide +kernel
private theorem r3_76_leaf_53 : row3R3Cost 279 45 ≤ 1300000000000 * 565 := by decide +kernel
private theorem r3_76_leaf_54 : row3R3Cost 425 22 ≤ 1300000000000 * 298 := by decide +kernel
private theorem r3_76_leaf_55 : row3R3Cost 351 32 ≤ 1300000000000 * 445 := by decide +kernel
private theorem r3_76_leaf_56 : row3R3Cost 316 37 ≤ 1300000000000 * 515 := by decide +kernel
private theorem r3_76_leaf_57 : row3R3Cost 314 42 ≤ 1300000000000 * 550 := by decide +kernel
private theorem r3_76_leaf_58 : row3R3Cost 349 37 ≤ 1300000000000 * 548 := by decide +kernel
private theorem r3_76_leaf_59 : row3R3Cost 419 32 ≤ 1300000000000 * 513 := by decide +kernel
private theorem r3_76_leaf_60 : row3R3Cost 566 22 ≤ 1300000000000 * 440 := by decide +kernel

theorem row3R3_tile_76 {b j : ℕ}
    (hj2 : 2 ≤ j) (hj2b : j ≤ 2 * b) (hw : b + 7 * j ≤ 580) :
    ∃ b1 j1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ b1 ≤ 580 ∧ j1 ≤ 82 ∧
      row3R3Cost b1 j1 ≤ 1300000000000 * (b + 7 * j) := by
  by_cases h_b283 : b ≤ 283
  ·
    by_cases h_j42 : j ≤ 42
    ·
      by_cases h_b142 : b ≤ 142
      ·
        by_cases h_j22 : j ≤ 22
        ·
          by_cases h_b71 : b ≤ 71
          ·
            by_cases h_j12 : j ≤ 12
            ·
              exact ⟨71, 12, by omega, by omega, by omega, by omega, r3_76_leaf_1.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨71, 22, by omega, by omega, by omega, by omega, r3_76_leaf_2.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            exact ⟨142, 22, by omega, by omega, by omega, by omega, r3_76_leaf_3.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_j32 : j ≤ 32
          ·
            exact ⟨142, 32, by omega, by omega, by omega, by omega, r3_76_leaf_4.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            exact ⟨142, 42, by omega, by omega, by omega, by omega, r3_76_leaf_5.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_j22 : j ≤ 22
        ·
          exact ⟨283, 22, by omega, by omega, by omega, by omega, r3_76_leaf_6.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b213 : b ≤ 213
          ·
            by_cases h_j32 : j ≤ 32
            ·
              exact ⟨213, 32, by omega, by omega, by omega, by omega, r3_76_leaf_7.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨213, 42, by omega, by omega, by omega, by omega, r3_76_leaf_8.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_j32 : j ≤ 32
            ·
              exact ⟨283, 32, by omega, by omega, by omega, by omega, r3_76_leaf_9.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b248 : b ≤ 248
              ·
                exact ⟨248, 42, by omega, by omega, by omega, by omega, r3_76_leaf_10.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨283, 42, by omega, by omega, by omega, by omega, r3_76_leaf_11.trans (Nat.mul_le_mul_left _ (by omega))⟩
    ·
      by_cases h_b150 : b ≤ 150
      ·
        by_cases h_j61 : j ≤ 61
        ·
          by_cases h_b86 : b ≤ 86
          ·
            exact ⟨86, 61, by omega, by omega, by omega, by omega, r3_76_leaf_12.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_j52 : j ≤ 52
            ·
              by_cases h_b118 : b ≤ 118
              ·
                exact ⟨118, 52, by omega, by omega, by omega, by omega, r3_76_leaf_13.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨150, 52, by omega, by omega, by omega, by omega, r3_76_leaf_14.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b118 : b ≤ 118
              ·
                exact ⟨118, 61, by omega, by omega, by omega, by omega, r3_76_leaf_15.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_j57 : j ≤ 57
                ·
                  exact ⟨150, 57, by omega, by omega, by omega, by omega, r3_76_leaf_16.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_b134 : b ≤ 134
                  ·
                    exact ⟨134, 61, by omega, by omega, by omega, by omega, r3_76_leaf_17.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    by_cases hx : b ≤ 142
                    · exact ⟨142, 61, by omega, by omega, by omega, by omega, r3_76_leaf_18a.trans (Nat.mul_le_mul_left _ (by omega))⟩
                    · exact ⟨150, 61, by omega, by omega, by omega, by omega, r3_76_leaf_18b.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b88 : b ≤ 88
          ·
            by_cases h_j70 : j ≤ 70
            ·
              exact ⟨88, 70, by omega, by omega, by omega, by omega, r3_76_leaf_19.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨83, 77, by omega, by omega, by omega, by omega, r3_76_leaf_20.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b117 : b ≤ 117
            ·
              by_cases h_j66 : j ≤ 66
              ·
                exact ⟨117, 66, by omega, by omega, by omega, by omega, r3_76_leaf_21.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨111, 70, by omega, by omega, by omega, by omega, r3_76_leaf_22.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b132 : b ≤ 132
              ·
                by_cases h_j64 : j ≤ 64
                ·
                  exact ⟨132, 64, by omega, by omega, by omega, by omega, r3_76_leaf_23.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨125, 66, by omega, by omega, by omega, by omega, r3_76_leaf_24.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨146, 63, by omega, by omega, by omega, by omega, r3_76_leaf_25.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_b215 : b ≤ 215
        ·
          by_cases h_j52 : j ≤ 52
          ·
            by_cases h_b183 : b ≤ 183
            ·
              by_cases h_j47 : j ≤ 47
              ·
                exact ⟨183, 47, by omega, by omega, by omega, by omega, r3_76_leaf_26.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨183, 52, by omega, by omega, by omega, by omega, r3_76_leaf_27.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_j47 : j ≤ 47
              ·
                exact ⟨215, 47, by omega, by omega, by omega, by omega, r3_76_leaf_28.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b199 : b ≤ 199
                ·
                  exact ⟨199, 52, by omega, by omega, by omega, by omega, r3_76_leaf_29.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_j50 : j ≤ 50
                  ·
                    exact ⟨215, 50, by omega, by omega, by omega, by omega, r3_76_leaf_30.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨215, 52, by omega, by omega, by omega, by omega, r3_76_leaf_31.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b180 : b ≤ 180
            ·
              by_cases h_j57 : j ≤ 57
              ·
                by_cases h_b165 : b ≤ 165
                ·
                  exact ⟨165, 57, by omega, by omega, by omega, by omega, r3_76_leaf_32.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_j55 : j ≤ 55
                  ·
                    exact ⟨180, 55, by omega, by omega, by omega, by omega, r3_76_leaf_33.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    by_cases h_b173 : b ≤ 173
                    ·
                      exact ⟨173, 57, by omega, by omega, by omega, by omega, r3_76_leaf_34.trans (Nat.mul_le_mul_left _ (by omega))⟩
                    ·
                      exact ⟨180, 57, by omega, by omega, by omega, by omega, r3_76_leaf_35.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b162 : b ≤ 162
                ·
                  by_cases h_j59 : j ≤ 59
                  ·
                    exact ⟨162, 59, by omega, by omega, by omega, by omega, r3_76_leaf_36.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    by_cases h_b155 : b ≤ 155
                    ·
                      exact ⟨155, 61, by omega, by omega, by omega, by omega, r3_76_leaf_37.trans (Nat.mul_le_mul_left _ (by omega))⟩
                    ·
                      exact ⟨160, 60, by omega, by omega, by omega, by omega, r3_76_leaf_38.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_b168 : b ≤ 168
                  ·
                    exact ⟨168, 59, by omega, by omega, by omega, by omega, r3_76_leaf_39.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨174, 58, by omega, by omega, by omega, by omega, r3_76_leaf_40.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b195 : b ≤ 195
              ·
                by_cases h_j55 : j ≤ 55
                ·
                  by_cases h_b188 : b ≤ 188
                  ·
                    exact ⟨188, 55, by omega, by omega, by omega, by omega, r3_76_leaf_41.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    by_cases h_j54 : j ≤ 54
                    ·
                      exact ⟨195, 54, by omega, by omega, by omega, by omega, r3_76_leaf_42.trans (Nat.mul_le_mul_left _ (by omega))⟩
                    ·
                      exact ⟨195, 55, by omega, by omega, by omega, by omega, r3_76_leaf_43.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_b184 : b ≤ 184
                  ·
                    exact ⟨184, 57, by omega, by omega, by omega, by omega, r3_76_leaf_44.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨188, 56, by omega, by omega, by omega, by omega, r3_76_leaf_45.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b202 : b ≤ 202
                ·
                  exact ⟨202, 54, by omega, by omega, by omega, by omega, r3_76_leaf_46.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨209, 53, by omega, by omega, by omega, by omega, r3_76_leaf_47.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b247 : b ≤ 247
          ·
            by_cases h_j47 : j ≤ 47
            ·
              exact ⟨247, 47, by omega, by omega, by omega, by omega, r3_76_leaf_48.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b230 : b ≤ 230
              ·
                by_cases h_j50 : j ≤ 50
                ·
                  exact ⟨230, 50, by omega, by omega, by omega, by omega, r3_76_leaf_49.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨223, 52, by omega, by omega, by omega, by omega, r3_76_leaf_50.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨244, 49, by omega, by omega, by omega, by omega, r3_76_leaf_51.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b263 : b ≤ 263
            ·
              exact ⟨263, 47, by omega, by omega, by omega, by omega, r3_76_leaf_52.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨279, 45, by omega, by omega, by omega, by omega, r3_76_leaf_53.trans (Nat.mul_le_mul_left _ (by omega))⟩
  ·
    by_cases h_b425 : b ≤ 425
    ·
      by_cases h_j22 : j ≤ 22
      ·
        exact ⟨425, 22, by omega, by omega, by omega, by omega, r3_76_leaf_54.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_b351 : b ≤ 351
        ·
          by_cases h_j32 : j ≤ 32
          ·
            exact ⟨351, 32, by omega, by omega, by omega, by omega, r3_76_leaf_55.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b316 : b ≤ 316
            ·
              by_cases h_j37 : j ≤ 37
              ·
                exact ⟨316, 37, by omega, by omega, by omega, by omega, r3_76_leaf_56.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨314, 42, by omega, by omega, by omega, by omega, r3_76_leaf_57.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨349, 37, by omega, by omega, by omega, by omega, r3_76_leaf_58.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          exact ⟨419, 32, by omega, by omega, by omega, by omega, r3_76_leaf_59.trans (Nat.mul_le_mul_left _ (by omega))⟩
    ·
      exact ⟨566, 22, by omega, by omega, by omega, by omega, r3_76_leaf_60.trans (Nat.mul_le_mul_left _ (by omega))⟩

end Koala6978.Jet4.Subcase2bBudgetsR3_76
