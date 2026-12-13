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

abbrev need24K22_76 : ℕ := 657399913130404252

theorem need24K22_76_eq : layerNeed24000_6976 - 22 * 1911342284634230 = need24K22_76 := by decide

-- The surcharge applies to each complete block of 81 units of weight.
-- A list of total weight at most 503 pays at most six surcharges.
def r3Price77 (w : ℕ) : ℕ :=
  1180000000000 * w + 15125000000000 * (w / 81)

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
          (layerNeed24000_6976 - 22 * 1911342284634230) M we = true ∧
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

private def treeR3_76_c0 : RungNoAncTree :=
  (.leaf 0 2 1 1)

private theorem treeR3_76_c0_ok :
    checkRungR3Tree76 1 11 3 10 1 3 treeR3_76_c0 = true := by
  decide +kernel

private def treeR3_76_c1 : RungNoAncTree :=
  (.leaf 0 2 1 1)

private theorem treeR3_76_c1_ok :
    checkRungR3Tree76 12 29 3 6 1 2 treeR3_76_c1 = true := by
  decide +kernel

private def treeR3_76_c2 : RungNoAncTree :=
  (.splitJ 4 (.splitB 35 (.leaf 0 2 1 1) (.leaf 2 2 1 22)) (.splitB 38 (.splitB 34 (.splitJ 5 (.splitB 32 (.leaf 0 2 1 1) (.leaf 2 2 1 29)) (.leaf 2 2 1 24)) (.leaf 2 2 1 43)) (.leaf 2 2 1 67)))

private theorem treeR3_76_c2_ok :
    checkRungR3Tree76 30 46 3 6 1 2 treeR3_76_c2 = true := by
  decide +kernel

private def treeR3_76_n3 : RungNoAncTree :=
  .splitB 29 treeR3_76_c1 treeR3_76_c2

private theorem treeR3_76_n3_ok :
    checkRungR3Tree76 12 46 3 6 1 3 treeR3_76_n3 = true := by
  unfold checkRungR3Tree76 treeR3_76_n3; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 46 (580 - 7 * 3) = 46 by rfl,
      show min 6 ((580 - max 12 1) / 7) = 6 by rfl, show min 3 (6 / 3) = 2 by rfl,
      show max 12 (max 1 ((3 - 2 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_c1_ok, treeR3_76_c2_ok]; rfl

private def treeR3_76_c4 : RungNoAncTree :=
  (.splitB 23 (.leaf 0 2 1 1) (.splitJ 7 (.splitB 26 (.leaf 0 2 1 1) (.splitB 28 (.leaf 2 2 1 23) (.leaf 2 2 1 36))) (.splitB 26 (.leaf 2 2 1 26) (.leaf 2 2 1 43))))

private theorem treeR3_76_c4_ok :
    checkRungR3Tree76 12 29 7 8 1 3 treeR3_76_c4 = true := by
  decide +kernel

private def treeR3_76_c5 : RungNoAncTree :=
  (.splitB 20 (.splitB 16 (.splitJ 9 (.leaf 0 2 1 1) (.splitB 14 (.leaf 2 2 1 21) (.leaf 2 2 1 33))) (.splitJ 9 (.splitB 18 (.leaf 0 2 1 1) (.leaf 2 2 1 24)) (.leaf 2 2 1 40))) (.leaf 2 2 1 33))

private theorem treeR3_76_c5_ok :
    checkRungR3Tree76 12 29 9 10 1 3 treeR3_76_c5 = true := by
  decide +kernel

private def treeR3_76_n6 : RungNoAncTree :=
  .splitJ 8 treeR3_76_c4 treeR3_76_c5

private theorem treeR3_76_n6_ok :
    checkRungR3Tree76 12 29 7 10 1 3 treeR3_76_n6 = true := by
  unfold checkRungR3Tree76 treeR3_76_n6; dsimp only
  rw [show max 7 (3 * 1) = 7 by rfl, show min 29 (580 - 7 * 7) = 29 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((7 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_c4_ok, treeR3_76_c5_ok]; rfl

private def treeR3_76_c7 : RungNoAncTree :=
  (.splitJ 8 (.leaf 2 2 1 42) (.leaf 2 2 1 75))

private theorem treeR3_76_c7_ok :
    checkRungR3Tree76 30 46 7 10 1 3 treeR3_76_c7 = true := by
  decide +kernel

private def treeR3_76_n8 : RungNoAncTree :=
  .splitB 29 treeR3_76_n6 treeR3_76_c7

private theorem treeR3_76_n8_ok :
    checkRungR3Tree76 12 46 7 10 1 3 treeR3_76_n8 = true := by
  unfold checkRungR3Tree76 treeR3_76_n8; dsimp only
  rw [show max 7 (3 * 1) = 7 by rfl, show min 46 (580 - 7 * 7) = 46 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((7 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_n6_ok, treeR3_76_c7_ok]; rfl

private def treeR3_76_n9 : RungNoAncTree :=
  .splitJ 6 treeR3_76_n3 treeR3_76_n8

private theorem treeR3_76_n9_ok :
    checkRungR3Tree76 12 46 3 10 1 3 treeR3_76_n9 = true := by
  unfold checkRungR3Tree76 treeR3_76_n9; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 46 (580 - 7 * 3) = 46 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((3 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_n3_ok, treeR3_76_n8_ok]; rfl

private def treeR3_76_c10 : RungNoAncTree :=
  (.splitJ 6 (.leaf 2 2 1 90) (.leaf 2 2 1 122))

private theorem treeR3_76_c10_ok :
    checkRungR3Tree76 47 80 3 10 1 3 treeR3_76_c10 = true := by
  decide +kernel

private def treeR3_76_n11 : RungNoAncTree :=
  .splitB 46 treeR3_76_n9 treeR3_76_c10

private theorem treeR3_76_n11_ok :
    checkRungR3Tree76 12 80 3 10 1 3 treeR3_76_n11 = true := by
  unfold checkRungR3Tree76 treeR3_76_n11; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 80 (580 - 7 * 3) = 80 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((3 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_n9_ok, treeR3_76_c10_ok]; rfl

private def treeR3_76_c12 : RungNoAncTree :=
  (.leaf 2 2 1 191)

private theorem treeR3_76_c12_ok :
    checkRungR3Tree76 81 148 3 10 1 3 treeR3_76_c12 = true := by
  decide +kernel

private def treeR3_76_n13 : RungNoAncTree :=
  .splitB 80 treeR3_76_n11 treeR3_76_c12

private theorem treeR3_76_n13_ok :
    checkRungR3Tree76 12 148 3 10 1 3 treeR3_76_n13 = true := by
  unfold checkRungR3Tree76 treeR3_76_n13; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 148 (580 - 7 * 3) = 148 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((3 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_n11_ok, treeR3_76_c12_ok]; rfl

private def treeR3_76_c14 : RungNoAncTree :=
  (.leaf 2 2 2 252)

private theorem treeR3_76_c14_ok :
    checkRungR3Tree76 149 285 3 10 1 3 treeR3_76_c14 = true := by
  decide +kernel

private def treeR3_76_n15 : RungNoAncTree :=
  .splitB 148 treeR3_76_n13 treeR3_76_c14

private theorem treeR3_76_n15_ok :
    checkRungR3Tree76 12 285 3 10 1 3 treeR3_76_n15 = true := by
  unfold checkRungR3Tree76 treeR3_76_n15; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 285 (580 - 7 * 3) = 285 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((3 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_n13_ok, treeR3_76_c14_ok]; rfl

private def treeR3_76_c16 : RungNoAncTree :=
  (.leaf 2 2 3 299)

private theorem treeR3_76_c16_ok :
    checkRungR3Tree76 286 559 3 10 1 3 treeR3_76_c16 = true := by
  decide +kernel

private def treeR3_76_n17 : RungNoAncTree :=
  .splitB 285 treeR3_76_n15 treeR3_76_c16

private theorem treeR3_76_n17_ok :
    checkRungR3Tree76 12 559 3 10 1 3 treeR3_76_n17 = true := by
  unfold checkRungR3Tree76 treeR3_76_n17; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 559 (580 - 7 * 3) = 559 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((3 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_n15_ok, treeR3_76_c16_ok]; rfl

private def treeR3_76_n18 : RungNoAncTree :=
  .splitB 11 treeR3_76_c0 treeR3_76_n17

private theorem treeR3_76_n18_ok :
    checkRungR3Tree76 1 559 3 10 1 27 treeR3_76_n18 = true := by
  unfold checkRungR3Tree76 treeR3_76_n18; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 559 (580 - 7 * 3) = 559 by rfl,
      show min 10 ((580 - max 1 1) / 7) = 10 by rfl, show min 27 (10 / 3) = 3 by rfl,
      show max 1 (max 1 ((3 - 3 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_c0_ok, treeR3_76_n17_ok]; rfl

private def treeR3_76_c19 : RungNoAncTree :=
  (.splitJ 15 (.splitB 18 (.splitJ 13 (.splitJ 12 (.splitB 11 (.splitJ 11 (.leaf 2 2 1 22) (.leaf 2 2 1 48)) (.leaf 2 2 1 47)) (.leaf 2 2 1 72)) (.leaf 2 2 1 91)) (.leaf 2 2 1 69)) (.leaf 2 2 1 121))

private theorem treeR3_76_c19_ok :
    checkRungR3Tree76 3 33 11 19 1 6 treeR3_76_c19 = true := by
  decide +kernel

private def treeR3_76_c20 : RungNoAncTree :=
  (.splitJ 15 (.leaf 2 2 1 116) (.leaf 2 2 1 165))

private theorem treeR3_76_c20_ok :
    checkRungR3Tree76 34 63 11 19 1 6 treeR3_76_c20 = true := by
  decide +kernel

private def treeR3_76_n21 : RungNoAncTree :=
  .splitB 33 treeR3_76_c19 treeR3_76_c20

private theorem treeR3_76_n21_ok :
    checkRungR3Tree76 1 63 11 19 1 9 treeR3_76_n21 = true := by
  unfold checkRungR3Tree76 treeR3_76_n21; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 63 (580 - 7 * 11) = 63 by rfl,
      show min 19 ((580 - max 1 1) / 7) = 19 by rfl, show min 9 (19 / 3) = 6 by rfl,
      show max 1 (max 1 ((11 - 6 + 1) / 2)) = 3 by rfl]
  rw [treeR3_76_c19_ok, treeR3_76_c20_ok]; rfl

private def treeR3_76_c22 : RungNoAncTree :=
  (.splitB 34 (.leaf 2 2 1 166) (.leaf 2 2 1 194))

private theorem treeR3_76_c22_ok :
    checkRungR3Tree76 1 63 20 28 1 9 treeR3_76_c22 = true := by
  decide +kernel

private def treeR3_76_n23 : RungNoAncTree :=
  .splitJ 19 treeR3_76_n21 treeR3_76_c22

private theorem treeR3_76_n23_ok :
    checkRungR3Tree76 1 63 11 28 1 9 treeR3_76_n23 = true := by
  unfold checkRungR3Tree76 treeR3_76_n23; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 63 (580 - 7 * 11) = 63 by rfl,
      show min 28 ((580 - max 1 1) / 7) = 28 by rfl, show min 9 (28 / 3) = 9 by rfl,
      show max 1 (max 1 ((11 - 9 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n21_ok, treeR3_76_c22_ok]; rfl

private def treeR3_76_c24 : RungNoAncTree :=
  (.splitJ 19 (.splitB 95 (.leaf 2 2 1 187) (.leaf 2 2 1 230)) (.splitB 95 (.leaf 2 2 1 221) (.leaf 2 2 2 220)))

private theorem treeR3_76_c24_ok :
    checkRungR3Tree76 64 126 11 28 1 9 treeR3_76_c24 = true := by
  decide +kernel

private def treeR3_76_n25 : RungNoAncTree :=
  .splitB 63 treeR3_76_n23 treeR3_76_c24

private theorem treeR3_76_n25_ok :
    checkRungR3Tree76 1 126 11 28 1 15 treeR3_76_n25 = true := by
  unfold checkRungR3Tree76 treeR3_76_n25; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 126 (580 - 7 * 11) = 126 by rfl,
      show min 28 ((580 - max 1 1) / 7) = 28 by rfl, show min 15 (28 / 3) = 9 by rfl,
      show max 1 (max 1 ((11 - 9 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n23_ok, treeR3_76_c24_ok]; rfl

private def treeR3_76_c26 : RungNoAncTree :=
  (.splitB 67 (.splitB 38 (.leaf 2 2 1 222) (.leaf 2 2 2 195)) (.splitB 97 (.leaf 2 2 2 223) (.leaf 2 2 2 248)))

private theorem treeR3_76_c26_ok :
    checkRungR3Tree76 7 126 29 37 1 15 treeR3_76_c26 = true := by
  decide +kernel

private def treeR3_76_c27 : RungNoAncTree :=
  (.splitB 69 (.leaf 2 2 2 230) (.splitJ 42 (.leaf 2 2 2 256) (.leaf 2 2 2 267)))

private theorem treeR3_76_c27_ok :
    checkRungR3Tree76 7 126 38 46 1 15 treeR3_76_c27 = true := by
  decide +kernel

private def treeR3_76_n28 : RungNoAncTree :=
  .splitJ 37 treeR3_76_c26 treeR3_76_c27

private theorem treeR3_76_n28_ok :
    checkRungR3Tree76 1 126 29 46 1 15 treeR3_76_n28 = true := by
  unfold checkRungR3Tree76 treeR3_76_n28; dsimp only
  rw [show max 29 (3 * 1) = 29 by rfl, show min 126 (580 - 7 * 29) = 126 by rfl,
      show min 46 ((580 - max 1 1) / 7) = 46 by rfl, show min 15 (46 / 3) = 15 by rfl,
      show max 1 (max 1 ((29 - 15 + 1) / 2)) = 7 by rfl]
  rw [treeR3_76_c26_ok, treeR3_76_c27_ok]; rfl

private def treeR3_76_n29 : RungNoAncTree :=
  .splitJ 28 treeR3_76_n25 treeR3_76_n28

private theorem treeR3_76_n29_ok :
    checkRungR3Tree76 1 126 11 46 1 15 treeR3_76_n29 = true := by
  unfold checkRungR3Tree76 treeR3_76_n29; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 126 (580 - 7 * 11) = 126 by rfl,
      show min 46 ((580 - max 1 1) / 7) = 46 by rfl, show min 15 (46 / 3) = 15 by rfl,
      show max 1 (max 1 ((11 - 15 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n25_ok, treeR3_76_n28_ok]; rfl

private def treeR3_76_c30 : RungNoAncTree :=
  (.splitB 189 (.splitJ 19 (.leaf 2 2 2 240) (.leaf 2 2 2 254)) (.splitJ 19 (.leaf 2 2 3 266) (.leaf 2 2 3 274)))

private theorem treeR3_76_c30_ok :
    checkRungR3Tree76 127 252 11 28 1 15 treeR3_76_c30 = true := by
  decide +kernel

private def treeR3_76_c31 : RungNoAncTree :=
  (.splitJ 37 (.splitB 158 (.leaf 2 2 2 267) (.leaf 2 2 3 263)) (.splitB 158 (.splitJ 42 (.leaf 2 2 3 255) (.leaf 2 2 3 265)) (.splitJ 42 (.leaf 2 2 3 275) (.leaf 2 2 3 280))))

private theorem treeR3_76_c31_ok :
    checkRungR3Tree76 127 189 29 46 1 15 treeR3_76_c31 = true := by
  decide +kernel

private def treeR3_76_c32 : RungNoAncTree :=
  (.splitJ 37 (.splitB 221 (.leaf 2 2 3 281) (.leaf 2 2 3 293)) (.splitB 221 (.splitJ 42 (.leaf 2 2 3 288) (.leaf 2 2 3 291)) (.splitJ 42 (.leaf 2 2 4 284) (.leaf 2 2 4 287))))

private theorem treeR3_76_c32_ok :
    checkRungR3Tree76 190 252 29 46 1 15 treeR3_76_c32 = true := by
  decide +kernel

private def treeR3_76_n33 : RungNoAncTree :=
  .splitB 189 treeR3_76_c31 treeR3_76_c32

private theorem treeR3_76_n33_ok :
    checkRungR3Tree76 127 252 29 46 1 15 treeR3_76_n33 = true := by
  unfold checkRungR3Tree76 treeR3_76_n33; dsimp only
  rw [show max 29 (3 * 1) = 29 by rfl, show min 252 (580 - 7 * 29) = 252 by rfl,
      show min 46 ((580 - max 127 1) / 7) = 46 by rfl, show min 15 (46 / 3) = 15 by rfl,
      show max 127 (max 1 ((29 - 15 + 1) / 2)) = 127 by rfl]
  rw [treeR3_76_c31_ok, treeR3_76_c32_ok]; rfl

private def treeR3_76_n34 : RungNoAncTree :=
  .splitJ 28 treeR3_76_c30 treeR3_76_n33

private theorem treeR3_76_n34_ok :
    checkRungR3Tree76 127 252 11 46 1 15 treeR3_76_n34 = true := by
  unfold checkRungR3Tree76 treeR3_76_n34; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 252 (580 - 7 * 11) = 252 by rfl,
      show min 46 ((580 - max 127 1) / 7) = 46 by rfl, show min 15 (46 / 3) = 15 by rfl,
      show max 127 (max 1 ((11 - 15 + 1) / 2)) = 127 by rfl]
  rw [treeR3_76_c30_ok, treeR3_76_n33_ok]; rfl

private def treeR3_76_n35 : RungNoAncTree :=
  .splitB 126 treeR3_76_n29 treeR3_76_n34

private theorem treeR3_76_n35_ok :
    checkRungR3Tree76 1 252 11 46 1 27 treeR3_76_n35 = true := by
  unfold checkRungR3Tree76 treeR3_76_n35; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 252 (580 - 7 * 11) = 252 by rfl,
      show min 46 ((580 - max 1 1) / 7) = 46 by rfl, show min 27 (46 / 3) = 15 by rfl,
      show max 1 (max 1 ((11 - 15 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n29_ok, treeR3_76_n34_ok]; rfl

private def treeR3_76_c36 : RungNoAncTree :=
  (.splitB 73 (.leaf 2 2 2 261) (.splitB 103 (.leaf 2 2 3 249) (.splitJ 51 (.leaf 2 2 3 263) (.leaf 2 2 3 273))))

private theorem treeR3_76_c36_ok :
    checkRungR3Tree76 13 132 47 55 1 21 treeR3_76_c36 = true := by
  decide +kernel

private def treeR3_76_c37 : RungNoAncTree :=
  (.leaf 2 2 3 258)

private theorem treeR3_76_c37_ok :
    checkRungR3Tree76 18 75 56 64 1 21 treeR3_76_c37 = true := by
  decide +kernel

private def treeR3_76_c38 : RungNoAncTree :=
  (.splitB 104 (.leaf 2 2 3 273) (.splitJ 58 (.leaf 2 2 3 280) (.leaf 2 2 3 284)))

private theorem treeR3_76_c38_ok :
    checkRungR3Tree76 76 132 56 60 1 21 treeR3_76_c38 = true := by
  decide +kernel

private def treeR3_76_c39 : RungNoAncTree :=
  (.splitB 104 (.leaf 2 2 3 282) (.splitB 118 (.leaf 2 2 3 287) (.splitJ 62 (.leaf 2 2 3 289) (.splitT 11 (.leaf 2 2 4 273) (.splitB 125 (.leaf 2 2 4 273) (.leaf 2 2 4 275))))))

private theorem treeR3_76_c39_ok :
    checkRungR3Tree76 76 132 61 64 1 21 treeR3_76_c39 = true := by
  decide +kernel

private def treeR3_76_n40 : RungNoAncTree :=
  .splitJ 60 treeR3_76_c38 treeR3_76_c39

private theorem treeR3_76_n40_ok :
    checkRungR3Tree76 76 132 56 64 1 21 treeR3_76_n40 = true := by
  unfold checkRungR3Tree76 treeR3_76_n40; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 132 (580 - 7 * 56) = 132 by rfl,
      show min 64 ((580 - max 76 1) / 7) = 64 by rfl, show min 21 (64 / 3) = 21 by rfl,
      show max 76 (max 1 ((56 - 21 + 1) / 2)) = 76 by rfl]
  rw [treeR3_76_c38_ok, treeR3_76_c39_ok]; rfl

private def treeR3_76_n41 : RungNoAncTree :=
  .splitB 75 treeR3_76_c37 treeR3_76_n40

private theorem treeR3_76_n41_ok :
    checkRungR3Tree76 13 132 56 64 1 21 treeR3_76_n41 = true := by
  unfold checkRungR3Tree76 treeR3_76_n41; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 132 (580 - 7 * 56) = 132 by rfl,
      show min 64 ((580 - max 13 1) / 7) = 64 by rfl, show min 21 (64 / 3) = 21 by rfl,
      show max 13 (max 1 ((56 - 21 + 1) / 2)) = 18 by rfl]
  rw [treeR3_76_c37_ok, treeR3_76_n40_ok]; rfl

private def treeR3_76_n42 : RungNoAncTree :=
  .splitJ 55 treeR3_76_c36 treeR3_76_n41

private theorem treeR3_76_n42_ok :
    checkRungR3Tree76 13 132 47 64 1 21 treeR3_76_n42 = true := by
  unfold checkRungR3Tree76 treeR3_76_n42; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 132 (580 - 7 * 47) = 132 by rfl,
      show min 64 ((580 - max 13 1) / 7) = 64 by rfl, show min 21 (64 / 3) = 21 by rfl,
      show max 13 (max 1 ((47 - 21 + 1) / 2)) = 13 by rfl]
  rw [treeR3_76_c36_ok, treeR3_76_n41_ok]; rfl

private def treeR3_76_c43 : RungNoAncTree :=
  (.splitJ 51 (.leaf 2 2 3 275) (.splitB 147 (.leaf 2 2 3 282) (.leaf 2 2 3 286)))

private theorem treeR3_76_c43_ok :
    checkRungR3Tree76 133 162 47 55 1 18 treeR3_76_c43 = true := by
  decide +kernel

private def treeR3_76_c44 : RungNoAncTree :=
  (.splitB 177 (.leaf 2 2 3 286) (.splitJ 49 (.leaf 2 2 3 290) (.leaf 2 2 4 275)))

private theorem treeR3_76_c44_ok :
    checkRungR3Tree76 163 192 47 51 1 18 treeR3_76_c44 = true := by
  decide +kernel

private def treeR3_76_c45 : RungNoAncTree :=
  (.splitJ 53 (.leaf 2 2 3 290) (.leaf 2 2 3 292))

private theorem treeR3_76_c45_ok :
    checkRungR3Tree76 163 177 52 55 1 18 treeR3_76_c45 = true := by
  decide +kernel

private def treeR3_76_c46 : RungNoAncTree :=
  (.splitJ 53 (.leaf 2 2 4 277) (.splitT 9 (.leaf 2 2 4 280) (.splitB 185 (.leaf 2 2 4 280) (.splitT 14 (.leaf 2 2 4 283) (.splitJ 54 (.leaf 2 2 4 283) (.leaf 2 2 4 284))))))

private theorem treeR3_76_c46_ok :
    checkRungR3Tree76 178 192 52 55 1 18 treeR3_76_c46 = true := by
  decide +kernel

private def treeR3_76_n47 : RungNoAncTree :=
  .splitB 177 treeR3_76_c45 treeR3_76_c46

private theorem treeR3_76_n47_ok :
    checkRungR3Tree76 163 192 52 55 1 18 treeR3_76_n47 = true := by
  unfold checkRungR3Tree76 treeR3_76_n47; dsimp only
  rw [show max 52 (3 * 1) = 52 by rfl, show min 192 (580 - 7 * 52) = 192 by rfl,
      show min 55 ((580 - max 163 1) / 7) = 55 by rfl, show min 18 (55 / 3) = 18 by rfl,
      show max 163 (max 1 ((52 - 18 + 1) / 2)) = 163 by rfl]
  rw [treeR3_76_c45_ok, treeR3_76_c46_ok]; rfl

private def treeR3_76_n48 : RungNoAncTree :=
  .splitJ 51 treeR3_76_c44 treeR3_76_n47

private theorem treeR3_76_n48_ok :
    checkRungR3Tree76 163 192 47 55 1 18 treeR3_76_n48 = true := by
  unfold checkRungR3Tree76 treeR3_76_n48; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 192 (580 - 7 * 47) = 192 by rfl,
      show min 55 ((580 - max 163 1) / 7) = 55 by rfl, show min 18 (55 / 3) = 18 by rfl,
      show max 163 (max 1 ((47 - 18 + 1) / 2)) = 163 by rfl]
  rw [treeR3_76_c44_ok, treeR3_76_n47_ok]; rfl

private def treeR3_76_n49 : RungNoAncTree :=
  .splitB 162 treeR3_76_c43 treeR3_76_n48

private theorem treeR3_76_n49_ok :
    checkRungR3Tree76 133 192 47 55 1 21 treeR3_76_n49 = true := by
  unfold checkRungR3Tree76 treeR3_76_n49; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 192 (580 - 7 * 47) = 192 by rfl,
      show min 55 ((580 - max 133 1) / 7) = 55 by rfl, show min 21 (55 / 3) = 18 by rfl,
      show max 133 (max 1 ((47 - 18 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_c43_ok, treeR3_76_n48_ok]; rfl

private def treeR3_76_c50 : RungNoAncTree :=
  (.splitJ 57 (.leaf 2 2 3 287) (.leaf 2 2 3 289))

private theorem treeR3_76_c50_ok :
    checkRungR3Tree76 133 146 56 59 1 19 treeR3_76_c50 = true := by
  decide +kernel

private def treeR3_76_c51 : RungNoAncTree :=
  (.splitJ 57 (.leaf 2 2 3 290) (.splitT 10 (.leaf 2 2 4 273) (.splitB 153 (.leaf 2 2 4 273) (.splitT 15 (.leaf 2 2 4 276) (.splitJ 58 (.leaf 2 2 4 276) (.leaf 2 2 4 277))))))

private theorem treeR3_76_c51_ok :
    checkRungR3Tree76 147 160 56 59 1 19 treeR3_76_c51 = true := by
  decide +kernel

private def treeR3_76_n52 : RungNoAncTree :=
  .splitB 146 treeR3_76_c50 treeR3_76_c51

private theorem treeR3_76_n52_ok :
    checkRungR3Tree76 133 160 56 59 1 21 treeR3_76_n52 = true := by
  unfold checkRungR3Tree76 treeR3_76_n52; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 160 (580 - 7 * 56) = 160 by rfl,
      show min 59 ((580 - max 133 1) / 7) = 59 by rfl, show min 21 (59 / 3) = 19 by rfl,
      show max 133 (max 1 ((56 - 19 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_c50_ok, treeR3_76_c51_ok]; rfl

private def treeR3_76_c53 : RungNoAncTree :=
  (.splitT 10 (.leaf 2 2 4 272) (.splitB 139 (.leaf 2 2 3 291) (.leaf 2 2 4 274)))

private theorem treeR3_76_c53_ok :
    checkRungR3Tree76 133 146 60 61 1 21 treeR3_76_c53 = true := by
  decide +kernel

private def treeR3_76_c54 : RungNoAncTree :=
  (.splitT 11 (.splitB 139 (.leaf 2 2 4 276) (.leaf 2 2 4 278)) (.splitB 139 (.splitT 16 (.leaf 2 2 4 276) (.splitJ 62 (.leaf 2 2 4 276) (.leaf 2 2 4 277))) (.leaf 2 2 4 278)))

private theorem treeR3_76_c54_ok :
    checkRungR3Tree76 133 146 62 63 1 21 treeR3_76_c54 = true := by
  decide +kernel

private def treeR3_76_n55 : RungNoAncTree :=
  .splitJ 61 treeR3_76_c53 treeR3_76_c54

private theorem treeR3_76_n55_ok :
    checkRungR3Tree76 133 146 60 63 1 21 treeR3_76_n55 = true := by
  unfold checkRungR3Tree76 treeR3_76_n55; dsimp only
  rw [show max 60 (3 * 1) = 60 by rfl, show min 146 (580 - 7 * 60) = 146 by rfl,
      show min 63 ((580 - max 133 1) / 7) = 63 by rfl, show min 21 (63 / 3) = 21 by rfl,
      show max 133 (max 1 ((60 - 21 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_c53_ok, treeR3_76_c54_ok]; rfl

private def treeR3_76_c56 : RungNoAncTree :=
  (.splitB 153 (.leaf 2 2 4 277) (.leaf 2 2 4 279))

private theorem treeR3_76_c56_ok :
    checkRungR3Tree76 147 160 60 61 1 10 treeR3_76_c56 = true := by
  decide +kernel

private def treeR3_76_c57 : RungNoAncTree :=
  (.splitT 15 (.splitJ 60 (.leaf 2 2 4 277) (.leaf 2 2 4 278)) (.splitJ 60 (.leaf 2 2 4 277) (.leaf 2 2 4 278)))

private theorem treeR3_76_c57_ok :
    checkRungR3Tree76 147 153 60 61 11 20 treeR3_76_c57 = true := by
  decide +kernel

private def treeR3_76_c58 : RungNoAncTree :=
  (.splitT 15 (.leaf 2 2 4 279) (.splitB 157 (.leaf 2 2 4 279) (.leaf 2 2 4 280)))

private theorem treeR3_76_c58_ok :
    checkRungR3Tree76 154 160 60 61 11 20 treeR3_76_c58 = true := by
  decide +kernel

private def treeR3_76_n59 : RungNoAncTree :=
  .splitB 153 treeR3_76_c57 treeR3_76_c58

private theorem treeR3_76_n59_ok :
    checkRungR3Tree76 147 160 60 61 11 20 treeR3_76_n59 = true := by
  unfold checkRungR3Tree76 treeR3_76_n59; dsimp only
  rw [show max 60 (3 * 11) = 60 by rfl, show min 160 (580 - 7 * 60) = 160 by rfl,
      show min 61 ((580 - max 147 1) / 7) = 61 by rfl, show min 20 (61 / 3) = 20 by rfl,
      show max 147 (max 1 ((60 - 20 + 1) / 2)) = 147 by rfl]
  rw [treeR3_76_c57_ok, treeR3_76_c58_ok]; rfl

private def treeR3_76_n60 : RungNoAncTree :=
  .splitT 10 treeR3_76_c56 treeR3_76_n59

private theorem treeR3_76_n60_ok :
    checkRungR3Tree76 147 160 60 63 1 21 treeR3_76_n60 = true := by
  unfold checkRungR3Tree76 treeR3_76_n60; dsimp only
  rw [show max 60 (3 * 1) = 60 by rfl, show min 160 (580 - 7 * 60) = 160 by rfl,
      show min 63 ((580 - max 147 1) / 7) = 61 by rfl, show min 21 (61 / 3) = 20 by rfl,
      show max 147 (max 1 ((60 - 20 + 1) / 2)) = 147 by rfl]
  rw [treeR3_76_c56_ok, treeR3_76_n59_ok]; rfl

private def treeR3_76_n61 : RungNoAncTree :=
  .splitB 146 treeR3_76_n55 treeR3_76_n60

private theorem treeR3_76_n61_ok :
    checkRungR3Tree76 133 160 60 63 1 21 treeR3_76_n61 = true := by
  unfold checkRungR3Tree76 treeR3_76_n61; dsimp only
  rw [show max 60 (3 * 1) = 60 by rfl, show min 160 (580 - 7 * 60) = 160 by rfl,
      show min 63 ((580 - max 133 1) / 7) = 63 by rfl, show min 21 (63 / 3) = 21 by rfl,
      show max 133 (max 1 ((60 - 21 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_n55_ok, treeR3_76_n60_ok]; rfl

private def treeR3_76_n62 : RungNoAncTree :=
  .splitJ 59 treeR3_76_n52 treeR3_76_n61

private theorem treeR3_76_n62_ok :
    checkRungR3Tree76 133 160 56 63 1 21 treeR3_76_n62 = true := by
  unfold checkRungR3Tree76 treeR3_76_n62; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 160 (580 - 7 * 56) = 160 by rfl,
      show min 63 ((580 - max 133 1) / 7) = 63 by rfl, show min 21 (63 / 3) = 21 by rfl,
      show max 133 (max 1 ((56 - 21 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_n52_ok, treeR3_76_n61_ok]; rfl

private def treeR3_76_c63 : RungNoAncTree :=
  (.splitT 10 (.leaf 2 2 4 276) (.splitB 167 (.leaf 2 2 4 276) (.splitT 15 (.leaf 2 2 4 278) (.splitJ 56 (.leaf 2 2 4 278) (.leaf 2 2 4 280)))))

private theorem treeR3_76_c63_ok :
    checkRungR3Tree76 161 174 56 57 1 19 treeR3_76_c63 = true := by
  decide +kernel

private def treeR3_76_c64 : RungNoAncTree :=
  (.splitB 167 (.leaf 2 2 4 279) (.leaf 2 2 4 281))

private theorem treeR3_76_c64_ok :
    checkRungR3Tree76 161 174 58 59 1 10 treeR3_76_c64 = true := by
  decide +kernel

private def treeR3_76_c65 : RungNoAncTree :=
  (.splitT 15 (.splitJ 58 (.leaf 2 2 4 279) (.leaf 2 2 4 280)) (.splitJ 58 (.leaf 2 2 4 279) (.splitB 164 (.leaf 2 2 4 280) (.leaf 2 2 4 281))))

private theorem treeR3_76_c65_ok :
    checkRungR3Tree76 161 167 58 59 11 19 treeR3_76_c65 = true := by
  decide +kernel

private def treeR3_76_c66 : RungNoAncTree :=
  (.splitT 15 (.leaf 2 2 4 281) (.splitB 171 (.leaf 2 2 4 281) (.leaf 2 2 4 282)))

private theorem treeR3_76_c66_ok :
    checkRungR3Tree76 168 174 58 59 11 19 treeR3_76_c66 = true := by
  decide +kernel

private def treeR3_76_n67 : RungNoAncTree :=
  .splitB 167 treeR3_76_c65 treeR3_76_c66

private theorem treeR3_76_n67_ok :
    checkRungR3Tree76 161 174 58 59 11 19 treeR3_76_n67 = true := by
  unfold checkRungR3Tree76 treeR3_76_n67; dsimp only
  rw [show max 58 (3 * 11) = 58 by rfl, show min 174 (580 - 7 * 58) = 174 by rfl,
      show min 59 ((580 - max 161 1) / 7) = 59 by rfl, show min 19 (59 / 3) = 19 by rfl,
      show max 161 (max 1 ((58 - 19 + 1) / 2)) = 161 by rfl]
  rw [treeR3_76_c65_ok, treeR3_76_c66_ok]; rfl

private def treeR3_76_n68 : RungNoAncTree :=
  .splitT 10 treeR3_76_c64 treeR3_76_n67

private theorem treeR3_76_n68_ok :
    checkRungR3Tree76 161 174 58 59 1 19 treeR3_76_n68 = true := by
  unfold checkRungR3Tree76 treeR3_76_n68; dsimp only
  rw [show max 58 (3 * 1) = 58 by rfl, show min 174 (580 - 7 * 58) = 174 by rfl,
      show min 59 ((580 - max 161 1) / 7) = 59 by rfl, show min 19 (59 / 3) = 19 by rfl,
      show max 161 (max 1 ((58 - 19 + 1) / 2)) = 161 by rfl]
  rw [treeR3_76_c64_ok, treeR3_76_n67_ok]; rfl

private def treeR3_76_n69 : RungNoAncTree :=
  .splitJ 57 treeR3_76_c63 treeR3_76_n68

private theorem treeR3_76_n69_ok :
    checkRungR3Tree76 161 174 56 59 1 19 treeR3_76_n69 = true := by
  unfold checkRungR3Tree76 treeR3_76_n69; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 174 (580 - 7 * 56) = 174 by rfl,
      show min 59 ((580 - max 161 1) / 7) = 59 by rfl, show min 19 (59 / 3) = 19 by rfl,
      show max 161 (max 1 ((56 - 19 + 1) / 2)) = 161 by rfl]
  rw [treeR3_76_c63_ok, treeR3_76_n68_ok]; rfl

private def treeR3_76_c70 : RungNoAncTree :=
  (.splitB 181 (.leaf 2 2 4 281) (.leaf 2 2 4 284))

private theorem treeR3_76_c70_ok :
    checkRungR3Tree76 175 188 56 57 1 10 treeR3_76_c70 = true := by
  decide +kernel

private def treeR3_76_c71 : RungNoAncTree :=
  (.splitB 181 (.splitT 15 (.splitJ 56 (.leaf 2 2 4 281) (.leaf 2 2 4 282)) (.splitJ 56 (.leaf 2 2 4 281) (.splitB 178 (.leaf 2 2 4 282) (.leaf 2 2 4 284)))) (.leaf 2 2 4 284))

private theorem treeR3_76_c71_ok :
    checkRungR3Tree76 175 188 56 57 11 19 treeR3_76_c71 = true := by
  decide +kernel

private def treeR3_76_n72 : RungNoAncTree :=
  .splitT 10 treeR3_76_c70 treeR3_76_c71

private theorem treeR3_76_n72_ok :
    checkRungR3Tree76 175 188 56 59 1 19 treeR3_76_n72 = true := by
  unfold checkRungR3Tree76 treeR3_76_n72; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 188 (580 - 7 * 56) = 188 by rfl,
      show min 59 ((580 - max 175 1) / 7) = 57 by rfl, show min 19 (57 / 3) = 19 by rfl,
      show max 175 (max 1 ((56 - 19 + 1) / 2)) = 175 by rfl]
  rw [treeR3_76_c70_ok, treeR3_76_c71_ok]; rfl

private def treeR3_76_n73 : RungNoAncTree :=
  .splitB 174 treeR3_76_n69 treeR3_76_n72

private theorem treeR3_76_n73_ok :
    checkRungR3Tree76 161 188 56 63 1 21 treeR3_76_n73 = true := by
  unfold checkRungR3Tree76 treeR3_76_n73; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 188 (580 - 7 * 56) = 188 by rfl,
      show min 63 ((580 - max 161 1) / 7) = 59 by rfl, show min 21 (59 / 3) = 19 by rfl,
      show max 161 (max 1 ((56 - 19 + 1) / 2)) = 161 by rfl]
  rw [treeR3_76_n69_ok, treeR3_76_n72_ok]; rfl

private def treeR3_76_n74 : RungNoAncTree :=
  .splitB 160 treeR3_76_n62 treeR3_76_n73

private theorem treeR3_76_n74_ok :
    checkRungR3Tree76 133 192 56 63 1 21 treeR3_76_n74 = true := by
  unfold checkRungR3Tree76 treeR3_76_n74; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 192 (580 - 7 * 56) = 188 by rfl,
      show min 63 ((580 - max 133 1) / 7) = 63 by rfl, show min 21 (63 / 3) = 21 by rfl,
      show max 133 (max 1 ((56 - 21 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_n62_ok, treeR3_76_n73_ok]; rfl

private def treeR3_76_n75 : RungNoAncTree :=
  .splitJ 55 treeR3_76_n49 treeR3_76_n74

private theorem treeR3_76_n75_ok :
    checkRungR3Tree76 133 192 47 63 1 21 treeR3_76_n75 = true := by
  unfold checkRungR3Tree76 treeR3_76_n75; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 192 (580 - 7 * 47) = 192 by rfl,
      show min 63 ((580 - max 133 1) / 7) = 63 by rfl, show min 21 (63 / 3) = 21 by rfl,
      show max 133 (max 1 ((47 - 21 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_n49_ok, treeR3_76_n74_ok]; rfl

private def treeR3_76_c76 : RungNoAncTree :=
  (.splitB 207 (.splitJ 49 (.leaf 2 2 4 278) (.leaf 2 2 4 281)) (.splitJ 49 (.leaf 2 2 4 285) (.leaf 2 2 4 287)))

private theorem treeR3_76_c76_ok :
    checkRungR3Tree76 193 222 47 51 1 18 treeR3_76_c76 = true := by
  decide +kernel

private def treeR3_76_c77 : RungNoAncTree :=
  (.splitJ 53 (.leaf 2 2 4 284) (.splitT 9 (.leaf 2 2 4 285) (.splitB 197 (.splitT 14 (.leaf 2 2 4 285) (.splitJ 54 (.leaf 2 2 4 285) (.leaf 2 2 4 286))) (.leaf 2 2 4 287))))

private theorem treeR3_76_c77_ok :
    checkRungR3Tree76 193 204 52 55 1 18 treeR3_76_c77 = true := by
  decide +kernel

private def treeR3_76_c78 : RungNoAncTree :=
  (.splitT 9 (.leaf 2 2 4 288) (.splitB 210 (.leaf 2 2 4 288) (.leaf 2 2 4 290)))

private theorem treeR3_76_c78_ok :
    checkRungR3Tree76 205 216 52 55 1 18 treeR3_76_c78 = true := by
  decide +kernel

private def treeR3_76_n79 : RungNoAncTree :=
  .splitB 204 treeR3_76_c77 treeR3_76_c78

private theorem treeR3_76_n79_ok :
    checkRungR3Tree76 193 222 52 55 1 18 treeR3_76_n79 = true := by
  unfold checkRungR3Tree76 treeR3_76_n79; dsimp only
  rw [show max 52 (3 * 1) = 52 by rfl, show min 222 (580 - 7 * 52) = 216 by rfl,
      show min 55 ((580 - max 193 1) / 7) = 55 by rfl, show min 18 (55 / 3) = 18 by rfl,
      show max 193 (max 1 ((52 - 18 + 1) / 2)) = 193 by rfl]
  rw [treeR3_76_c77_ok, treeR3_76_c78_ok]; rfl

private def treeR3_76_n80 : RungNoAncTree :=
  .splitJ 51 treeR3_76_c76 treeR3_76_n79

private theorem treeR3_76_n80_ok :
    checkRungR3Tree76 193 222 47 55 1 18 treeR3_76_n80 = true := by
  unfold checkRungR3Tree76 treeR3_76_n80; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 222 (580 - 7 * 47) = 222 by rfl,
      show min 55 ((580 - max 193 1) / 7) = 55 by rfl, show min 18 (55 / 3) = 18 by rfl,
      show max 193 (max 1 ((47 - 18 + 1) / 2)) = 193 by rfl]
  rw [treeR3_76_c76_ok, treeR3_76_n79_ok]; rfl

private def treeR3_76_c81 : RungNoAncTree :=
  (.splitJ 49 (.splitB 237 (.leaf 2 2 4 290) (.leaf 2 2 4 295)) (.leaf 2 2 4 292))

private theorem treeR3_76_c81_ok :
    checkRungR3Tree76 223 251 47 55 1 18 treeR3_76_c81 = true := by
  decide +kernel

private def treeR3_76_n82 : RungNoAncTree :=
  .splitB 222 treeR3_76_n80 treeR3_76_c81

private theorem treeR3_76_n82_ok :
    checkRungR3Tree76 193 251 47 63 1 21 treeR3_76_n82 = true := by
  unfold checkRungR3Tree76 treeR3_76_n82; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 251 (580 - 7 * 47) = 251 by rfl,
      show min 63 ((580 - max 193 1) / 7) = 55 by rfl, show min 21 (55 / 3) = 18 by rfl,
      show max 193 (max 1 ((47 - 18 + 1) / 2)) = 193 by rfl]
  rw [treeR3_76_n80_ok, treeR3_76_c81_ok]; rfl

private def treeR3_76_n83 : RungNoAncTree :=
  .splitB 192 treeR3_76_n75 treeR3_76_n82

private theorem treeR3_76_n83_ok :
    checkRungR3Tree76 133 251 47 64 1 21 treeR3_76_n83 = true := by
  unfold checkRungR3Tree76 treeR3_76_n83; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 251 (580 - 7 * 47) = 251 by rfl,
      show min 64 ((580 - max 133 1) / 7) = 63 by rfl, show min 21 (63 / 3) = 21 by rfl,
      show max 133 (max 1 ((47 - 21 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_n75_ok, treeR3_76_n82_ok]; rfl

private def treeR3_76_n84 : RungNoAncTree :=
  .splitB 132 treeR3_76_n42 treeR3_76_n83

private theorem treeR3_76_n84_ok :
    checkRungR3Tree76 10 251 47 64 1 27 treeR3_76_n84 = true := by
  unfold checkRungR3Tree76 treeR3_76_n84; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 251 (580 - 7 * 47) = 251 by rfl,
      show min 64 ((580 - max 10 1) / 7) = 64 by rfl, show min 27 (64 / 3) = 21 by rfl,
      show max 10 (max 1 ((47 - 21 + 1) / 2)) = 13 by rfl]
  rw [treeR3_76_n42_ok, treeR3_76_n83_ok]; rfl

private def treeR3_76_c85 : RungNoAncTree :=
  (.splitJ 69 (.leaf 2 2 3 279) (.leaf 2 2 3 286))

private theorem treeR3_76_c85_ok :
    checkRungR3Tree76 21 73 65 73 1 24 treeR3_76_c85 = true := by
  decide +kernel

private def treeR3_76_c86 : RungNoAncTree :=
  (.splitJ 68 (.leaf 2 2 3 287) (.splitT 12 (.leaf 2 2 4 273) (.splitB 85 (.leaf 2 2 3 291) (.leaf 2 2 4 276))))

private theorem treeR3_76_c86_ok :
    checkRungR3Tree76 74 99 65 72 1 24 treeR3_76_c86 = true := by
  decide +kernel

private def treeR3_76_c87 : RungNoAncTree :=
  (.splitB 112 (.splitT 11 (.leaf 2 2 3 291) (.splitJ 66 (.leaf 2 2 3 291) (.leaf 2 2 4 275))) (.splitT 11 (.leaf 2 2 4 275) (.splitB 119 (.leaf 2 2 4 275) (.leaf 2 2 4 277))))

private theorem treeR3_76_c87_ok :
    checkRungR3Tree76 100 125 65 72 1 24 treeR3_76_c87 = true := by
  decide +kernel

private def treeR3_76_n88 : RungNoAncTree :=
  .splitB 99 treeR3_76_c86 treeR3_76_c87

private theorem treeR3_76_n88_ok :
    checkRungR3Tree76 74 125 65 73 1 24 treeR3_76_n88 = true := by
  unfold checkRungR3Tree76 treeR3_76_n88; dsimp only
  rw [show max 65 (3 * 1) = 65 by rfl, show min 125 (580 - 7 * 65) = 125 by rfl,
      show min 73 ((580 - max 74 1) / 7) = 72 by rfl, show min 24 (72 / 3) = 24 by rfl,
      show max 74 (max 1 ((65 - 24 + 1) / 2)) = 74 by rfl]
  rw [treeR3_76_c86_ok, treeR3_76_c87_ok]; rfl

private def treeR3_76_n89 : RungNoAncTree :=
  .splitB 73 treeR3_76_c85 treeR3_76_n88

private theorem treeR3_76_n89_ok :
    checkRungR3Tree76 19 125 65 73 1 27 treeR3_76_n89 = true := by
  unfold checkRungR3Tree76 treeR3_76_n89; dsimp only
  rw [show max 65 (3 * 1) = 65 by rfl, show min 125 (580 - 7 * 65) = 125 by rfl,
      show min 73 ((580 - max 19 1) / 7) = 73 by rfl, show min 27 (73 / 3) = 24 by rfl,
      show max 19 (max 1 ((65 - 24 + 1) / 2)) = 21 by rfl]
  rw [treeR3_76_c85_ok, treeR3_76_n88_ok]; rfl

private def treeR3_76_c90 : RungNoAncTree :=
  (.splitJ 77 (.leaf 2 2 3 291) (.leaf 2 2 4 280))

private theorem treeR3_76_c90_ok :
    checkRungR3Tree76 19 125 74 81 1 27 treeR3_76_c90 = true := by
  decide +kernel

private def treeR3_76_n91 : RungNoAncTree :=
  .splitJ 73 treeR3_76_n89 treeR3_76_c90

private theorem treeR3_76_n91_ok :
    checkRungR3Tree76 10 251 65 82 1 27 treeR3_76_n91 = true := by
  unfold checkRungR3Tree76 treeR3_76_n91; dsimp only
  rw [show max 65 (3 * 1) = 65 by rfl, show min 251 (580 - 7 * 65) = 125 by rfl,
      show min 82 ((580 - max 10 1) / 7) = 81 by rfl, show min 27 (81 / 3) = 27 by rfl,
      show max 10 (max 1 ((65 - 27 + 1) / 2)) = 19 by rfl]
  rw [treeR3_76_n89_ok, treeR3_76_c90_ok]; rfl

private def treeR3_76_n92 : RungNoAncTree :=
  .splitJ 64 treeR3_76_n84 treeR3_76_n91

private theorem treeR3_76_n92_ok :
    checkRungR3Tree76 1 252 47 82 1 27 treeR3_76_n92 = true := by
  unfold checkRungR3Tree76 treeR3_76_n92; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 252 (580 - 7 * 47) = 251 by rfl,
      show min 82 ((580 - max 1 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 1 (max 1 ((47 - 27 + 1) / 2)) = 10 by rfl]
  rw [treeR3_76_n84_ok, treeR3_76_n91_ok]; rfl

private def treeR3_76_n93 : RungNoAncTree :=
  .splitJ 46 treeR3_76_n35 treeR3_76_n92

private theorem treeR3_76_n93_ok :
    checkRungR3Tree76 1 252 11 82 1 27 treeR3_76_n93 = true := by
  unfold checkRungR3Tree76 treeR3_76_n93; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 252 (580 - 7 * 11) = 252 by rfl,
      show min 82 ((580 - max 1 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 1 (max 1 ((11 - 27 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n35_ok, treeR3_76_n92_ok]; rfl

private def treeR3_76_c94 : RungNoAncTree :=
  (.splitB 315 (.leaf 2 2 3 295) (.leaf 2 2 4 304))

private theorem treeR3_76_c94_ok :
    checkRungR3Tree76 253 378 11 28 1 15 treeR3_76_c94 = true := by
  decide +kernel

private def treeR3_76_c95 : RungNoAncTree :=
  (.splitJ 37 (.splitB 284 (.leaf 2 2 4 291) (.leaf 2 2 4 301)) (.splitB 283 (.splitJ 42 (.leaf 2 2 4 296) (.splitB 266 (.leaf 2 2 4 298) (.leaf 2 2 4 301))) (.leaf 2 2 4 304)))

private theorem treeR3_76_c95_ok :
    checkRungR3Tree76 253 315 29 46 1 15 treeR3_76_c95 = true := by
  decide +kernel

private def treeR3_76_c96 : RungNoAncTree :=
  (.splitB 346 (.leaf 2 2 4 308) (.leaf 2 2 5 306))

private theorem treeR3_76_c96_ok :
    checkRungR3Tree76 316 377 29 46 1 15 treeR3_76_c96 = true := by
  decide +kernel

private def treeR3_76_n97 : RungNoAncTree :=
  .splitB 315 treeR3_76_c95 treeR3_76_c96

private theorem treeR3_76_n97_ok :
    checkRungR3Tree76 253 378 29 46 1 15 treeR3_76_n97 = true := by
  unfold checkRungR3Tree76 treeR3_76_n97; dsimp only
  rw [show max 29 (3 * 1) = 29 by rfl, show min 378 (580 - 7 * 29) = 377 by rfl,
      show min 46 ((580 - max 253 1) / 7) = 46 by rfl, show min 15 (46 / 3) = 15 by rfl,
      show max 253 (max 1 ((29 - 15 + 1) / 2)) = 253 by rfl]
  rw [treeR3_76_c95_ok, treeR3_76_c96_ok]; rfl

private def treeR3_76_n98 : RungNoAncTree :=
  .splitJ 28 treeR3_76_c94 treeR3_76_n97

private theorem treeR3_76_n98_ok :
    checkRungR3Tree76 253 378 11 46 1 15 treeR3_76_n98 = true := by
  unfold checkRungR3Tree76 treeR3_76_n98; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 378 (580 - 7 * 11) = 378 by rfl,
      show min 46 ((580 - max 253 1) / 7) = 46 by rfl, show min 15 (46 / 3) = 15 by rfl,
      show max 253 (max 1 ((11 - 15 + 1) / 2)) = 253 by rfl]
  rw [treeR3_76_c94_ok, treeR3_76_n97_ok]; rfl

private def treeR3_76_c99 : RungNoAncTree :=
  (.splitB 441 (.leaf 2 2 5 310) (.leaf 2 2 6 314))

private theorem treeR3_76_c99_ok :
    checkRungR3Tree76 379 503 11 46 1 15 treeR3_76_c99 = true := by
  decide +kernel

private def treeR3_76_n100 : RungNoAncTree :=
  .splitB 378 treeR3_76_n98 treeR3_76_c99

private theorem treeR3_76_n100_ok :
    checkRungR3Tree76 253 503 11 82 1 27 treeR3_76_n100 = true := by
  unfold checkRungR3Tree76 treeR3_76_n100; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 503 (580 - 7 * 11) = 503 by rfl,
      show min 82 ((580 - max 253 1) / 7) = 46 by rfl, show min 27 (46 / 3) = 15 by rfl,
      show max 253 (max 1 ((11 - 15 + 1) / 2)) = 253 by rfl]
  rw [treeR3_76_n98_ok, treeR3_76_c99_ok]; rfl

private def treeR3_76_n101 : RungNoAncTree :=
  .splitB 252 treeR3_76_n93 treeR3_76_n100

private theorem treeR3_76_n101_ok :
    checkRungR3Tree76 1 559 11 82 1 27 treeR3_76_n101 = true := by
  unfold checkRungR3Tree76 treeR3_76_n101; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 559 (580 - 7 * 11) = 503 by rfl,
      show min 82 ((580 - max 1 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 1 (max 1 ((11 - 27 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n93_ok, treeR3_76_n100_ok]; rfl

private def treeR3_76_n102 : RungNoAncTree :=
  .splitJ 10 treeR3_76_n18 treeR3_76_n101

private theorem treeR3_76_n102_ok :
    checkRungR3Tree76 1 580 3 82 1 27 treeR3_76_n102 = true := by
  unfold checkRungR3Tree76 treeR3_76_n102; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 580 (580 - 7 * 3) = 559 by rfl,
      show min 82 ((580 - max 1 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 1 (max 1 ((3 - 27 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n18_ok, treeR3_76_n101_ok]; rfl

def treeR3_zeroAnc_76 : RungNoAncTree := treeR3_76_n102

theorem treeR3_zeroAnc_76_ok :
    checkRungR3Tree76 1 580 3 82 1 27 treeR3_zeroAnc_76 = true :=
  treeR3_76_n102_ok

/-! ### `row3R3_tile_76` (`W ≤ 580`, `1,180 B/W17`) -/

private theorem r3_76_leaf_1 : row3R3Cost 71 12 ≤ 1180000000000 * 15 := by decide +kernel
private theorem r3_76_leaf_2 : row3R3Cost 71 22 ≤ 1180000000000 * 98 := by decide +kernel
private theorem r3_76_leaf_3 : row3R3Cost 142 22 ≤ 1180000000000 * 86 := by decide +kernel
private theorem r3_76_leaf_4 : row3R3Cost 142 32 ≤ 1180000000000 * 173 := by decide +kernel
private theorem r3_76_leaf_5 : row3R3Cost 142 42 ≤ 1180000000000 * 248 := by decide +kernel
private theorem r3_76_leaf_6 : row3R3Cost 283 22 ≤ 1180000000000 * 157 := by decide +kernel
private theorem r3_76_leaf_7 : row3R3Cost 213 32 ≤ 1180000000000 * 304 := by decide +kernel
private theorem r3_76_leaf_8 : row3R3Cost 213 42 ≤ 1180000000000 * 374 := by decide +kernel
private theorem r3_76_leaf_9 : row3R3Cost 283 32 ≤ 1180000000000 * 375 := by decide +kernel
private theorem r3_76_leaf_10 : row3R3Cost 248 42 ≤ 1180000000000 * 445 := by decide +kernel
private theorem r3_76_leaf_11 : row3R3Cost 283 42 ≤ 1180000000000 * 480 := by decide +kernel
private theorem r3_76_leaf_12 : row3R3Cost 86 61 ≤ 1180000000000 * 323 := by decide +kernel
private theorem r3_76_leaf_13 : row3R3Cost 118 52 ≤ 1180000000000 * 388 := by decide +kernel
private theorem r3_76_leaf_14 : row3R3Cost 150 52 ≤ 1180000000000 * 420 := by decide +kernel
private theorem r3_76_leaf_15 : row3R3Cost 118 61 ≤ 1180000000000 * 458 := by decide +kernel
private theorem r3_76_leaf_16 : row3R3Cost 150 57 ≤ 1180000000000 * 490 := by decide +kernel
private theorem r3_76_leaf_17 : row3R3Cost 134 61 ≤ 1180000000000 * 525 := by decide +kernel
private theorem r3_76_leaf_18 : row3R3Cost 150 61 ≤ 1180000000000 * 541 := by decide +kernel
private theorem r3_76_leaf_19 : row3R3Cost 88 70 ≤ 1180000000000 * 465 := by decide +kernel
private theorem r3_76_leaf_20 : row3R3Cost 83 77 ≤ 1180000000000 * 533 := by decide +kernel
private theorem r3_76_leaf_21 : row3R3Cost 117 66 ≤ 1180000000000 * 523 := by decide +kernel
private theorem r3_76_leaf_22 : row3R3Cost 111 70 ≤ 1180000000000 * 558 := by decide +kernel
private theorem r3_76_leaf_23 : row3R3Cost 132 64 ≤ 1180000000000 * 552 := by decide +kernel
private theorem r3_76_leaf_24 : row3R3Cost 125 66 ≤ 1180000000000 * 573 := by decide +kernel
private theorem r3_76_leaf_25 : row3R3Cost 146 63 ≤ 1180000000000 * 567 := by decide +kernel
private theorem r3_76_leaf_26 : row3R3Cost 183 47 ≤ 1180000000000 * 452 := by decide +kernel
private theorem r3_76_leaf_27 : row3R3Cost 183 52 ≤ 1180000000000 * 487 := by decide +kernel
private theorem r3_76_leaf_28 : row3R3Cost 215 47 ≤ 1180000000000 * 485 := by decide +kernel
private theorem r3_76_leaf_29 : row3R3Cost 199 52 ≤ 1180000000000 * 520 := by decide +kernel
private theorem r3_76_leaf_30 : row3R3Cost 215 50 ≤ 1180000000000 * 536 := by decide +kernel
private theorem r3_76_leaf_31 : row3R3Cost 215 52 ≤ 1180000000000 * 557 := by decide +kernel
private theorem r3_76_leaf_32 : row3R3Cost 165 57 ≤ 1180000000000 * 522 := by decide +kernel
private theorem r3_76_leaf_33 : row3R3Cost 180 55 ≤ 1180000000000 * 537 := by decide +kernel
private theorem r3_76_leaf_34 : row3R3Cost 173 57 ≤ 1180000000000 * 558 := by decide +kernel
private theorem r3_76_leaf_35 : row3R3Cost 180 57 ≤ 1180000000000 * 566 := by decide +kernel
private theorem r3_76_leaf_36 : row3R3Cost 162 59 ≤ 1180000000000 * 557 := by decide +kernel
private theorem r3_76_leaf_37 : row3R3Cost 155 61 ≤ 1180000000000 * 571 := by decide +kernel
private theorem r3_76_leaf_38 : row3R3Cost 160 60 ≤ 1180000000000 * 576 := by decide +kernel
private theorem r3_76_leaf_39 : row3R3Cost 168 59 ≤ 1180000000000 * 569 := by decide +kernel
private theorem r3_76_leaf_40 : row3R3Cost 174 58 ≤ 1180000000000 * 575 := by decide +kernel
private theorem r3_76_leaf_41 : row3R3Cost 188 55 ≤ 1180000000000 * 552 := by decide +kernel
private theorem r3_76_leaf_42 : row3R3Cost 195 54 ≤ 1180000000000 * 560 := by decide +kernel
private theorem r3_76_leaf_43 : row3R3Cost 195 55 ≤ 1180000000000 * 574 := by decide +kernel
private theorem r3_76_leaf_44 : row3R3Cost 184 57 ≤ 1180000000000 * 573 := by decide +kernel
private theorem r3_76_leaf_45 : row3R3Cost 188 56 ≤ 1180000000000 * 577 := by decide +kernel
private theorem r3_76_leaf_46 : row3R3Cost 202 54 ≤ 1180000000000 * 567 := by decide +kernel
private theorem r3_76_leaf_47 : row3R3Cost 209 53 ≤ 1180000000000 * 574 := by decide +kernel
private theorem r3_76_leaf_48 : row3R3Cost 247 47 ≤ 1180000000000 * 517 := by decide +kernel
private theorem r3_76_leaf_49 : row3R3Cost 230 50 ≤ 1180000000000 * 552 := by decide +kernel
private theorem r3_76_leaf_50 : row3R3Cost 223 52 ≤ 1180000000000 * 573 := by decide +kernel
private theorem r3_76_leaf_51 : row3R3Cost 244 49 ≤ 1180000000000 * 567 := by decide +kernel
private theorem r3_76_leaf_52 : row3R3Cost 263 47 ≤ 1180000000000 * 549 := by decide +kernel
private theorem r3_76_leaf_53 : row3R3Cost 279 45 ≤ 1180000000000 * 565 := by decide +kernel
private theorem r3_76_leaf_54 : row3R3Cost 425 22 ≤ 1180000000000 * 298 := by decide +kernel
private theorem r3_76_leaf_55 : row3R3Cost 351 32 ≤ 1180000000000 * 445 := by decide +kernel
private theorem r3_76_leaf_56 : row3R3Cost 316 37 ≤ 1180000000000 * 515 := by decide +kernel
private theorem r3_76_leaf_57 : row3R3Cost 314 42 ≤ 1180000000000 * 550 := by decide +kernel
private theorem r3_76_leaf_58 : row3R3Cost 349 37 ≤ 1180000000000 * 548 := by decide +kernel
private theorem r3_76_leaf_59 : row3R3Cost 419 32 ≤ 1180000000000 * 513 := by decide +kernel
private theorem r3_76_leaf_60 : row3R3Cost 566 22 ≤ 1180000000000 * 440 := by decide +kernel

theorem row3R3_tile_76 {b j : ℕ}
    (hj2 : 2 ≤ j) (hj2b : j ≤ 2 * b) (hw : b + 7 * j ≤ 580) :
    ∃ b1 j1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ b1 ≤ 580 ∧ j1 ≤ 82 ∧
      row3R3Cost b1 j1 ≤ 1180000000000 * (b + 7 * j) := by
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
                    exact ⟨150, 61, by omega, by omega, by omega, by omega, r3_76_leaf_18.trans (Nat.mul_le_mul_left _ (by omega))⟩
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

/-! ### `b ≥ 500` Single-Factor `z_sep(G | Q_230)` Certificate (`≤ 4.700 T`) -/

theorem b500_we_24K1_76_ok :
    checkFactorFailBox4Weff 32160 13920 4320 500 3 1 1911342284634230
      (layerNeed24000_6976 - 1 * 1911342284634230) 1 340 = true := by
  decide +kernel

end Koala6978.Jet4.Subcase2bBudgetsR3_76
