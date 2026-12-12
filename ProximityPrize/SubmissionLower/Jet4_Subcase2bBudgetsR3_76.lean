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

abbrev need24K22_76 : ℕ := 657460150063305702

theorem need24K22_76_eq : layerNeed24000_6976 - 22 * 1911342284634230 = need24K22_76 := by decide

def checkRungR3Leaf76 (tb0 tb1 tj0 tj1 t0 tt1 mode bk M we : ℕ) : Bool :=
  if mode == 0 then
    decide (tj1 ≤ 10 ∧ tt1 ≤ 3 ∧ tb1 ≤ maxPersistentB24B tj1)
  else if mode == 2 then
    decide (bk = 2 ∧ 1 ≤ M ∧ 1 ≤ we) &&
    checkFactorFailBox4Weff 32160 13920 4320 tb0 tj0 t0 1911342284634230 need24K22_76 M we &&
    decide (rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 ≤ 1320000000000 * (tb0 + 7 * tj0))
  else if mode == 3 then
    decide (bk = 2 ∧ 1 ≤ M ∧ 1 ≤ we ∧ tb0 = 4 ∧ tb1 = 4 ∧ tj0 = 11 ∧ tj1 = 11 ∧ t0 = 3 ∧ tt1 = 3) &&
    checkFactorFailBox4Weff 32160 13920 4320 tb0 tj0 t0 1911342284634230 need24K22_76 M we &&
    decide (rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 ≤ 1610000000000 * (tb0 + 7 * tj0))
  else false

def checkRungR3Tree76 (b0 b1 j0 j1 t0 t1 : ℕ) : RungNoAncTree → Bool
  | .empty =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (605 - 7 * tj0)
    let tj1 := min j1 ((605 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    (tb1 < tb0) || (tj1 < tj0) || (tt1 < t0) || (605 < tb0 + 7 * tj0)
  | .leaf mode bk M we =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (605 - 7 * tj0)
    let tj1 := min j1 ((605 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Leaf76 tb0 tb1 tj0 tj1 t0 tt1 mode bk M we
  | .splitB mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (605 - 7 * tj0)
    let tj1 := min j1 ((605 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Tree76 tb0 mid tj0 tj1 t0 tt1 lo &&
    checkRungR3Tree76 (mid + 1) tb1 tj0 tj1 t0 tt1 hi
  | .splitJ mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (605 - 7 * tj0)
    let tj1 := min j1 ((605 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Tree76 tb0 tb1 tj0 mid t0 tt1 lo &&
    checkRungR3Tree76 tb0 tb1 (mid + 1) tj1 t0 tt1 hi
  | .splitT mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (605 - 7 * tj0)
    let tj1 := min j1 ((605 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Tree76 tb0 tb1 tj0 tj1 t0 mid lo &&
    checkRungR3Tree76 tb0 tb1 tj0 tj1 (mid + 1) tt1 hi

theorem checkRungR3Tree76_sound : ∀ (tree : RungNoAncTree) (b0 b1 j0 j1 t0 t1 b j t : ℕ),
    checkRungR3Tree76 b0 b1 j0 j1 t0 t1 tree = true →
    b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
    1 ≤ b → 1 ≤ t0 → 3 * t ≤ j → j - t ≤ 2 * b → b + 7 * j ≤ 605 →
    ∃ tb0 tb1 tj0 tj1 tt0 tt1 mode M we : ℕ,
      tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ tt0 ≤ t ∧ t ≤ tt1 ∧
      tb1 ≤ 584 ∧ tj1 ≤ 86 ∧ 3 * tt1 ≤ tj1 ∧ 1 ≤ tb0 ∧ 3 ≤ tj0 ∧ 1 ≤ tt0 ∧
      ((mode = 0 ∧ tj1 ≤ 10 ∧ tt1 ≤ 3 ∧ tb1 ≤ maxPersistentB24B tj1) ∨
       (mode = 2 ∧ 1 ≤ M ∧ 1 ≤ we ∧
        checkFactorFailBox4Weff 32160 13920 4320 tb0 tj0 tt0 1911342284634230
          (layerNeed24000_6976 - 22 * 1911342284634230) M we = true ∧
        rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 ≤
          1320000000000 * (b + 7 * j)) ∨
       (mode = 3 ∧ b = 4 ∧ j = 11 ∧ t = 3 ∧ 1 ≤ M ∧ 1 ≤ we ∧
        checkFactorFailBox4Weff 32160 13920 4320 tb0 tj0 tt0 1911342284634230
          (layerNeed24000_6976 - 22 * 1911342284634230) M we = true ∧
        rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 ≤
          1610000000000 * (b + 7 * j))) := by
  intro tree; induction tree with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree76 at h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  | leaf mode bk M we =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree76 checkRungR3Leaf76 at h
    set tj0 := max j0 (3 * t0)
    set tb1 := min b1 (605 - 7 * tj0)
    set tj1 := min j1 ((605 - max b0 1) / 7)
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
        exact Or.inr (Or.inl ⟨rfl, h.1.1.2.1, h.1.1.2.2, h.1.2, h.2.trans (Nat.mul_le_mul_left _ hw_le)⟩)
      · by_cases hm3 : mode = 3
        · subst hm3
          simp only [show (3 == 0) = false from rfl, show (3 == 2) = false from rfl, beq_self_eq_true,
            ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
          rw [need24K22_76_eq]
          exact Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, h.1.1.2.1, h.1.1.2.2.1,
            h.1.2, h.2.trans (Nat.mul_le_mul_left _ hw_le)⟩)
        · simp [beq_false_of_ne hm0, beq_false_of_ne hm2, beq_false_of_ne hm3] at h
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
    checkRungR3Tree76 1 19 3 8 1 2 treeR3_76_c0 = true := by
  decide +kernel

private def treeR3_76_c1 : RungNoAncTree :=
  (.splitB 28 (.leaf 0 2 1 1) (.splitJ 4 (.splitB 33 (.leaf 0 2 1 1) (.splitJ 3 (.leaf 0 2 1 1) (.leaf 2 2 1 21))) (.splitB 33 (.splitB 31 (.leaf 0 2 1 1) (.leaf 2 2 1 22)) (.leaf 2 2 1 36))))

private theorem treeR3_76_c1_ok :
    checkRungR3Tree76 20 37 3 5 1 2 treeR3_76_c1 = true := by
  decide +kernel

private def treeR3_76_c2 : RungNoAncTree :=
  (.splitJ 7 (.splitT 1 (.splitB 24 (.leaf 0 2 1 1) (.splitJ 6 (.leaf 0 2 1 1) (.splitB 26 (.leaf 0 2 1 1) (.leaf 2 2 1 23)))) (.splitB 24 (.leaf 0 2 1 1) (.splitJ 6 (.leaf 0 2 1 1) (.splitB 26 (.leaf 0 2 1 1) (.leaf 2 2 1 23))))) (.splitT 1 (.splitB 24 (.splitB 22 (.leaf 0 2 1 1) (.leaf 2 2 1 20)) (.leaf 2 2 1 31)) (.splitB 24 (.splitB 22 (.leaf 0 2 1 1) (.splitB 23 (.leaf 0 2 1 1) (.leaf 2 2 1 26))) (.leaf 2 2 1 31))))

private theorem treeR3_76_c2_ok :
    checkRungR3Tree76 20 28 6 8 1 2 treeR3_76_c2 = true := by
  decide +kernel

private def treeR3_76_c3 : RungNoAncTree :=
  (.splitJ 7 (.splitT 1 (.splitB 33 (.splitJ 6 (.leaf 2 2 1 17) (.leaf 2 2 1 36)) (.leaf 2 2 1 51)) (.splitB 33 (.splitJ 6 (.splitB 31 (.splitB 30 (.splitB 29 (.leaf 0 2 1 1) (.leaf 2 2 1 25)) (.leaf 2 2 1 32)) (.leaf 2 2 1 38)) (.leaf 2 2 1 36)) (.leaf 2 2 1 51))) (.leaf 2 2 1 53))

private theorem treeR3_76_c3_ok :
    checkRungR3Tree76 29 37 6 8 1 2 treeR3_76_c3 = true := by
  decide +kernel

private def treeR3_76_c4 : RungNoAncTree :=
  (.splitJ 11 (.splitB 12 (.splitJ 10 (.splitT 1 (.splitB 8 (.leaf 0 2 1 1) (.splitJ 9 (.leaf 0 2 1 1) (.splitB 10 (.leaf 0 2 1 1) (.leaf 2 2 1 17)))) (.splitB 8 (.leaf 0 2 1 1) (.splitJ 9 (.leaf 0 2 1 1) (.splitB 10 (.leaf 0 2 1 1) (.splitB 11 (.leaf 0 2 1 1) (.leaf 2 2 1 21)))))) (.leaf 2 2 1 25)) (.splitJ 10 (.splitT 1 (.splitJ 9 (.splitB 16 (.leaf 0 2 1 1) (.splitB 18 (.leaf 0 2 1 1) (.leaf 2 2 1 24))) (.leaf 2 2 1 25)) (.splitJ 9 (.splitB 16 (.leaf 0 2 1 1) (.splitB 18 (.leaf 0 2 1 1) (.leaf 2 2 1 24))) (.leaf 2 2 1 25))) (.leaf 2 2 1 50))) (.leaf 2 2 1 50))

private theorem treeR3_76_c4_ok :
    checkRungR3Tree76 4 20 9 13 1 2 treeR3_76_c4 = true := by
  decide +kernel

private def treeR3_76_c5 : RungNoAncTree :=
  (.splitJ 11 (.splitB 29 (.splitJ 10 (.leaf 2 2 1 33) (.leaf 2 2 1 75)) (.leaf 2 2 1 75)) (.leaf 2 2 1 93))

private theorem treeR3_76_c5_ok :
    checkRungR3Tree76 21 37 9 13 1 2 treeR3_76_c5 = true := by
  decide +kernel

private def treeR3_76_c6 : RungNoAncTree :=
  (.splitB 20 (.splitJ 11 (.splitB 11 (.splitJ 10 (.leaf 0 2 1 1) (.splitB 7 (.splitB 5 (.splitB 4 (.leaf 3 2 1 22) (.leaf 2 2 1 25)) (.leaf 2 2 1 28)) (.leaf 2 2 1 34))) (.splitJ 10 (.splitB 16 (.splitJ 9 (.leaf 0 2 1 1) (.splitB 14 (.leaf 2 2 1 21) (.leaf 2 2 1 33))) (.splitJ 9 (.splitB 18 (.leaf 0 2 1 1) (.leaf 2 2 1 24)) (.leaf 2 2 1 40))) (.leaf 2 2 1 47))) (.leaf 2 2 1 48)) (.splitJ 11 (.splitB 29 (.splitJ 10 (.leaf 2 2 1 33) (.leaf 2 2 1 75)) (.leaf 2 2 1 75)) (.leaf 2 2 1 93)))

private theorem treeR3_76_c6_ok :
    checkRungR3Tree76 3 37 9 13 3 4 treeR3_76_c6 = true := by
  decide +kernel

private def treeR3_76_c7 : RungNoAncTree :=
  (.splitJ 8 (.splitJ 5 (.leaf 2 2 1 37) (.leaf 2 2 1 74)) (.leaf 2 2 1 107))

private theorem treeR3_76_c7_ok :
    checkRungR3Tree76 38 73 3 13 1 4 treeR3_76_c7 = true := by
  decide +kernel

private def treeR3_76_c8 : RungNoAncTree :=
  (.splitT 4 (.splitB 39 (.splitJ 18 (.leaf 2 2 1 91) (.leaf 2 2 1 159)) (.leaf 2 2 1 159)) (.splitB 38 (.splitJ 19 (.leaf 2 2 1 107) (.leaf 2 2 1 167)) (.leaf 2 2 1 165)))

private theorem treeR3_76_c8_ok :
    checkRungR3Tree76 1 73 14 23 1 7 treeR3_76_c8 = true := by
  decide +kernel

private def treeR3_76_c9 : RungNoAncTree :=
  (.splitJ 13 (.splitB 110 (.leaf 2 2 1 177) (.leaf 2 2 1 231)) (.splitB 110 (.leaf 2 2 1 213) (.leaf 2 2 1 247)))

private theorem treeR3_76_c9_ok :
    checkRungR3Tree76 74 146 3 23 1 7 treeR3_76_c9 = true := by
  decide +kernel

private def treeR3_76_c10 : RungNoAncTree :=
  (.splitJ 34 (.splitB 77 (.splitT 4 (.splitJ 29 (.leaf 2 2 1 198) (.leaf 2 2 1 227)) (.splitJ 29 (.leaf 2 2 1 197) (.leaf 2 2 1 227))) (.splitT 4 (.splitJ 29 (.leaf 2 2 1 242) (.leaf 2 2 2 236)) (.splitJ 29 (.leaf 2 2 1 242) (.leaf 2 2 2 236)))) (.splitB 80 (.leaf 2 2 2 215) (.splitT 4 (.splitB 113 (.leaf 2 2 2 253) (.leaf 2 2 2 269)) (.splitB 113 (.leaf 2 2 2 253) (.leaf 2 2 2 269)))))

private theorem treeR3_76_c10_ok :
    checkRungR3Tree76 5 146 24 44 1 7 treeR3_76_c10 = true := by
  decide +kernel

private def treeR3_76_c11 : RungNoAncTree :=
  (.splitB 75 (.splitJ 34 (.splitJ 29 (.leaf 2 2 1 197) (.leaf 2 2 1 226)) (.leaf 2 2 2 213)) (.splitJ 34 (.splitJ 29 (.leaf 2 2 1 241) (.leaf 2 2 2 234)) (.splitT 11 (.splitB 111 (.leaf 2 2 2 250) (.leaf 2 2 2 268)) (.splitB 111 (.leaf 2 2 2 253) (.leaf 2 2 2 270)))))

private theorem treeR3_76_c11_ok :
    checkRungR3Tree76 5 146 24 44 8 14 treeR3_76_c11 = true := by
  decide +kernel

private def treeR3_76_c12 : RungNoAncTree :=
  (.splitJ 23 (.splitB 219 (.splitJ 13 (.leaf 2 2 1 258) (.leaf 2 2 1 267)) (.leaf 2 2 3 280)) (.splitT 7 (.splitB 219 (.splitJ 34 (.splitB 183 (.leaf 2 2 2 272) (.leaf 2 2 2 286)) (.splitB 183 (.leaf 2 2 2 282) (.leaf 2 2 3 283))) (.splitJ 34 (.leaf 2 2 3 291) (.splitB 256 (.leaf 2 2 3 296) (.leaf 2 2 4 296)))) (.splitB 219 (.splitJ 34 (.splitB 183 (.leaf 2 2 2 272) (.leaf 2 2 2 286)) (.splitB 183 (.leaf 2 2 3 263) (.leaf 2 2 3 283))) (.splitJ 34 (.leaf 2 2 3 291) (.splitB 256 (.splitT 11 (.leaf 2 2 4 280) (.leaf 2 2 3 296)) (.splitT 11 (.splitJ 39 (.leaf 2 2 2 303) (.leaf 2 2 3 304)) (.leaf 2 2 4 296)))))))

private theorem treeR3_76_c12_ok :
    checkRungR3Tree76 147 292 3 44 1 14 treeR3_76_c12 = true := by
  decide +kernel

private def treeR3_76_c13 : RungNoAncTree :=
  (.splitJ 55 (.splitB 86 (.splitT 4 (.leaf 2 2 2 258) (.splitJ 50 (.leaf 2 2 2 257) (.leaf 2 2 2 271))) (.splitT 4 (.splitJ 50 (.leaf 2 2 3 249) (.leaf 2 2 3 266)) (.splitJ 50 (.splitB 120 (.leaf 2 2 2 275) (.leaf 2 2 2 284)) (.splitB 120 (.leaf 2 2 2 283) (.leaf 2 2 2 289))))) (.splitB 89 (.leaf 2 2 3 260) (.splitT 4 (.splitJ 60 (.splitB 121 (.leaf 2 2 2 289) (.leaf 2 2 3 284)) (.splitB 121 (.leaf 2 2 2 293) (.leaf 2 2 3 290))) (.splitJ 60 (.splitB 121 (.leaf 2 2 2 289) (.leaf 2 2 3 284)) (.splitB 121 (.leaf 2 2 3 284) (.splitB 137 (.leaf 2 2 3 290) (.leaf 2 2 3 293)))))))

private theorem treeR3_76_c13_ok :
    checkRungR3Tree76 16 153 45 65 1 7 treeR3_76_c13 = true := by
  decide +kernel

private def treeR3_76_c14 : RungNoAncTree :=
  (.splitB 84 (.splitT 11 (.splitJ 50 (.leaf 2 2 2 257) (.leaf 2 2 2 271)) (.splitJ 50 (.leaf 2 2 2 256) (.leaf 2 2 2 271))) (.splitT 11 (.splitJ 50 (.splitB 119 (.leaf 2 2 2 275) (.leaf 2 2 2 283)) (.splitB 119 (.leaf 2 2 2 283) (.leaf 2 2 3 276))) (.splitJ 50 (.splitB 119 (.leaf 2 2 2 275) (.leaf 2 2 2 283)) (.splitB 119 (.leaf 2 2 2 283) (.leaf 2 2 3 276)))))

private theorem treeR3_76_c14_ok :
    checkRungR3Tree76 16 153 45 55 8 14 treeR3_76_c14 = true := by
  decide +kernel

private def treeR3_76_c15 : RungNoAncTree :=
  (.splitT 11 (.splitB 55 (.leaf 2 2 2 280) (.leaf 2 2 2 284)) (.splitB 54 (.leaf 2 2 2 279) (.leaf 2 2 2 284)))

private theorem treeR3_76_c15_ok :
    checkRungR3Tree76 21 87 56 65 8 14 treeR3_76_c15 = true := by
  decide +kernel

private def treeR3_76_c16 : RungNoAncTree :=
  (.splitB 120 (.splitJ 60 (.leaf 2 2 2 289) (.leaf 2 2 3 284)) (.splitJ 60 (.splitT 9 (.leaf 2 2 3 284) (.splitB 137 (.leaf 2 2 3 284) (.leaf 2 2 3 288))) (.splitT 9 (.splitB 137 (.leaf 2 2 3 290) (.splitJ 63 (.leaf 2 2 3 293) (.leaf 2 2 3 295))) (.splitB 137 (.leaf 2 2 3 290) (.splitJ 63 (.leaf 2 2 3 293) (.leaf 2 2 3 295))))))

private theorem treeR3_76_c16_ok :
    checkRungR3Tree76 88 153 56 65 8 11 treeR3_76_c16 = true := by
  decide +kernel

private def treeR3_76_c17 : RungNoAncTree :=
  (.splitB 120 (.splitJ 60 (.leaf 2 2 2 289) (.leaf 2 2 3 284)) (.splitJ 60 (.splitB 137 (.leaf 2 2 3 284) (.leaf 2 2 3 288)) (.splitB 137 (.splitJ 63 (.leaf 2 2 3 290) (.leaf 2 2 3 293)) (.splitJ 63 (.leaf 2 2 3 293) (.splitT 13 (.leaf 2 2 4 280) (.splitB 145 (.leaf 2 2 3 295) (.leaf 2 2 4 282)))))))

private theorem treeR3_76_c17_ok :
    checkRungR3Tree76 88 153 56 65 12 14 treeR3_76_c17 = true := by
  decide +kernel

private def treeR3_76_c18 : RungNoAncTree :=
  (.splitT 4 (.splitB 188 (.splitJ 49 (.leaf 2 2 2 291) (.leaf 2 2 3 286)) (.splitJ 49 (.leaf 2 2 3 292) (.leaf 2 2 3 295))) (.splitB 188 (.splitJ 49 (.leaf 2 2 2 291) (.leaf 2 2 3 286)) (.splitJ 49 (.leaf 2 2 3 292) (.splitB 205 (.leaf 2 2 3 295) (.leaf 2 2 3 299)))))

private theorem treeR3_76_c18_ok :
    checkRungR3Tree76 154 222 45 54 1 7 treeR3_76_c18 = true := by
  decide +kernel

private def treeR3_76_c19 : RungNoAncTree :=
  (.splitT 4 (.splitB 187 (.splitJ 59 (.leaf 2 2 3 291) (.splitT 2 (.leaf 2 2 3 295) (.splitB 169 (.leaf 2 2 3 295) (.leaf 2 2 3 298)))) (.splitT 2 (.leaf 2 2 3 298) (.splitB 204 (.leaf 2 2 3 298) (.leaf 2 2 3 301)))) (.splitB 187 (.splitJ 59 (.splitB 170 (.leaf 2 2 3 291) (.leaf 2 2 4 278)) (.splitB 169 (.splitJ 62 (.leaf 2 2 3 295) (.leaf 2 2 3 297)) (.leaf 2 2 4 284))) (.splitB 204 (.splitJ 57 (.leaf 2 2 3 298) (.leaf 2 2 3 300)) (.leaf 2 2 4 290))))

private theorem treeR3_76_c19_ok :
    checkRungR3Tree76 154 222 55 64 1 7 treeR3_76_c19 = true := by
  decide +kernel

private def treeR3_76_c20 : RungNoAncTree :=
  (.splitT 4 (.splitB 256 (.splitJ 49 (.leaf 2 2 3 300) (.leaf 2 2 4 292)) (.leaf 2 2 3 306)) (.splitB 256 (.splitJ 49 (.leaf 2 2 3 300) (.splitB 239 (.leaf 2 2 4 292) (.leaf 2 2 3 305))) (.leaf 2 2 4 300)))

private theorem treeR3_76_c20_ok :
    checkRungR3Tree76 223 290 45 64 1 7 treeR3_76_c20 = true := by
  decide +kernel

private def treeR3_76_c21 : RungNoAncTree :=
  (.splitT 11 (.splitB 188 (.splitJ 49 (.leaf 2 2 3 280) (.splitT 9 (.leaf 2 2 3 286) (.splitB 171 (.leaf 2 2 3 286) (.leaf 2 2 3 291)))) (.splitJ 49 (.leaf 2 2 3 292) (.splitT 9 (.splitB 205 (.leaf 2 2 3 295) (.leaf 2 2 4 287)) (.splitB 205 (.leaf 2 2 3 295) (.splitJ 52 (.leaf 2 2 3 299) (.leaf 2 2 3 300)))))) (.splitB 188 (.splitJ 49 (.leaf 2 2 3 281) (.splitB 171 (.leaf 2 2 3 286) (.leaf 2 2 3 291))) (.splitJ 49 (.leaf 2 2 3 292) (.splitB 205 (.leaf 2 2 4 280) (.splitJ 52 (.leaf 2 2 3 299) (.leaf 2 2 3 300))))))

private theorem treeR3_76_c21_ok :
    checkRungR3Tree76 154 222 45 54 8 14 treeR3_76_c21 = true := by
  decide +kernel

private def treeR3_76_c22 : RungNoAncTree :=
  (.splitJ 59 (.splitT 9 (.splitB 170 (.leaf 2 2 3 291) (.splitJ 57 (.leaf 2 2 3 294) (.leaf 2 2 3 296))) (.splitB 170 (.splitJ 57 (.leaf 2 2 3 291) (.leaf 2 2 3 293)) (.splitJ 57 (.leaf 2 2 3 294) (.leaf 2 2 4 282)))) (.splitT 9 (.splitB 169 (.splitJ 62 (.leaf 2 2 3 295) (.leaf 2 2 3 297)) (.splitB 177 (.leaf 2 2 3 298) (.leaf 2 2 3 299))) (.splitB 169 (.splitJ 62 (.splitB 161 (.leaf 2 2 3 295) (.leaf 2 2 3 296)) (.leaf 2 2 4 283)) (.splitB 177 (.leaf 2 2 4 284) (.leaf 2 2 4 287)))))

private theorem treeR3_76_c22_ok :
    checkRungR3Tree76 154 187 55 64 8 11 treeR3_76_c22 = true := by
  decide +kernel

private def treeR3_76_c23 : RungNoAncTree :=
  (.splitT 9 (.splitB 204 (.splitJ 57 (.leaf 2 2 3 298) (.leaf 2 2 3 300)) (.splitB 212 (.leaf 2 2 3 301) (.leaf 2 2 3 302))) (.splitB 204 (.splitJ 57 (.leaf 2 2 4 285) (.leaf 2 2 4 288)) (.splitB 212 (.leaf 2 2 4 290) (.leaf 2 2 3 302))))

private theorem treeR3_76_c23_ok :
    checkRungR3Tree76 188 220 55 64 8 11 treeR3_76_c23 = true := by
  decide +kernel

private def treeR3_76_c24 : RungNoAncTree :=
  (.splitB 170 (.splitJ 57 (.leaf 2 2 3 291) (.leaf 2 2 3 293)) (.splitJ 57 (.leaf 2 2 3 294) (.splitT 13 (.leaf 2 2 4 282) (.splitB 179 (.leaf 2 2 3 296) (.leaf 2 2 3 298)))))

private theorem treeR3_76_c24_ok :
    checkRungR3Tree76 154 187 55 59 12 14 treeR3_76_c24 = true := by
  decide +kernel

private def treeR3_76_c25 : RungNoAncTree :=
  (.splitB 169 (.splitJ 62 (.splitT 13 (.splitB 161 (.leaf 2 2 3 295) (.leaf 2 2 4 282)) (.splitB 161 (.leaf 2 2 3 295) (.leaf 2 2 4 282))) (.splitT 13 (.splitT 12 (.leaf 2 2 4 283) (.splitB 159 (.leaf 2 2 3 297) (.leaf 2 2 3 298))) (.splitB 159 (.leaf 2 2 4 283) (.leaf 2 2 3 298)))) (.splitT 13 (.splitB 177 (.splitJ 61 (.leaf 2 2 4 284) (.leaf 2 2 3 299)) (.leaf 2 2 4 287)) (.splitB 177 (.splitJ 61 (.leaf 2 2 4 284) (.leaf 2 2 3 299)) (.splitJ 60 (.leaf 2 2 3 299) (.leaf 2 2 3 300)))))

private theorem treeR3_76_c25_ok :
    checkRungR3Tree76 154 187 60 64 12 14 treeR3_76_c25 = true := by
  decide +kernel

private def treeR3_76_c26 : RungNoAncTree :=
  (.splitB 204 (.splitJ 57 (.splitT 13 (.splitB 196 (.leaf 2 2 3 298) (.leaf 2 2 4 288)) (.splitB 196 (.leaf 2 2 3 298) (.leaf 2 2 4 288))) (.splitT 13 (.splitT 12 (.leaf 2 2 4 288) (.splitB 193 (.leaf 2 2 4 288) (.leaf 2 2 3 301))) (.splitB 193 (.leaf 2 2 4 288) (.leaf 2 2 3 301)))) (.splitT 13 (.splitB 212 (.leaf 2 2 4 290) (.leaf 2 2 4 293)) (.splitB 212 (.splitJ 56 (.leaf 2 2 3 301) (.leaf 2 2 3 302)) (.leaf 2 2 4 293))))

private theorem treeR3_76_c26_ok :
    checkRungR3Tree76 188 220 55 64 12 14 treeR3_76_c26 = true := by
  decide +kernel

private def treeR3_76_c27 : RungNoAncTree :=
  (.splitT 11 (.splitB 256 (.splitJ 49 (.leaf 2 2 4 289) (.splitT 9 (.splitB 239 (.splitJ 52 (.leaf 2 2 3 302) (.leaf 2 2 3 303)) (.leaf 2 2 3 305)) (.splitB 239 (.splitJ 52 (.leaf 2 2 3 302) (.leaf 2 2 3 303)) (.leaf 2 2 4 297)))) (.splitT 9 (.splitB 273 (.leaf 2 2 3 306) (.leaf 2 2 3 308)) (.splitB 273 (.leaf 2 2 4 300) (.leaf 2 2 3 308)))) (.splitB 256 (.splitJ 49 (.splitB 239 (.leaf 2 2 3 300) (.leaf 2 2 3 303)) (.splitB 239 (.splitJ 52 (.leaf 2 2 3 302) (.leaf 2 2 4 294)) (.leaf 2 2 4 297))) (.splitB 273 (.leaf 2 2 4 300) (.leaf 2 2 3 308))))

private theorem treeR3_76_c27_ok :
    checkRungR3Tree76 223 290 45 64 8 14 treeR3_76_c27 = true := by
  decide +kernel

private def treeR3_76_c28 : RungNoAncTree :=
  (.splitB 86 (.splitJ 74 (.leaf 2 2 3 282) (.leaf 2 2 3 293)) (.splitT 4 (.splitJ 70 (.splitB 115 (.leaf 2 2 2 296) (.leaf 2 2 3 294)) (.leaf 2 2 2 299)) (.splitJ 70 (.splitB 115 (.leaf 2 2 3 290) (.splitB 129 (.leaf 2 2 3 294) (.leaf 2 2 3 296))) (.leaf 2 2 3 295))))

private theorem treeR3_76_c28_ok :
    checkRungR3Tree76 26 143 66 84 1 7 treeR3_76_c28 = true := by
  decide +kernel

private def treeR3_76_c29 : RungNoAncTree :=
  (.splitJ 74 (.splitT 11 (.splitJ 70 (.leaf 2 2 2 291) (.leaf 2 2 3 289)) (.splitB 55 (.leaf 2 2 3 281) (.leaf 2 2 3 285))) (.splitT 11 (.splitJ 78 (.leaf 2 2 3 293) (.leaf 2 2 3 297)) (.splitJ 78 (.leaf 2 2 3 293) (.leaf 2 2 3 297))))

private theorem treeR3_76_c29_ok :
    checkRungR3Tree76 26 84 66 82 8 14 treeR3_76_c29 = true := by
  decide +kernel

private def treeR3_76_c30 : RungNoAncTree :=
  (.splitT 11 (.splitB 114 (.splitJ 70 (.leaf 2 2 3 290) (.leaf 2 2 3 295)) (.splitT 9 (.splitJ 68 (.splitB 129 (.leaf 2 2 3 294) (.leaf 2 2 3 296)) (.leaf 2 2 3 296)) (.splitJ 68 (.splitB 129 (.leaf 2 2 3 294) (.leaf 2 2 3 296)) (.leaf 2 2 3 296)))) (.splitB 114 (.splitJ 70 (.splitB 99 (.leaf 2 2 2 296) (.leaf 2 2 3 292)) (.leaf 2 2 4 279)) (.splitJ 68 (.splitB 129 (.leaf 2 2 3 294) (.leaf 2 2 4 281)) (.leaf 2 2 3 297))))

private theorem treeR3_76_c30_ok :
    checkRungR3Tree76 85 143 66 82 8 14 treeR3_76_c30 = true := by
  decide +kernel

private def treeR3_76_c31 : RungNoAncTree :=
  (.splitB 81 (.splitJ 50 (.leaf 2 2 2 256) (.leaf 2 2 2 270)) (.splitJ 50 (.splitB 115 (.leaf 2 2 2 274) (.leaf 2 2 2 282)) (.splitB 115 (.leaf 2 2 2 282) (.leaf 2 2 3 275))))

private theorem treeR3_76_c31_ok :
    checkRungR3Tree76 12 149 45 55 15 21 treeR3_76_c31 = true := by
  decide +kernel

private def treeR3_76_c32 : RungNoAncTree :=
  (.splitT 18 (.splitB 51 (.leaf 2 2 2 279) (.leaf 2 2 2 284)) (.leaf 2 2 3 261))

private theorem treeR3_76_c32_ok :
    checkRungR3Tree76 18 83 56 65 15 21 treeR3_76_c32 = true := by
  decide +kernel

private def treeR3_76_c33 : RungNoAncTree :=
  (.splitB 116 (.splitJ 60 (.leaf 2 2 2 288) (.leaf 2 2 3 283)) (.splitJ 60 (.splitT 16 (.splitB 133 (.leaf 2 2 3 283) (.leaf 2 2 3 287)) (.splitB 133 (.leaf 2 2 3 283) (.leaf 2 2 3 287))) (.splitT 16 (.splitB 133 (.splitJ 63 (.leaf 2 2 3 289) (.leaf 2 2 3 292)) (.splitJ 63 (.leaf 2 2 3 292) (.splitB 141 (.leaf 2 2 3 295) (.leaf 2 2 3 296)))) (.splitB 133 (.splitJ 63 (.leaf 2 2 3 289) (.leaf 2 2 3 292)) (.splitJ 63 (.leaf 2 2 3 292) (.splitB 141 (.leaf 2 2 3 295) (.leaf 2 2 4 281)))))))

private theorem treeR3_76_c33_ok :
    checkRungR3Tree76 84 149 56 65 15 18 treeR3_76_c33 = true := by
  decide +kernel

private def treeR3_76_c34 : RungNoAncTree :=
  (.splitB 116 (.splitJ 61 (.leaf 2 2 3 277) (.leaf 2 2 3 285)) (.splitJ 61 (.splitB 133 (.leaf 2 2 3 284) (.leaf 2 2 3 288)) (.splitB 133 (.leaf 2 2 3 290) (.splitT 20 (.splitJ 63 (.leaf 2 2 3 293) (.splitB 141 (.leaf 2 2 3 295) (.leaf 2 2 4 281))) (.splitB 141 (.leaf 2 2 3 294) (.splitJ 64 (.leaf 2 2 3 295) (.leaf 2 2 3 297)))))))

private theorem treeR3_76_c34_ok :
    checkRungR3Tree76 84 149 56 65 19 21 treeR3_76_c34 = true := by
  decide +kernel

private def treeR3_76_c35 : RungNoAncTree :=
  (.splitJ 74 (.splitT 18 (.splitB 53 (.leaf 2 2 3 281) (.leaf 2 2 3 285)) (.splitB 53 (.leaf 2 2 3 281) (.leaf 2 2 3 285))) (.splitT 18 (.splitB 54 (.splitJ 78 (.leaf 2 2 3 293) (.leaf 2 2 3 297)) (.leaf 2 2 2 299)) (.splitB 53 (.splitJ 78 (.leaf 2 2 3 293) (.leaf 2 2 3 297)) (.leaf 2 2 3 295))))

private theorem treeR3_76_c35_ok :
    checkRungR3Tree76 23 83 66 83 15 21 treeR3_76_c35 = true := by
  decide +kernel

private def treeR3_76_c36 : RungNoAncTree :=
  (.splitB 113 (.splitJ 70 (.splitT 16 (.splitB 98 (.leaf 2 2 2 296) (.leaf 2 2 3 292)) (.splitB 98 (.leaf 2 2 3 290) (.leaf 2 2 3 292))) (.splitT 16 (.splitB 96 (.leaf 2 2 3 295) (.leaf 2 2 3 296)) (.splitB 96 (.leaf 2 2 3 295) (.leaf 2 2 3 296)))) (.splitT 16 (.splitB 128 (.splitJ 68 (.leaf 2 2 3 294) (.leaf 2 2 3 296)) (.splitJ 67 (.splitB 136 (.leaf 2 2 3 296) (.leaf 2 2 3 297)) (.leaf 2 2 3 297))) (.splitB 128 (.splitJ 68 (.leaf 2 2 3 294) (.leaf 2 2 3 296)) (.splitJ 67 (.splitB 136 (.leaf 2 2 3 296) (.leaf 2 2 3 297)) (.leaf 2 2 3 297)))))

private theorem treeR3_76_c36_ok :
    checkRungR3Tree76 84 143 66 74 15 18 treeR3_76_c36 = true := by
  decide +kernel

private def treeR3_76_c37 : RungNoAncTree :=
  (.splitB 113 (.splitJ 70 (.splitB 98 (.leaf 2 2 3 290) (.leaf 2 2 3 292)) (.splitB 96 (.leaf 2 2 3 295) (.leaf 2 2 3 296))) (.splitB 128 (.splitJ 68 (.leaf 2 2 4 277) (.leaf 2 2 3 296)) (.splitT 20 (.splitJ 67 (.splitB 136 (.leaf 2 2 3 296) (.leaf 2 2 3 297)) (.leaf 2 2 3 297)) (.splitJ 67 (.splitB 136 (.leaf 2 2 3 296) (.leaf 2 2 3 297)) (.leaf 2 2 3 297)))))

private theorem treeR3_76_c37_ok :
    checkRungR3Tree76 84 143 66 74 19 21 treeR3_76_c37 = true := by
  decide +kernel

private def treeR3_76_c38 : RungNoAncTree :=
  (.splitB 81 (.splitJ 74 (.splitB 51 (.leaf 2 2 3 280) (.leaf 2 2 3 285)) (.splitT 24 (.splitJ 79 (.leaf 2 2 3 293) (.leaf 2 2 3 297)) (.splitJ 79 (.leaf 2 2 3 293) (.leaf 2 2 4 284)))) (.splitB 112 (.splitJ 70 (.splitB 97 (.leaf 2 2 3 289) (.leaf 2 2 3 292)) (.splitB 95 (.leaf 2 2 3 294) (.leaf 2 2 3 296))) (.splitB 128 (.splitJ 68 (.leaf 2 2 4 277) (.leaf 2 2 3 296)) (.splitJ 67 (.splitB 136 (.leaf 2 2 3 296) (.leaf 2 2 3 297)) (.leaf 2 2 3 297)))))

private theorem treeR3_76_c38_ok :
    checkRungR3Tree76 19 143 66 85 22 28 treeR3_76_c38 = true := by
  decide +kernel

private def treeR3_76_c39 : RungNoAncTree :=
  (.splitJ 50 (.splitB 185 (.leaf 2 2 3 279) (.splitJ 47 (.leaf 2 2 3 291) (.leaf 2 2 3 293))) (.splitB 185 (.splitT 16 (.splitB 167 (.leaf 2 2 3 286) (.leaf 2 2 3 291)) (.splitB 167 (.leaf 2 2 3 286) (.leaf 2 2 3 291))) (.splitT 16 (.splitB 203 (.splitJ 53 (.leaf 2 2 3 295) (.leaf 2 2 3 297)) (.splitJ 53 (.leaf 2 2 3 299) (.leaf 2 2 4 289))) (.splitB 203 (.splitJ 53 (.leaf 2 2 3 295) (.leaf 2 2 3 297)) (.splitJ 53 (.leaf 2 2 3 299) (.leaf 2 2 4 289))))))

private theorem treeR3_76_c39_ok :
    checkRungR3Tree76 150 220 45 55 15 18 treeR3_76_c39 = true := by
  decide +kernel

private def treeR3_76_c40 : RungNoAncTree :=
  (.splitB 255 (.splitJ 49 (.splitB 238 (.leaf 2 2 3 300) (.leaf 2 2 3 303)) (.splitT 16 (.splitB 238 (.splitJ 52 (.leaf 2 2 4 292) (.leaf 2 2 4 294)) (.leaf 2 2 4 297)) (.splitB 234 (.splitJ 52 (.leaf 2 2 3 302) (.leaf 2 2 4 294)) (.leaf 2 2 3 304)))) (.splitB 273 (.leaf 2 2 4 300) (.leaf 2 2 3 308)))

private theorem treeR3_76_c40_ok :
    checkRungR3Tree76 221 290 45 55 15 18 treeR3_76_c40 = true := by
  decide +kernel

private def treeR3_76_c41 : RungNoAncTree :=
  (.splitT 16 (.splitB 165 (.splitJ 58 (.leaf 2 2 3 291) (.leaf 2 2 3 293)) (.splitJ 58 (.leaf 2 2 4 278) (.splitB 173 (.leaf 2 2 3 296) (.leaf 2 2 4 284)))) (.splitB 165 (.splitJ 58 (.leaf 2 2 3 291) (.leaf 2 2 3 293)) (.splitJ 58 (.leaf 2 2 4 278) (.splitB 173 (.leaf 2 2 3 296) (.leaf 2 2 4 284)))))

private theorem treeR3_76_c41_ok :
    checkRungR3Tree76 150 181 56 60 15 18 treeR3_76_c41 = true := by
  decide +kernel

private def treeR3_76_c42 : RungNoAncTree :=
  (.splitT 16 (.splitB 197 (.splitJ 58 (.splitB 189 (.leaf 2 2 4 284) (.splitJ 57 (.leaf 2 2 3 299) (.leaf 2 2 3 300))) (.splitT 15 (.splitB 187 (.leaf 2 2 4 287) (.leaf 2 2 3 300)) (.splitB 187 (.leaf 2 2 4 287) (.leaf 2 2 3 300)))) (.splitB 205 (.splitJ 57 (.leaf 2 2 4 289) (.leaf 2 2 3 301)) (.leaf 2 2 4 292))) (.splitB 197 (.splitJ 58 (.splitB 189 (.leaf 2 2 4 284) (.splitJ 57 (.leaf 2 2 3 299) (.leaf 2 2 3 300))) (.splitT 17 (.splitB 187 (.leaf 2 2 4 287) (.leaf 2 2 3 300)) (.splitB 187 (.leaf 2 2 4 287) (.leaf 2 2 3 300)))) (.splitB 205 (.splitJ 57 (.leaf 2 2 4 289) (.leaf 2 2 3 301)) (.leaf 2 2 4 292))))

private theorem treeR3_76_c42_ok :
    checkRungR3Tree76 182 213 56 60 15 18 treeR3_76_c42 = true := by
  decide +kernel

private def treeR3_76_c43 : RungNoAncTree :=
  (.splitT 16 (.splitJ 63 (.splitB 164 (.splitJ 62 (.leaf 2 2 4 279) (.leaf 2 2 4 282)) (.splitB 171 (.leaf 2 2 4 284) (.leaf 2 2 3 299))) (.splitT 15 (.splitJ 64 (.leaf 2 2 3 297) (.leaf 2 2 3 298)) (.splitJ 64 (.leaf 2 2 3 297) (.leaf 2 2 3 298)))) (.splitJ 63 (.splitB 164 (.splitJ 62 (.splitB 157 (.leaf 2 2 3 295) (.leaf 2 2 3 296)) (.splitB 157 (.leaf 2 2 3 296) (.leaf 2 2 3 298))) (.splitB 171 (.leaf 2 2 4 284) (.leaf 2 2 4 286))) (.splitT 17 (.splitJ 64 (.leaf 2 2 3 297) (.leaf 2 2 3 298)) (.splitJ 64 (.leaf 2 2 3 297) (.leaf 2 2 3 298)))))

private theorem treeR3_76_c43_ok :
    checkRungR3Tree76 150 213 61 65 15 18 treeR3_76_c43 = true := by
  decide +kernel

private def treeR3_76_c44 : RungNoAncTree :=
  (.splitB 178 (.splitJ 59 (.splitB 164 (.leaf 2 2 3 291) (.leaf 2 2 4 279)) (.splitB 164 (.leaf 2 2 3 294) (.splitB 171 (.leaf 2 2 3 297) (.leaf 2 2 4 285)))) (.splitB 192 (.splitJ 58 (.leaf 2 2 4 284) (.splitB 185 (.leaf 2 2 4 286) (.leaf 2 2 4 288))) (.splitB 199 (.leaf 2 2 4 288) (.leaf 2 2 3 301))))

private theorem treeR3_76_c44_ok :
    checkRungR3Tree76 150 206 57 61 19 21 treeR3_76_c44 = true := by
  decide +kernel

private def treeR3_76_c45 : RungNoAncTree :=
  (.splitT 20 (.splitJ 63 (.splitB 160 (.leaf 2 2 4 281) (.splitT 19 (.splitB 166 (.splitJ 62 (.leaf 2 2 3 297) (.leaf 2 2 3 298)) (.leaf 2 2 4 286)) (.splitB 166 (.splitJ 62 (.leaf 2 2 3 297) (.leaf 2 2 3 298)) (.leaf 2 2 4 286)))) (.splitT 19 (.splitJ 64 (.leaf 2 2 3 297) (.leaf 2 2 3 298)) (.splitJ 64 (.leaf 2 2 4 283) (.leaf 2 2 3 298)))) (.splitJ 64 (.splitB 157 (.leaf 2 2 4 282) (.leaf 2 2 4 284)) (.leaf 2 2 3 298)))

private theorem treeR3_76_c45_ok :
    checkRungR3Tree76 150 206 62 65 19 21 treeR3_76_c45 = true := by
  decide +kernel

private def treeR3_76_c46 : RungNoAncTree :=
  (.splitB 438 (.splitJ 23 (.splitB 365 (.leaf 2 2 2 301) (.leaf 2 2 2 309)) (.splitT 7 (.splitB 365 (.splitJ 34 (.leaf 2 2 3 305) (.splitT 4 (.splitB 326 (.leaf 2 2 4 305) (.leaf 2 2 2 311)) (.splitB 326 (.leaf 2 2 4 305) (.leaf 2 2 2 311)))) (.leaf 2 2 3 312)) (.splitB 365 (.splitJ 34 (.leaf 2 2 3 305) (.splitT 11 (.splitB 326 (.splitJ 39 (.leaf 2 2 2 307) (.leaf 2 2 3 309)) (.leaf 2 2 3 311)) (.splitB 323 (.splitJ 40 (.leaf 2 2 2 308) (.leaf 2 2 3 309)) (.leaf 2 2 3 311)))) (.leaf 2 2 3 312)))) (.splitB 511 (.leaf 2 2 2 315) (.leaf 2 2 1 319)))

private theorem treeR3_76_c46_ok :
    checkRungR3Tree76 293 584 3 86 1 28 treeR3_76_c46 = true := by
  decide +kernel

private def treeR3_76_n0 : RungNoAncTree := .splitB 28 treeR3_76_c2 treeR3_76_c3

private theorem treeR3_76_n0_ok :
    checkRungR3Tree76 20 37 6 8 1 2 treeR3_76_n0 = true := by
  unfold treeR3_76_n0 checkRungR3Tree76; dsimp only
  rw [show max 6 (3 * 1) = 6 by rfl, show min 37 (605 - 7 * 6) = 37 by rfl,
    show min 8 ((605 - max 20 1) / 7) = 8 by rfl, show min 2 (8 / 3) = 2 by rfl,
    show max 20 (max 1 ((6 - 2 + 1) / 2)) = 20 by rfl]
  rw [treeR3_76_c2_ok, treeR3_76_c3_ok]; rfl

private def treeR3_76_n1 : RungNoAncTree := .splitJ 5 treeR3_76_c1 treeR3_76_n0

private theorem treeR3_76_n1_ok :
    checkRungR3Tree76 20 37 3 8 1 2 treeR3_76_n1 = true := by
  unfold treeR3_76_n1 checkRungR3Tree76; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 37 (605 - 7 * 3) = 37 by rfl,
    show min 8 ((605 - max 20 1) / 7) = 8 by rfl, show min 2 (8 / 3) = 2 by rfl,
    show max 20 (max 1 ((3 - 2 + 1) / 2)) = 20 by rfl]
  rw [treeR3_76_c1_ok, treeR3_76_n0_ok]; rfl

private def treeR3_76_n2 : RungNoAncTree := .splitB 19 treeR3_76_c0 treeR3_76_n1

private theorem treeR3_76_n2_ok :
    checkRungR3Tree76 1 37 3 8 1 4 treeR3_76_n2 = true := by
  unfold treeR3_76_n2 checkRungR3Tree76; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 37 (605 - 7 * 3) = 37 by rfl,
    show min 8 ((605 - max 1 1) / 7) = 8 by rfl, show min 4 (8 / 3) = 2 by rfl,
    show max 1 (max 1 ((3 - 2 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_c0_ok, treeR3_76_n1_ok]; rfl

private def treeR3_76_n3 : RungNoAncTree := .splitB 20 treeR3_76_c4 treeR3_76_c5

private theorem treeR3_76_n3_ok :
    checkRungR3Tree76 3 37 9 13 1 2 treeR3_76_n3 = true := by
  unfold treeR3_76_n3 checkRungR3Tree76; dsimp only
  rw [show max 9 (3 * 1) = 9 by rfl, show min 37 (605 - 7 * 9) = 37 by rfl,
    show min 13 ((605 - max 3 1) / 7) = 13 by rfl, show min 2 (13 / 3) = 2 by rfl,
    show max 3 (max 1 ((9 - 2 + 1) / 2)) = 4 by rfl]
  rw [treeR3_76_c4_ok, treeR3_76_c5_ok]; rfl

private def treeR3_76_n4 : RungNoAncTree := .splitT 2 treeR3_76_n3 treeR3_76_c6

private theorem treeR3_76_n4_ok :
    checkRungR3Tree76 1 37 9 13 1 4 treeR3_76_n4 = true := by
  unfold treeR3_76_n4 checkRungR3Tree76; dsimp only
  rw [show max 9 (3 * 1) = 9 by rfl, show min 37 (605 - 7 * 9) = 37 by rfl,
    show min 13 ((605 - max 1 1) / 7) = 13 by rfl, show min 4 (13 / 3) = 4 by rfl,
    show max 1 (max 1 ((9 - 4 + 1) / 2)) = 3 by rfl]
  rw [treeR3_76_n3_ok, treeR3_76_c6_ok]; rfl

private def treeR3_76_n5 : RungNoAncTree := .splitJ 8 treeR3_76_n2 treeR3_76_n4

private theorem treeR3_76_n5_ok :
    checkRungR3Tree76 1 37 3 13 1 4 treeR3_76_n5 = true := by
  unfold treeR3_76_n5 checkRungR3Tree76; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 37 (605 - 7 * 3) = 37 by rfl,
    show min 13 ((605 - max 1 1) / 7) = 13 by rfl, show min 4 (13 / 3) = 4 by rfl,
    show max 1 (max 1 ((3 - 4 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n2_ok, treeR3_76_n4_ok]; rfl

private def treeR3_76_n6 : RungNoAncTree := .splitB 37 treeR3_76_n5 treeR3_76_c7

private theorem treeR3_76_n6_ok :
    checkRungR3Tree76 1 73 3 13 1 7 treeR3_76_n6 = true := by
  unfold treeR3_76_n6 checkRungR3Tree76; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 73 (605 - 7 * 3) = 73 by rfl,
    show min 13 ((605 - max 1 1) / 7) = 13 by rfl, show min 7 (13 / 3) = 4 by rfl,
    show max 1 (max 1 ((3 - 4 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n5_ok, treeR3_76_c7_ok]; rfl

private def treeR3_76_n7 : RungNoAncTree := .splitJ 13 treeR3_76_n6 treeR3_76_c8

private theorem treeR3_76_n7_ok :
    checkRungR3Tree76 1 73 3 23 1 7 treeR3_76_n7 = true := by
  unfold treeR3_76_n7 checkRungR3Tree76; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 73 (605 - 7 * 3) = 73 by rfl,
    show min 23 ((605 - max 1 1) / 7) = 23 by rfl, show min 7 (23 / 3) = 7 by rfl,
    show max 1 (max 1 ((3 - 7 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n6_ok, treeR3_76_c8_ok]; rfl

private def treeR3_76_n8 : RungNoAncTree := .splitB 73 treeR3_76_n7 treeR3_76_c9

private theorem treeR3_76_n8_ok :
    checkRungR3Tree76 1 146 3 23 1 14 treeR3_76_n8 = true := by
  unfold treeR3_76_n8 checkRungR3Tree76; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 146 (605 - 7 * 3) = 146 by rfl,
    show min 23 ((605 - max 1 1) / 7) = 23 by rfl, show min 14 (23 / 3) = 7 by rfl,
    show max 1 (max 1 ((3 - 7 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n7_ok, treeR3_76_c9_ok]; rfl

private def treeR3_76_n9 : RungNoAncTree := .splitT 7 treeR3_76_c10 treeR3_76_c11

private theorem treeR3_76_n9_ok :
    checkRungR3Tree76 1 146 24 44 1 14 treeR3_76_n9 = true := by
  unfold treeR3_76_n9 checkRungR3Tree76; dsimp only
  rw [show max 24 (3 * 1) = 24 by rfl, show min 146 (605 - 7 * 24) = 146 by rfl,
    show min 44 ((605 - max 1 1) / 7) = 44 by rfl, show min 14 (44 / 3) = 14 by rfl,
    show max 1 (max 1 ((24 - 14 + 1) / 2)) = 5 by rfl]
  rw [treeR3_76_c10_ok, treeR3_76_c11_ok]; rfl

private def treeR3_76_n10 : RungNoAncTree := .splitJ 23 treeR3_76_n8 treeR3_76_n9

private theorem treeR3_76_n10_ok :
    checkRungR3Tree76 1 146 3 44 1 14 treeR3_76_n10 = true := by
  unfold treeR3_76_n10 checkRungR3Tree76; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 146 (605 - 7 * 3) = 146 by rfl,
    show min 44 ((605 - max 1 1) / 7) = 44 by rfl, show min 14 (44 / 3) = 14 by rfl,
    show max 1 (max 1 ((3 - 14 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n8_ok, treeR3_76_n9_ok]; rfl

private def treeR3_76_n11 : RungNoAncTree := .splitB 146 treeR3_76_n10 treeR3_76_c12

private theorem treeR3_76_n11_ok :
    checkRungR3Tree76 1 292 3 44 1 28 treeR3_76_n11 = true := by
  unfold treeR3_76_n11 checkRungR3Tree76; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 292 (605 - 7 * 3) = 292 by rfl,
    show min 44 ((605 - max 1 1) / 7) = 44 by rfl, show min 28 (44 / 3) = 14 by rfl,
    show max 1 (max 1 ((3 - 14 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n10_ok, treeR3_76_c12_ok]; rfl

private def treeR3_76_n12 : RungNoAncTree := .splitT 11 treeR3_76_c16 treeR3_76_c17

private theorem treeR3_76_n12_ok :
    checkRungR3Tree76 88 153 56 65 8 14 treeR3_76_n12 = true := by
  unfold treeR3_76_n12 checkRungR3Tree76; dsimp only
  rw [show max 56 (3 * 8) = 56 by rfl, show min 153 (605 - 7 * 56) = 153 by rfl,
    show min 65 ((605 - max 88 1) / 7) = 65 by rfl, show min 14 (65 / 3) = 14 by rfl,
    show max 88 (max 1 ((56 - 14 + 1) / 2)) = 88 by rfl]
  rw [treeR3_76_c16_ok, treeR3_76_c17_ok]; rfl

private def treeR3_76_n13 : RungNoAncTree := .splitB 87 treeR3_76_c15 treeR3_76_n12

private theorem treeR3_76_n13_ok :
    checkRungR3Tree76 16 153 56 65 8 14 treeR3_76_n13 = true := by
  unfold treeR3_76_n13 checkRungR3Tree76; dsimp only
  rw [show max 56 (3 * 8) = 56 by rfl, show min 153 (605 - 7 * 56) = 153 by rfl,
    show min 65 ((605 - max 16 1) / 7) = 65 by rfl, show min 14 (65 / 3) = 14 by rfl,
    show max 16 (max 1 ((56 - 14 + 1) / 2)) = 21 by rfl]
  rw [treeR3_76_c15_ok, treeR3_76_n12_ok]; rfl

private def treeR3_76_n14 : RungNoAncTree := .splitJ 55 treeR3_76_c14 treeR3_76_n13

private theorem treeR3_76_n14_ok :
    checkRungR3Tree76 16 153 45 65 8 14 treeR3_76_n14 = true := by
  unfold treeR3_76_n14 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 8) = 45 by rfl, show min 153 (605 - 7 * 45) = 153 by rfl,
    show min 65 ((605 - max 16 1) / 7) = 65 by rfl, show min 14 (65 / 3) = 14 by rfl,
    show max 16 (max 1 ((45 - 14 + 1) / 2)) = 16 by rfl]
  rw [treeR3_76_c14_ok, treeR3_76_n13_ok]; rfl

private def treeR3_76_n15 : RungNoAncTree := .splitT 7 treeR3_76_c13 treeR3_76_n14

private theorem treeR3_76_n15_ok :
    checkRungR3Tree76 16 153 45 65 1 14 treeR3_76_n15 = true := by
  unfold treeR3_76_n15 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 1) = 45 by rfl, show min 153 (605 - 7 * 45) = 153 by rfl,
    show min 65 ((605 - max 16 1) / 7) = 65 by rfl, show min 14 (65 / 3) = 14 by rfl,
    show max 16 (max 1 ((45 - 14 + 1) / 2)) = 16 by rfl]
  rw [treeR3_76_c13_ok, treeR3_76_n14_ok]; rfl

private def treeR3_76_n16 : RungNoAncTree := .splitJ 54 treeR3_76_c18 treeR3_76_c19

private theorem treeR3_76_n16_ok :
    checkRungR3Tree76 154 222 45 64 1 7 treeR3_76_n16 = true := by
  unfold treeR3_76_n16 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 1) = 45 by rfl, show min 222 (605 - 7 * 45) = 222 by rfl,
    show min 64 ((605 - max 154 1) / 7) = 64 by rfl, show min 7 (64 / 3) = 7 by rfl,
    show max 154 (max 1 ((45 - 7 + 1) / 2)) = 154 by rfl]
  rw [treeR3_76_c18_ok, treeR3_76_c19_ok]; rfl

private def treeR3_76_n17 : RungNoAncTree := .splitB 222 treeR3_76_n16 treeR3_76_c20

private theorem treeR3_76_n17_ok :
    checkRungR3Tree76 154 290 45 64 1 7 treeR3_76_n17 = true := by
  unfold treeR3_76_n17 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 1) = 45 by rfl, show min 290 (605 - 7 * 45) = 290 by rfl,
    show min 64 ((605 - max 154 1) / 7) = 64 by rfl, show min 7 (64 / 3) = 7 by rfl,
    show max 154 (max 1 ((45 - 7 + 1) / 2)) = 154 by rfl]
  rw [treeR3_76_n16_ok, treeR3_76_c20_ok]; rfl

private def treeR3_76_n18 : RungNoAncTree := .splitB 187 treeR3_76_c22 treeR3_76_c23

private theorem treeR3_76_n18_ok :
    checkRungR3Tree76 154 220 55 64 8 11 treeR3_76_n18 = true := by
  unfold treeR3_76_n18 checkRungR3Tree76; dsimp only
  rw [show max 55 (3 * 8) = 55 by rfl, show min 220 (605 - 7 * 55) = 220 by rfl,
    show min 64 ((605 - max 154 1) / 7) = 64 by rfl, show min 11 (64 / 3) = 11 by rfl,
    show max 154 (max 1 ((55 - 11 + 1) / 2)) = 154 by rfl]
  rw [treeR3_76_c22_ok, treeR3_76_c23_ok]; rfl

private def treeR3_76_n19 : RungNoAncTree := .splitJ 59 treeR3_76_c24 treeR3_76_c25

private theorem treeR3_76_n19_ok :
    checkRungR3Tree76 154 187 55 64 12 14 treeR3_76_n19 = true := by
  unfold treeR3_76_n19 checkRungR3Tree76; dsimp only
  rw [show max 55 (3 * 12) = 55 by rfl, show min 187 (605 - 7 * 55) = 187 by rfl,
    show min 64 ((605 - max 154 1) / 7) = 64 by rfl, show min 14 (64 / 3) = 14 by rfl,
    show max 154 (max 1 ((55 - 14 + 1) / 2)) = 154 by rfl]
  rw [treeR3_76_c24_ok, treeR3_76_c25_ok]; rfl

private def treeR3_76_n20 : RungNoAncTree := .splitB 187 treeR3_76_n19 treeR3_76_c26

private theorem treeR3_76_n20_ok :
    checkRungR3Tree76 154 220 55 64 12 14 treeR3_76_n20 = true := by
  unfold treeR3_76_n20 checkRungR3Tree76; dsimp only
  rw [show max 55 (3 * 12) = 55 by rfl, show min 220 (605 - 7 * 55) = 220 by rfl,
    show min 64 ((605 - max 154 1) / 7) = 64 by rfl, show min 14 (64 / 3) = 14 by rfl,
    show max 154 (max 1 ((55 - 14 + 1) / 2)) = 154 by rfl]
  rw [treeR3_76_n19_ok, treeR3_76_c26_ok]; rfl

private def treeR3_76_n21 : RungNoAncTree := .splitT 11 treeR3_76_n18 treeR3_76_n20

private theorem treeR3_76_n21_ok :
    checkRungR3Tree76 154 222 55 64 8 14 treeR3_76_n21 = true := by
  unfold treeR3_76_n21 checkRungR3Tree76; dsimp only
  rw [show max 55 (3 * 8) = 55 by rfl, show min 222 (605 - 7 * 55) = 220 by rfl,
    show min 64 ((605 - max 154 1) / 7) = 64 by rfl, show min 14 (64 / 3) = 14 by rfl,
    show max 154 (max 1 ((55 - 14 + 1) / 2)) = 154 by rfl]
  rw [treeR3_76_n18_ok, treeR3_76_n20_ok]; rfl

private def treeR3_76_n22 : RungNoAncTree := .splitJ 54 treeR3_76_c21 treeR3_76_n21

private theorem treeR3_76_n22_ok :
    checkRungR3Tree76 154 222 45 64 8 14 treeR3_76_n22 = true := by
  unfold treeR3_76_n22 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 8) = 45 by rfl, show min 222 (605 - 7 * 45) = 222 by rfl,
    show min 64 ((605 - max 154 1) / 7) = 64 by rfl, show min 14 (64 / 3) = 14 by rfl,
    show max 154 (max 1 ((45 - 14 + 1) / 2)) = 154 by rfl]
  rw [treeR3_76_c21_ok, treeR3_76_n21_ok]; rfl

private def treeR3_76_n23 : RungNoAncTree := .splitB 222 treeR3_76_n22 treeR3_76_c27

private theorem treeR3_76_n23_ok :
    checkRungR3Tree76 154 290 45 64 8 14 treeR3_76_n23 = true := by
  unfold treeR3_76_n23 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 8) = 45 by rfl, show min 290 (605 - 7 * 45) = 290 by rfl,
    show min 64 ((605 - max 154 1) / 7) = 64 by rfl, show min 14 (64 / 3) = 14 by rfl,
    show max 154 (max 1 ((45 - 14 + 1) / 2)) = 154 by rfl]
  rw [treeR3_76_n22_ok, treeR3_76_c27_ok]; rfl

private def treeR3_76_n24 : RungNoAncTree := .splitT 7 treeR3_76_n17 treeR3_76_n23

private theorem treeR3_76_n24_ok :
    checkRungR3Tree76 154 290 45 65 1 14 treeR3_76_n24 = true := by
  unfold treeR3_76_n24 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 1) = 45 by rfl, show min 290 (605 - 7 * 45) = 290 by rfl,
    show min 65 ((605 - max 154 1) / 7) = 64 by rfl, show min 14 (64 / 3) = 14 by rfl,
    show max 154 (max 1 ((45 - 14 + 1) / 2)) = 154 by rfl]
  rw [treeR3_76_n17_ok, treeR3_76_n23_ok]; rfl

private def treeR3_76_n25 : RungNoAncTree := .splitB 153 treeR3_76_n15 treeR3_76_n24

private theorem treeR3_76_n25_ok :
    checkRungR3Tree76 16 290 45 65 1 14 treeR3_76_n25 = true := by
  unfold treeR3_76_n25 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 1) = 45 by rfl, show min 290 (605 - 7 * 45) = 290 by rfl,
    show min 65 ((605 - max 16 1) / 7) = 65 by rfl, show min 14 (65 / 3) = 14 by rfl,
    show max 16 (max 1 ((45 - 14 + 1) / 2)) = 16 by rfl]
  rw [treeR3_76_n15_ok, treeR3_76_n24_ok]; rfl

private def treeR3_76_n26 : RungNoAncTree := .splitB 84 treeR3_76_c29 treeR3_76_c30

private theorem treeR3_76_n26_ok :
    checkRungR3Tree76 26 143 66 84 8 14 treeR3_76_n26 = true := by
  unfold treeR3_76_n26 checkRungR3Tree76; dsimp only
  rw [show max 66 (3 * 8) = 66 by rfl, show min 143 (605 - 7 * 66) = 143 by rfl,
    show min 84 ((605 - max 26 1) / 7) = 82 by rfl, show min 14 (82 / 3) = 14 by rfl,
    show max 26 (max 1 ((66 - 14 + 1) / 2)) = 26 by rfl]
  rw [treeR3_76_c29_ok, treeR3_76_c30_ok]; rfl

private def treeR3_76_n27 : RungNoAncTree := .splitT 7 treeR3_76_c28 treeR3_76_n26

private theorem treeR3_76_n27_ok :
    checkRungR3Tree76 16 290 66 85 1 14 treeR3_76_n27 = true := by
  unfold treeR3_76_n27 checkRungR3Tree76; dsimp only
  rw [show max 66 (3 * 1) = 66 by rfl, show min 290 (605 - 7 * 66) = 143 by rfl,
    show min 85 ((605 - max 16 1) / 7) = 84 by rfl, show min 14 (84 / 3) = 14 by rfl,
    show max 16 (max 1 ((66 - 14 + 1) / 2)) = 26 by rfl]
  rw [treeR3_76_c28_ok, treeR3_76_n26_ok]; rfl

private def treeR3_76_n28 : RungNoAncTree := .splitJ 65 treeR3_76_n25 treeR3_76_n27

private theorem treeR3_76_n28_ok :
    checkRungR3Tree76 9 290 45 86 1 14 treeR3_76_n28 = true := by
  unfold treeR3_76_n28 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 1) = 45 by rfl, show min 290 (605 - 7 * 45) = 290 by rfl,
    show min 86 ((605 - max 9 1) / 7) = 85 by rfl, show min 14 (85 / 3) = 14 by rfl,
    show max 9 (max 1 ((45 - 14 + 1) / 2)) = 16 by rfl]
  rw [treeR3_76_n25_ok, treeR3_76_n27_ok]; rfl

private def treeR3_76_n29 : RungNoAncTree := .splitT 18 treeR3_76_c33 treeR3_76_c34

private theorem treeR3_76_n29_ok :
    checkRungR3Tree76 84 149 56 65 15 21 treeR3_76_n29 = true := by
  unfold treeR3_76_n29 checkRungR3Tree76; dsimp only
  rw [show max 56 (3 * 15) = 56 by rfl, show min 149 (605 - 7 * 56) = 149 by rfl,
    show min 65 ((605 - max 84 1) / 7) = 65 by rfl, show min 21 (65 / 3) = 21 by rfl,
    show max 84 (max 1 ((56 - 21 + 1) / 2)) = 84 by rfl]
  rw [treeR3_76_c33_ok, treeR3_76_c34_ok]; rfl

private def treeR3_76_n30 : RungNoAncTree := .splitB 83 treeR3_76_c32 treeR3_76_n29

private theorem treeR3_76_n30_ok :
    checkRungR3Tree76 12 149 56 65 15 21 treeR3_76_n30 = true := by
  unfold treeR3_76_n30 checkRungR3Tree76; dsimp only
  rw [show max 56 (3 * 15) = 56 by rfl, show min 149 (605 - 7 * 56) = 149 by rfl,
    show min 65 ((605 - max 12 1) / 7) = 65 by rfl, show min 21 (65 / 3) = 21 by rfl,
    show max 12 (max 1 ((56 - 21 + 1) / 2)) = 18 by rfl]
  rw [treeR3_76_c32_ok, treeR3_76_n29_ok]; rfl

private def treeR3_76_n31 : RungNoAncTree := .splitJ 55 treeR3_76_c31 treeR3_76_n30

private theorem treeR3_76_n31_ok :
    checkRungR3Tree76 9 149 45 65 15 28 treeR3_76_n31 = true := by
  unfold treeR3_76_n31 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 15) = 45 by rfl, show min 149 (605 - 7 * 45) = 149 by rfl,
    show min 65 ((605 - max 9 1) / 7) = 65 by rfl, show min 28 (65 / 3) = 21 by rfl,
    show max 9 (max 1 ((45 - 21 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_c31_ok, treeR3_76_n30_ok]; rfl

private def treeR3_76_n32 : RungNoAncTree := .splitT 18 treeR3_76_c36 treeR3_76_c37

private theorem treeR3_76_n32_ok :
    checkRungR3Tree76 84 143 66 83 15 21 treeR3_76_n32 = true := by
  unfold treeR3_76_n32 checkRungR3Tree76; dsimp only
  rw [show max 66 (3 * 15) = 66 by rfl, show min 143 (605 - 7 * 66) = 143 by rfl,
    show min 83 ((605 - max 84 1) / 7) = 74 by rfl, show min 21 (74 / 3) = 21 by rfl,
    show max 84 (max 1 ((66 - 21 + 1) / 2)) = 84 by rfl]
  rw [treeR3_76_c36_ok, treeR3_76_c37_ok]; rfl

private def treeR3_76_n33 : RungNoAncTree := .splitB 83 treeR3_76_c35 treeR3_76_n32

private theorem treeR3_76_n33_ok :
    checkRungR3Tree76 19 143 66 85 15 21 treeR3_76_n33 = true := by
  unfold treeR3_76_n33 checkRungR3Tree76; dsimp only
  rw [show max 66 (3 * 15) = 66 by rfl, show min 143 (605 - 7 * 66) = 143 by rfl,
    show min 85 ((605 - max 19 1) / 7) = 83 by rfl, show min 21 (83 / 3) = 21 by rfl,
    show max 19 (max 1 ((66 - 21 + 1) / 2)) = 23 by rfl]
  rw [treeR3_76_c35_ok, treeR3_76_n32_ok]; rfl

private def treeR3_76_n34 : RungNoAncTree := .splitT 21 treeR3_76_n33 treeR3_76_c38

private theorem treeR3_76_n34_ok :
    checkRungR3Tree76 9 149 66 85 15 28 treeR3_76_n34 = true := by
  unfold treeR3_76_n34 checkRungR3Tree76; dsimp only
  rw [show max 66 (3 * 15) = 66 by rfl, show min 149 (605 - 7 * 66) = 143 by rfl,
    show min 85 ((605 - max 9 1) / 7) = 85 by rfl, show min 28 (85 / 3) = 28 by rfl,
    show max 9 (max 1 ((66 - 28 + 1) / 2)) = 19 by rfl]
  rw [treeR3_76_n33_ok, treeR3_76_c38_ok]; rfl

private def treeR3_76_n35 : RungNoAncTree := .splitJ 65 treeR3_76_n31 treeR3_76_n34

private theorem treeR3_76_n35_ok :
    checkRungR3Tree76 9 149 45 85 15 28 treeR3_76_n35 = true := by
  unfold treeR3_76_n35 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 15) = 45 by rfl, show min 149 (605 - 7 * 45) = 149 by rfl,
    show min 85 ((605 - max 9 1) / 7) = 85 by rfl, show min 28 (85 / 3) = 28 by rfl,
    show max 9 (max 1 ((45 - 28 + 1) / 2)) = 9 by rfl]
  rw [treeR3_76_n31_ok, treeR3_76_n34_ok]; rfl

private def treeR3_76_n36 : RungNoAncTree := .splitB 220 treeR3_76_c39 treeR3_76_c40

private theorem treeR3_76_n36_ok :
    checkRungR3Tree76 150 290 45 55 15 21 treeR3_76_n36 = true := by
  unfold treeR3_76_n36 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 15) = 45 by rfl, show min 290 (605 - 7 * 45) = 290 by rfl,
    show min 55 ((605 - max 150 1) / 7) = 55 by rfl, show min 21 (55 / 3) = 18 by rfl,
    show max 150 (max 1 ((45 - 18 + 1) / 2)) = 150 by rfl]
  rw [treeR3_76_c39_ok, treeR3_76_c40_ok]; rfl

private def treeR3_76_n37 : RungNoAncTree := .splitB 181 treeR3_76_c41 treeR3_76_c42

private theorem treeR3_76_n37_ok :
    checkRungR3Tree76 150 213 56 60 15 18 treeR3_76_n37 = true := by
  unfold treeR3_76_n37 checkRungR3Tree76; dsimp only
  rw [show max 56 (3 * 15) = 56 by rfl, show min 213 (605 - 7 * 56) = 213 by rfl,
    show min 60 ((605 - max 150 1) / 7) = 60 by rfl, show min 18 (60 / 3) = 18 by rfl,
    show max 150 (max 1 ((56 - 18 + 1) / 2)) = 150 by rfl]
  rw [treeR3_76_c41_ok, treeR3_76_c42_ok]; rfl

private def treeR3_76_n38 : RungNoAncTree := .splitJ 60 treeR3_76_n37 treeR3_76_c43

private theorem treeR3_76_n38_ok :
    checkRungR3Tree76 150 213 56 65 15 18 treeR3_76_n38 = true := by
  unfold treeR3_76_n38 checkRungR3Tree76; dsimp only
  rw [show max 56 (3 * 15) = 56 by rfl, show min 213 (605 - 7 * 56) = 213 by rfl,
    show min 65 ((605 - max 150 1) / 7) = 65 by rfl, show min 18 (65 / 3) = 18 by rfl,
    show max 150 (max 1 ((56 - 18 + 1) / 2)) = 150 by rfl]
  rw [treeR3_76_n37_ok, treeR3_76_c43_ok]; rfl

private def treeR3_76_n39 : RungNoAncTree := .splitJ 61 treeR3_76_c44 treeR3_76_c45

private theorem treeR3_76_n39_ok :
    checkRungR3Tree76 150 213 56 65 19 21 treeR3_76_n39 = true := by
  unfold treeR3_76_n39 checkRungR3Tree76; dsimp only
  rw [show max 56 (3 * 19) = 57 by rfl, show min 213 (605 - 7 * 57) = 206 by rfl,
    show min 65 ((605 - max 150 1) / 7) = 65 by rfl, show min 21 (65 / 3) = 21 by rfl,
    show max 150 (max 1 ((57 - 21 + 1) / 2)) = 150 by rfl]
  rw [treeR3_76_c44_ok, treeR3_76_c45_ok]; rfl

private def treeR3_76_n40 : RungNoAncTree := .splitT 18 treeR3_76_n38 treeR3_76_n39

private theorem treeR3_76_n40_ok :
    checkRungR3Tree76 150 290 56 65 15 21 treeR3_76_n40 = true := by
  unfold treeR3_76_n40 checkRungR3Tree76; dsimp only
  rw [show max 56 (3 * 15) = 56 by rfl, show min 290 (605 - 7 * 56) = 213 by rfl,
    show min 65 ((605 - max 150 1) / 7) = 65 by rfl, show min 21 (65 / 3) = 21 by rfl,
    show max 150 (max 1 ((56 - 21 + 1) / 2)) = 150 by rfl]
  rw [treeR3_76_n38_ok, treeR3_76_n39_ok]; rfl

private def treeR3_76_n41 : RungNoAncTree := .splitJ 55 treeR3_76_n36 treeR3_76_n40

private theorem treeR3_76_n41_ok :
    checkRungR3Tree76 150 290 45 85 15 28 treeR3_76_n41 = true := by
  unfold treeR3_76_n41 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 15) = 45 by rfl, show min 290 (605 - 7 * 45) = 290 by rfl,
    show min 85 ((605 - max 150 1) / 7) = 65 by rfl, show min 28 (65 / 3) = 21 by rfl,
    show max 150 (max 1 ((45 - 21 + 1) / 2)) = 150 by rfl]
  rw [treeR3_76_n36_ok, treeR3_76_n40_ok]; rfl

private def treeR3_76_n42 : RungNoAncTree := .splitB 149 treeR3_76_n35 treeR3_76_n41

private theorem treeR3_76_n42_ok :
    checkRungR3Tree76 9 290 45 86 15 28 treeR3_76_n42 = true := by
  unfold treeR3_76_n42 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 15) = 45 by rfl, show min 290 (605 - 7 * 45) = 290 by rfl,
    show min 86 ((605 - max 9 1) / 7) = 85 by rfl, show min 28 (85 / 3) = 28 by rfl,
    show max 9 (max 1 ((45 - 28 + 1) / 2)) = 9 by rfl]
  rw [treeR3_76_n35_ok, treeR3_76_n41_ok]; rfl

private def treeR3_76_n43 : RungNoAncTree := .splitT 14 treeR3_76_n28 treeR3_76_n42

private theorem treeR3_76_n43_ok :
    checkRungR3Tree76 1 292 45 86 1 28 treeR3_76_n43 = true := by
  unfold treeR3_76_n43 checkRungR3Tree76; dsimp only
  rw [show max 45 (3 * 1) = 45 by rfl, show min 292 (605 - 7 * 45) = 290 by rfl,
    show min 86 ((605 - max 1 1) / 7) = 86 by rfl, show min 28 (86 / 3) = 28 by rfl,
    show max 1 (max 1 ((45 - 28 + 1) / 2)) = 9 by rfl]
  rw [treeR3_76_n28_ok, treeR3_76_n42_ok]; rfl

private def treeR3_76_n44 : RungNoAncTree := .splitJ 44 treeR3_76_n11 treeR3_76_n43

private theorem treeR3_76_n44_ok :
    checkRungR3Tree76 1 292 3 86 1 28 treeR3_76_n44 = true := by
  unfold treeR3_76_n44 checkRungR3Tree76; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 292 (605 - 7 * 3) = 292 by rfl,
    show min 86 ((605 - max 1 1) / 7) = 86 by rfl, show min 28 (86 / 3) = 28 by rfl,
    show max 1 (max 1 ((3 - 28 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n11_ok, treeR3_76_n43_ok]; rfl

private def treeR3_76_n45 : RungNoAncTree := .splitB 292 treeR3_76_n44 treeR3_76_c46

private theorem treeR3_76_n45_ok :
    checkRungR3Tree76 1 584 3 86 1 28 treeR3_76_n45 = true := by
  unfold treeR3_76_n45 checkRungR3Tree76; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 584 (605 - 7 * 3) = 584 by rfl,
    show min 86 ((605 - max 1 1) / 7) = 86 by rfl, show min 28 (86 / 3) = 28 by rfl,
    show max 1 (max 1 ((3 - 28 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n44_ok, treeR3_76_c46_ok]; rfl

def treeR3_zeroAnc_76 : RungNoAncTree := treeR3_76_n45

theorem treeR3_zeroAnc_76_ok :
    checkRungR3Tree76 1 584 3 86 1 28 treeR3_zeroAnc_76 = true :=
  treeR3_76_n45_ok

private theorem r3_76_leaf_1 : row3R3Cost 74 12 ≤ 1320000000000 * 15 := by decide +kernel
private theorem r3_76_leaf_2 : row3R3Cost 148 12 ≤ 1320000000000 * 89 := by decide +kernel
private theorem r3_76_leaf_3 : row3R3Cost 148 23 ≤ 1320000000000 * 98 := by decide +kernel
private theorem r3_76_leaf_4 : row3R3Cost 148 34 ≤ 1320000000000 * 180 := by decide +kernel
private theorem r3_76_leaf_5 : row3R3Cost 148 44 ≤ 1320000000000 * 263 := by decide +kernel
private theorem r3_76_leaf_6 : row3R3Cost 296 23 ≤ 1320000000000 * 163 := by decide +kernel
private theorem r3_76_leaf_7 : row3R3Cost 222 34 ≤ 1320000000000 * 317 := by decide +kernel
private theorem r3_76_leaf_8 : row3R3Cost 222 44 ≤ 1320000000000 * 394 := by decide +kernel
private theorem r3_76_leaf_9 : row3R3Cost 296 34 ≤ 1320000000000 * 391 := by decide +kernel
private theorem r3_76_leaf_10 : row3R3Cost 259 44 ≤ 1320000000000 * 468 := by decide +kernel
private theorem r3_76_leaf_11 : row3R3Cost 296 44 ≤ 1320000000000 * 505 := by decide +kernel
private theorem r3_76_leaf_12 : row3R3Cost 89 54 ≤ 1320000000000 * 338 := by decide +kernel
private theorem r3_76_leaf_13 : row3R3Cost 156 54 ≤ 1320000000000 * 405 := by decide +kernel
private theorem r3_76_leaf_14 : row3R3Cost 92 64 ≤ 1320000000000 * 413 := by decide +kernel
private theorem r3_76_leaf_15 : row3R3Cost 156 59 ≤ 1320000000000 * 478 := by decide +kernel
private theorem r3_76_leaf_16 : row3R3Cost 124 64 ≤ 1320000000000 * 513 := by decide +kernel
private theorem r3_76_leaf_17 : row3R3Cost 140 64 ≤ 1320000000000 * 545 := by decide +kernel
private theorem r3_76_leaf_18 : row3R3Cost 156 64 ≤ 1320000000000 * 561 := by decide +kernel
private theorem r3_76_leaf_19 : row3R3Cost 91 73 ≤ 1320000000000 * 488 := by decide +kernel
private theorem r3_76_leaf_20 : row3R3Cost 87 81 ≤ 1320000000000 * 555 := by decide +kernel
private theorem r3_76_leaf_21 : row3R3Cost 121 69 ≤ 1320000000000 * 547 := by decide +kernel
private theorem r3_76_leaf_22 : row3R3Cost 115 73 ≤ 1320000000000 * 582 := by decide +kernel
private theorem r3_76_leaf_23 : row3R3Cost 136 67 ≤ 1320000000000 * 577 := by decide +kernel
private theorem r3_76_leaf_24 : row3R3Cost 150 66 ≤ 1320000000000 * 592 := by decide +kernel
private theorem r3_76_leaf_25 : row3R3Cost 129 69 ≤ 1320000000000 * 598 := by decide +kernel
private theorem r3_76_leaf_26 : row3R3Cost 190 54 ≤ 1320000000000 * 472 := by decide +kernel
private theorem r3_76_leaf_27 : row3R3Cost 223 49 ≤ 1320000000000 * 506 := by decide +kernel
private theorem r3_76_leaf_28 : row3R3Cost 207 54 ≤ 1320000000000 * 541 := by decide +kernel
private theorem r3_76_leaf_29 : row3R3Cost 223 54 ≤ 1320000000000 * 558 := by decide +kernel
private theorem r3_76_leaf_30 : row3R3Cost 257 49 ≤ 1320000000000 * 539 := by decide +kernel
private theorem r3_76_leaf_31 : row3R3Cost 239 52 ≤ 1320000000000 * 574 := by decide +kernel
private theorem r3_76_leaf_32 : row3R3Cost 234 54 ≤ 1320000000000 * 595 := by decide +kernel
private theorem r3_76_leaf_33 : row3R3Cost 255 52 ≤ 1320000000000 * 590 := by decide +kernel
private theorem r3_76_leaf_34 : row3R3Cost 274 49 ≤ 1320000000000 * 573 := by decide +kernel
private theorem r3_76_leaf_35 : row3R3Cost 290 47 ≤ 1320000000000 * 590 := by decide +kernel
private theorem r3_76_leaf_36 : row3R3Cost 172 59 ≤ 1320000000000 * 542 := by decide +kernel
private theorem r3_76_leaf_37 : row3R3Cost 188 57 ≤ 1320000000000 * 558 := by decide +kernel
private theorem r3_76_leaf_38 : row3R3Cost 188 59 ≤ 1320000000000 * 579 := by decide +kernel
private theorem r3_76_leaf_39 : row3R3Cost 204 57 ≤ 1320000000000 * 574 := by decide +kernel
private theorem r3_76_leaf_40 : row3R3Cost 199 59 ≤ 1320000000000 * 595 := by decide +kernel
private theorem r3_76_leaf_41 : row3R3Cost 212 57 ≤ 1320000000000 * 590 := by decide +kernel
private theorem r3_76_leaf_42 : row3R3Cost 220 56 ≤ 1320000000000 * 598 := by decide +kernel
private theorem r3_76_leaf_43 : row3R3Cost 171 62 ≤ 1320000000000 * 577 := by decide +kernel
private theorem r3_76_leaf_44 : row3R3Cost 185 61 ≤ 1320000000000 * 592 := by decide +kernel
private theorem r3_76_leaf_45 : row3R3Cost 164 64 ≤ 1320000000000 * 598 := by decide +kernel
private theorem r3_76_leaf_46 : row3R3Cost 444 23 ≤ 1320000000000 * 311 := by decide +kernel
private theorem r3_76_leaf_47 : row3R3Cost 591 22 ≤ 1320000000000 * 459 := by decide +kernel
private theorem r3_76_leaf_48 : row3R3Cost 437 34 ≤ 1320000000000 * 465 := by decide +kernel
private theorem r3_76_leaf_49 : row3R3Cost 360 39 ≤ 1320000000000 * 542 := by decide +kernel
private theorem r3_76_leaf_50 : row3R3Cost 325 44 ≤ 1320000000000 * 577 := by decide +kernel

theorem row3R3_tile_76 {b j : ℕ}
    (hj2 : 2 ≤ j) (hj2b : j ≤ 2 * b) (hw : b + 7 * j ≤ 605) :
    ∃ b1 j1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ b1 ≤ 591 ∧ j1 ≤ 86 ∧
      row3R3Cost b1 j1 ≤ 1320000000000 * (b + 7 * j) := by
  by_cases h_b296 : b ≤ 296
  ·
    by_cases h_j44 : j ≤ 44
    ·
      by_cases h_b148 : b ≤ 148
      ·
        by_cases h_j23 : j ≤ 23
        ·
          by_cases h_j12 : j ≤ 12
          ·
            by_cases h_b74 : b ≤ 74
            ·
              exact ⟨74, 12, by omega, by omega, by omega, by omega, r3_76_leaf_1.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨148, 12, by omega, by omega, by omega, by omega, r3_76_leaf_2.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            exact ⟨148, 23, by omega, by omega, by omega, by omega, r3_76_leaf_3.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_j34 : j ≤ 34
          ·
            exact ⟨148, 34, by omega, by omega, by omega, by omega, r3_76_leaf_4.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            exact ⟨148, 44, by omega, by omega, by omega, by omega, r3_76_leaf_5.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_j23 : j ≤ 23
        ·
          exact ⟨296, 23, by omega, by omega, by omega, by omega, r3_76_leaf_6.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b222 : b ≤ 222
          ·
            by_cases h_j34 : j ≤ 34
            ·
              exact ⟨222, 34, by omega, by omega, by omega, by omega, r3_76_leaf_7.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨222, 44, by omega, by omega, by omega, by omega, r3_76_leaf_8.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_j34 : j ≤ 34
            ·
              exact ⟨296, 34, by omega, by omega, by omega, by omega, r3_76_leaf_9.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b259 : b ≤ 259
              ·
                exact ⟨259, 44, by omega, by omega, by omega, by omega, r3_76_leaf_10.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨296, 44, by omega, by omega, by omega, by omega, r3_76_leaf_11.trans (Nat.mul_le_mul_left _ (by omega))⟩
    ·
      by_cases h_b156 : b ≤ 156
      ·
        by_cases h_j64 : j ≤ 64
        ·
          by_cases h_j54 : j ≤ 54
          ·
            by_cases h_b89 : b ≤ 89
            ·
              exact ⟨89, 54, by omega, by omega, by omega, by omega, r3_76_leaf_12.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨156, 54, by omega, by omega, by omega, by omega, r3_76_leaf_13.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b92 : b ≤ 92
            ·
              exact ⟨92, 64, by omega, by omega, by omega, by omega, r3_76_leaf_14.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_j59 : j ≤ 59
              ·
                exact ⟨156, 59, by omega, by omega, by omega, by omega, r3_76_leaf_15.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b124 : b ≤ 124
                ·
                  exact ⟨124, 64, by omega, by omega, by omega, by omega, r3_76_leaf_16.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_b140 : b ≤ 140
                  ·
                    exact ⟨140, 64, by omega, by omega, by omega, by omega, r3_76_leaf_17.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨156, 64, by omega, by omega, by omega, by omega, r3_76_leaf_18.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b91 : b ≤ 91
          ·
            by_cases h_j73 : j ≤ 73
            ·
              exact ⟨91, 73, by omega, by omega, by omega, by omega, r3_76_leaf_19.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨87, 81, by omega, by omega, by omega, by omega, r3_76_leaf_20.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b121 : b ≤ 121
            ·
              by_cases h_j69 : j ≤ 69
              ·
                exact ⟨121, 69, by omega, by omega, by omega, by omega, r3_76_leaf_21.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨115, 73, by omega, by omega, by omega, by omega, r3_76_leaf_22.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_j67 : j ≤ 67
              ·
                by_cases h_b136 : b ≤ 136
                ·
                  exact ⟨136, 67, by omega, by omega, by omega, by omega, r3_76_leaf_23.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨150, 66, by omega, by omega, by omega, by omega, r3_76_leaf_24.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨129, 69, by omega, by omega, by omega, by omega, r3_76_leaf_25.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_j54 : j ≤ 54
        ·
          by_cases h_b223 : b ≤ 223
          ·
            by_cases h_b190 : b ≤ 190
            ·
              exact ⟨190, 54, by omega, by omega, by omega, by omega, r3_76_leaf_26.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_j49 : j ≤ 49
              ·
                exact ⟨223, 49, by omega, by omega, by omega, by omega, r3_76_leaf_27.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b207 : b ≤ 207
                ·
                  exact ⟨207, 54, by omega, by omega, by omega, by omega, r3_76_leaf_28.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨223, 54, by omega, by omega, by omega, by omega, r3_76_leaf_29.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b257 : b ≤ 257
            ·
              by_cases h_j49 : j ≤ 49
              ·
                exact ⟨257, 49, by omega, by omega, by omega, by omega, r3_76_leaf_30.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b239 : b ≤ 239
                ·
                  by_cases h_j52 : j ≤ 52
                  ·
                    exact ⟨239, 52, by omega, by omega, by omega, by omega, r3_76_leaf_31.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨234, 54, by omega, by omega, by omega, by omega, r3_76_leaf_32.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨255, 52, by omega, by omega, by omega, by omega, r3_76_leaf_33.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b274 : b ≤ 274
              ·
                exact ⟨274, 49, by omega, by omega, by omega, by omega, r3_76_leaf_34.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨290, 47, by omega, by omega, by omega, by omega, r3_76_leaf_35.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_j59 : j ≤ 59
          ·
            by_cases h_b188 : b ≤ 188
            ·
              by_cases h_b172 : b ≤ 172
              ·
                exact ⟨172, 59, by omega, by omega, by omega, by omega, r3_76_leaf_36.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_j57 : j ≤ 57
                ·
                  exact ⟨188, 57, by omega, by omega, by omega, by omega, r3_76_leaf_37.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨188, 59, by omega, by omega, by omega, by omega, r3_76_leaf_38.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b204 : b ≤ 204
              ·
                by_cases h_j57 : j ≤ 57
                ·
                  exact ⟨204, 57, by omega, by omega, by omega, by omega, r3_76_leaf_39.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨199, 59, by omega, by omega, by omega, by omega, r3_76_leaf_40.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b212 : b ≤ 212
                ·
                  exact ⟨212, 57, by omega, by omega, by omega, by omega, r3_76_leaf_41.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨220, 56, by omega, by omega, by omega, by omega, r3_76_leaf_42.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_j62 : j ≤ 62
            ·
              by_cases h_b171 : b ≤ 171
              ·
                exact ⟨171, 62, by omega, by omega, by omega, by omega, r3_76_leaf_43.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨185, 61, by omega, by omega, by omega, by omega, r3_76_leaf_44.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨164, 64, by omega, by omega, by omega, by omega, r3_76_leaf_45.trans (Nat.mul_le_mul_left _ (by omega))⟩
  ·
    by_cases h_j23 : j ≤ 23
    ·
      by_cases h_b444 : b ≤ 444
      ·
        exact ⟨444, 23, by omega, by omega, by omega, by omega, r3_76_leaf_46.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        exact ⟨591, 22, by omega, by omega, by omega, by omega, r3_76_leaf_47.trans (Nat.mul_le_mul_left _ (by omega))⟩
    ·
      by_cases h_j34 : j ≤ 34
      ·
        exact ⟨437, 34, by omega, by omega, by omega, by omega, r3_76_leaf_48.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_j39 : j ≤ 39
        ·
          exact ⟨360, 39, by omega, by omega, by omega, by omega, r3_76_leaf_49.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          exact ⟨325, 44, by omega, by omega, by omega, by omega, r3_76_leaf_50.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem b500_we_24K1_76_ok :
    checkFactorFailBox4Weff 32160 13920 4320 500 3 1 1911342284634230
      (layerNeed24000_6976 - 1 * 1911342284634230) 1 340 = true := by
  decide +kernel

end Koala6978.Jet4.Subcase2bBudgetsR3_76
