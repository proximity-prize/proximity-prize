import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryDefsA

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

/-!
# Shrunk `c230` Mode-0 Decision-Tree Certificates (`Jet4_Subcase2bAncillaryDefsF`)
-/

namespace Koala6978.Jet4.Subcase2bAncillaryDefs

inductive ShrunkM0Tree where
  | empty
  | leaf
  | splitB (mid : ℕ) (lo hi : ShrunkM0Tree)
  | splitJ (mid : ℕ) (lo hi : ShrunkM0Tree)
  | splitT (mid : ℕ) (lo hi : ShrunkM0Tree)

def checkShrunkM0Tree (c_out : Koala6978.Jet4.Case2C.BJHCap) (lZ rate : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ShrunkM0Tree → Bool
  | b0, b1, j0, j1, t0, t1, .empty =>
    let tj0 := max j0 (3 * t0)
    let tt1 := min t1 (j1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    decide (j1 < tj0 ∨ tt1 < t0 ∨ b1 < tb0)
  | b0, b1, j0, j1, t0, t1, .leaf =>
    let tj0 := max j0 (3 * t0)
    let tt1 := min t1 (j1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    let c1b := max (max 1 (308 - tb0)) (max 1 (129 - tj0))
    let c1j := max 1 (129 - tj0)
    decide (1 ≤ tt1 ∧ 3 * tt1 ≤ j1 ∧
      g230BvpOutCost b1 j1 tt1 (c1b, c1j, 0) 1 c_out lZ c_out lZ ≤ rate * 1000000000 * (tb0 + 7 * tj0))
  | b0, b1, j0, j1, t0, t1, .splitB mid lo hi =>
    checkShrunkM0Tree c_out lZ rate b0 (min b1 mid) j0 j1 t0 t1 lo &&
    checkShrunkM0Tree c_out lZ rate (max b0 (mid + 1)) b1 j0 j1 t0 t1 hi
  | b0, b1, j0, j1, t0, t1, .splitJ mid lo hi =>
    checkShrunkM0Tree c_out lZ rate b0 b1 j0 (min j1 mid) t0 t1 lo &&
    checkShrunkM0Tree c_out lZ rate b0 b1 (max j0 (mid + 1)) j1 t0 t1 hi
  | b0, b1, j0, j1, t0, t1, .splitT mid lo hi =>
    checkShrunkM0Tree c_out lZ rate b0 b1 j0 j1 t0 (min t1 mid) lo &&
    checkShrunkM0Tree c_out lZ rate b0 b1 j0 j1 (max t0 (mid + 1)) t1 hi

theorem checkShrunkM0Tree_sound {c_out : Koala6978.Jet4.Case2C.BJHCap} {lZ rate : ℕ} (tr : ShrunkM0Tree) :
    ∀ b0 b1 j0 j1 t0 t1,
      checkShrunkM0Tree c_out lZ rate b0 b1 j0 j1 t0 t1 tr = true →
      ∀ b j t, 1 ≤ t → 3 * t ≤ j → j - t ≤ 2 * b →
        b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
        ∃ tb0 tb1 tj0 tj1 tt1,
          tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ t ≤ tt1 ∧
          tb1 ≤ b1 ∧ tj1 ≤ j1 ∧ 1 ≤ tt1 ∧ 3 * tt1 ≤ tj1 ∧
          g230BvpOutCost tb1 tj1 tt1 (max (max 1 (308 - tb0)) (max 1 (129 - tj0)), max 1 (129 - tj0), 0) 1 c_out lZ c_out lZ ≤
            rate * 1000000000 * (tb0 + 7 * tj0) := by
  induction tr with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkShrunkM0Tree at hchk; simp only [decide_eq_true_eq] at hchk; omega
  | leaf =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkShrunkM0Tree at hchk; simp only [decide_eq_true_eq] at hchk
    set tj0 := max j0 (3 * t0)
    set tt1 := min t1 (j1 / 3)
    set tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    exact ⟨tb0, b1, tj0, j1, tt1, by omega, hb1, by omega, hj1, by omega, le_rfl, le_rfl, hchk.1, hchk.2.1, hchk.2.2⟩
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkShrunkM0Tree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : b ≤ mid
    · obtain ⟨tb0, tb1, tj0, tj1, tt1, h⟩ := ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hb0 (by omega) hj0 hj1 ht0 ht1'
      exact ⟨tb0, tb1, tj0, tj1, tt1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by omega, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    · obtain ⟨tb0, tb1, tj0, tj1, tt1, h⟩ := ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b (by omega) hb1 hj0 hj1 ht0 ht1'
      exact ⟨tb0, tb1, tj0, tj1, tt1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkShrunkM0Tree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : j ≤ mid
    · obtain ⟨tb0, tb1, tj0, tj1, tt1, h⟩ := ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hb0 hb1 hj0 (by omega) ht0 ht1'
      exact ⟨tb0, tb1, tj0, tj1, tt1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, by omega, h.2.2.2.2.2.2.2⟩
    · obtain ⟨tb0, tb1, tj0, tj1, tt1, h⟩ := ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hb0 hb1 (by omega) hj1 ht0 ht1'
      exact ⟨tb0, tb1, tj0, tj1, tt1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkShrunkM0Tree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : t ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hb0 hb1 hj0 hj1 ht0 (by omega)
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hb0 hb1 hj0 hj1 (by omega) ht1'

def r1m0Tree : ShrunkM0Tree := (.splitJ 43 (.splitB 141 (.splitJ 23 (.splitB 71 (.splitJ 13 (.splitB 36 .leaf .leaf) .leaf) (.splitJ 13 .leaf .leaf)) (.splitB 73 .leaf .leaf)) (.splitJ 23 (.splitJ 13 .leaf .leaf) (.splitB 211 (.splitJ 33 .leaf .leaf) (.splitJ 33 .leaf .leaf)))) (.splitJ 63 (.splitB 146 (.splitB 79 .leaf (.splitJ 53 .leaf .leaf)) (.splitB 214 (.splitJ 53 .leaf .leaf) (.splitJ 53 .leaf (.splitB 248 .leaf .leaf)))) (.splitB 150 (.splitJ 73 (.splitB 85 .leaf .leaf) (.splitB 87 .leaf .leaf)) (.splitJ 73 (.splitB 216 (.splitB 183 .leaf .leaf) (.splitB 249 (.splitJ 68 .leaf .leaf) (.splitJ 68 .leaf .leaf))) (.splitB 216 (.splitB 183 .leaf (.splitJ 78 .leaf .leaf)) (.splitB 249 (.splitJ 78 .leaf (.splitB 233 .leaf .leaf)) (.splitJ 78 (.splitB 265 .leaf .leaf) (.splitB 265 .leaf (.splitJ 81 .leaf .leaf)))))))))
def r2m0Tree : ShrunkM0Tree := (.splitJ 19 (.splitB 71 (.splitJ 11 (.splitB 36 (.splitJ 7 .leaf .leaf) .leaf) (.splitB 37 .leaf .leaf)) (.splitJ 11 .leaf (.splitB 106 .leaf .leaf))) (.splitB 72 (.splitJ 28 (.splitB 39 .leaf .leaf) (.splitB 40 .leaf (.splitJ 32 .leaf .leaf))) (.splitJ 28 (.splitB 107 (.splitJ 24 .leaf .leaf) (.splitJ 24 .leaf .leaf)) (.splitB 107 (.splitJ 32 .leaf (.splitB 90 .leaf .leaf)) (.splitJ 32 (.splitB 124 .leaf .leaf) (.splitB 124 (.splitJ 34 .leaf .leaf) (.splitJ 34 .leaf (.splitB 133 .leaf .leaf))))))))
def r3m0Tree : ShrunkM0Tree := (.splitB 37 (.splitJ 8 (.splitB 19 .leaf .leaf) (.splitB 20 .leaf .leaf)) (.splitJ 8 (.splitB 55 .leaf .leaf) (.splitB 55 .leaf (.splitJ 11 .leaf .leaf))))

theorem r1m0Tree_ok : checkShrunkM0Tree (10667, 4667, 0) 31 124 1 281 3 83 1 27 r1m0Tree = true := by decide +kernel
theorem r2m0Tree_ok : checkShrunkM0Tree (32160, 13920, 0) 23 219 1 141 3 36 1 12 r2m0Tree = true := by decide +kernel
theorem r3m0Tree_ok : checkShrunkM0Tree (32160, 13920, 0) 2 1273 1 73 3 13 1 4 r3m0Tree = true := by decide +kernel

end Koala6978.Jet4.Subcase2bAncillaryDefs
