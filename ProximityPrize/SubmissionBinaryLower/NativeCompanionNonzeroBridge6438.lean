import Mathlib.Tactic

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option Elab.async false

/-- Closes all four derivative-split subcases of the `A.P ≠ 0` logarithm branch
(`∂ g₁ ≠ 0`, `∂ g₀ = 0`, `∂(f₁/a) = 0`, `∂ w = 0`) against the existing 64.38
companion objective (`275525`). -/
theorem nonzero_log_closed_cases6438
    (t p v z n₀ n₁ a h k e c o r j y u d P fo b Z : ℤ)
    (n0 : 0 ≤ n₀) (n1 : 0 ≤ n₁) (nv : 0 ≤ v)
    (parts : p = n₀ + n₁) (y0 : 0 ≤ y)
    (m8 : a ≤ t) (m9 : h + 2 ≤ t) (m10 : 0 ≤ c)
    (m11 : k + c + 5 ≤ 2 * t) (m12 : 2 * o + c + 3 ≤ 2 * t) (m13 : o = j + 2 * y)
    (m14 : 2097152 - b - 4 * u ≤ 4 * Z) (m15 : 4 * u + 2 * d ≤ j)
    (m29 : 1048576 + o - e + 2 * Z + j - 2 * d ≤ 3 * k + 10 * p - 12 * v + a - z)
    (eCap : 2 * e ≤ 2 * o + a + h + b)
    (splitC : 2 * e - 2 * o - 2 * t + 7 - c ≤ 0 ∨ (e ≤ 2 * o + 2 * c - 2 ∧ e ≤ 2 * a + 4 * r))
    (splitF : b - t + a - 2 * c + 4 ≤ 0 ∨ b ≤ 4 * c - 4)
    (fu : b - t + a - 4 * c + 4 ≤ 0)
    (ss : 4 * (a + r + fo - j - y - t) + 2 * o + c + 7 ≤ 0)
    (bb : 4 * (P + r - y - t) + 2 * o + c + 11 ≤ 0)
    (m27 : 2 * P + j + 1 ≤ a + h)
    (m28 : 2 * (1048576 + o - e) + 2 * Z ≤ 4 * k + P + d + 14 * p - 16 * v)
    (df : d ≤ fo)
    (m30 : 0 ≤ 6 * (k - 4 * v) - 4 * (1048576 + o - e) - 2 * Z + a + 11 * d - 4 * j - z + 28 * p - 6 * n₁ + 3 * P)
    (poles : 2097152 - b - 2 * (fo - d) ≤ 4 * Z ∨ 524288 - r - u ≤ Z)
    (xphi :
      1048576 + 2 * j + 4 * y - e - fo + d ≤ 2 * Z ∨
      (2097152 - b + 4 * y - 2 * (P - d) ≤ 4 * Z ∧ 1048576 - 2 * r + 2 * y - (P - d) ≤ 2 * Z))
    (nzrow : 0 ≤ 14 * (k - 4 * v) - 6 * (1048576 + o - e) - 8 * Z + 3 * a + 4 * d - 2 * j - z + 50 * p - 4 * n₁)
    (refined :
      (0 ≤ (k - 4 * v) - (1048576 + o - e) + a - z + 5 * p + j - 2 * d) ∨
      (0 ≤ (k - 4 * v) - 2 * (1048576 + o - e) + 2 * a - 2 * d + 2 * j + 8 * p - 2 * n₁) ∨
      (z ≤ j - 2 * d) ∨
      (0 ≤ 2 * (k - 4 * v) - 2 * (1048576 + o - e) - 2 * d + 2 * j - 2 * z + 10 * p + 2 * P)) :
    275525 * 1000000 ≤ 1000000 * t + 2486891 * n₀ + 1243347 * n₁ - 1104111 * v - 63522 * z := by
  rcases refined with row | row | row | row
  · -- Case 1: ∂(A.secondG B / B.den) ≠ 0 (min slack +212.56 without xphi)
    rcases splitC with cc | ⟨c2, p2⟩
    · linarith only [n0, nv, parts, m8, m9, m10, m11, m13, m14, m15, m27, m29, fu, m30, nzrow, row, cc]
    · rcases splitF with fa | f2
      · linarith only [n0, nv, parts, m8, m9, m10, m11, m12, m13, m14, m15, m27, m29, m30, nzrow, row, c2, fa]
      · rcases poles with poleA | poleB
        · linarith only [n0, nv, parts, m8, m11, m12, m13, m29, ss, bb, df, m30, nzrow, row, c2, p2, f2, poleA]
        · linarith only [n0, n1, nv, parts, m8, m11, m12, m13, m14, m15, fu, bb, m28, m30, nzrow, row, c2, poleB]
  · -- Case 2: ∂(A.G / A.layer.den) = 0 (min slack +172.98 with xphi on poleB)
    rcases splitC with cc | ⟨c2, p2⟩
    · linarith only [n0, n1, parts, y0, m8, m9, m10, m11, m12, m13, m14, m15, m27, m29, fu, m30, nzrow, row, cc]
    · rcases splitF with fa | f2
      · linarith only [n0, n1, parts, y0, m8, m9, m11, m12, m13, m14, m15, m29, eCap, bb, m30, nzrow, row, c2, p2, fa]
      · rcases poles with poleA | poleB
        · linarith only [n0, n1, nv, parts, y0, m11, m12, m13, m29, fu, ss, df, nzrow, row, c2, p2, f2, poleA]
        · rcases xphi with xphiA | ⟨xphiB1, xphiB2⟩
          · linarith only [n0, n1, nv, parts, y0, m8, m11, m12, m13, m15, m29, ss, df, nzrow, row, c2, poleB, xphiA]
          · linarith only [n0, n1, nv, parts, y0, m8, m11, m12, m13, m29, fu, ss, bb, df, nzrow, row, c2, xphiB1, xphiB2]
  · -- Case 3: ∂(A.layer.next / D.gj 2) = 0 (min slack +5406.96 without xphi)
    rcases splitC with cc | ⟨c2, p2⟩
    · linarith only [n0, n1, nv, parts, m8, m9, m10, m11, m13, m14, m15, fu, m27, m28, m30, row, cc]
    · rcases splitF with fa | f2
      · linarith only [n0, n1, nv, parts, m8, m9, m11, m12, m13, m14, m15, bb, m27, m28, m30, row, c2, p2, fa]
      · rcases poles with poleA | poleB
        · linarith only [n0, n1, nv, parts, m8, m11, m12, m13, ss, bb, m28, m30, row, c2, p2, f2, poleA]
        · linarith only [n0, n1, nv, parts, m8, m10, m11, m12, m13, m14, m15, bb, m28, m30, row, c2, f2, poleB]
  · -- Case 4: ∂ w = 0 (min slack +2084.83 without xphi)
    rcases splitC with cc | ⟨c2, p2⟩
    · linarith only [n0, n1, nv, parts, m8, m9, m10, m11, m13, m14, m15, fu, m27, m30, nzrow, row, cc]
    · rcases splitF with fa | f2
      · linarith only [n0, n1, nv, parts, m8, m9, m11, m12, m13, m14, m15, bb, m27, m30, nzrow, row, c2, p2, fa]
      · rcases poles with poleA | poleB
        · linarith only [n0, nv, parts, m8, m11, m12, m13, ss, bb, m28, df, m30, nzrow, row, c2, p2, f2, poleA]
        · linarith only [n0, n1, nv, parts, m8, m11, m12, m13, m14, m15, bb, m28, m30, nzrow, row, c2, f2, poleB]

/-- On the remaining generic `Reg10` `A.P ≠ 0` logarithm obstruction (all four
derivatives nonzero), the unconditional cross-phi infinity split proves:
1. The tightest integer floor on the existing `Obj2` linear form (`275350`, exact
   LP min `10463334455449 / 38 ≈ 275350.9067`, tightening from `275139` before `xphi`).
2. The isolated fourth-objective inequality with reduced `z` penalty (`-60000*z`,
   threshold `276128`, exact LP min `10492879298359 / 38 ≈ 276128.4026`). -/
theorem nonzero_log_generic_bounds6438
    (t p v z n₀ n₁ a k e c o r j y u d P fo b Z : ℤ)
    (zt : z ≤ t) (n0 : 0 ≤ n₀) (nv : 0 ≤ v)
    (parts : p = n₀ + n₁) (m6 : 0 ≤ u)
    (m8 : a ≤ t) (m10 : 0 ≤ c)
    (m11 : k + c + 5 ≤ 2 * t) (m12 : 2 * o + c + 3 ≤ 2 * t) (m13 : o = j + 2 * y)
    (m14 : 2097152 - b - 4 * u ≤ 4 * Z) (m15 : 4 * u + 2 * d ≤ j)
    (m29 : 1048576 + o - e + 2 * Z + j - 2 * d ≤ 3 * k + 10 * p - 12 * v + a - z)
    (splitC : 2 * e - 2 * o - 2 * t + 7 - c ≤ 0 ∨ (e ≤ 2 * o + 2 * c - 2 ∧ e ≤ 2 * a + 4 * r))
    (splitF : b - t + a - 2 * c + 4 ≤ 0 ∨ b ≤ 4 * c - 4)
    (fu : b - t + a - 4 * c + 4 ≤ 0)
    (ss : 4 * (a + r + fo - j - y - t) + 2 * o + c + 7 ≤ 0)
    (bb : 4 * (P + r - y - t) + 2 * o + c + 11 ≤ 0)
    (df : d ≤ fo)
    (poles : 2097152 - b - 2 * (fo - d) ≤ 4 * Z ∨ 524288 - r - u ≤ Z)
    (xphi :
      1048576 + 2 * j + 4 * y - e - fo + d ≤ 2 * Z ∨
      (2097152 - b + 4 * y - 2 * (P - d) ≤ 4 * Z ∧ 1048576 - 2 * r + 2 * y - (P - d) ≤ 2 * Z))
    (nzrow : 0 ≤ 14 * (k - 4 * v) - 6 * (1048576 + o - e) - 8 * Z + 3 * a + 4 * d - 2 * j - z + 50 * p - 4 * n₁) :
    (275350 * 1000000 ≤ 1000000 * t + 2486891 * n₀ + 1243347 * n₁ - 1104111 * v - 63522 * z) ∧
    (276128 * 1000000 ≤ 1000000 * t + 2486891 * n₀ + 1243347 * n₁ - 1104111 * v - 60000 * z) := by
  constructor
  · rcases splitC with cc | ⟨c2, p2⟩
    · linarith only [zt, n0, nv, parts, m6, m8, m10, m11, m13, m14, m15, m29, fu, nzrow, cc]
    · rcases splitF with fa | f2
      · rcases xphi with xphiA | ⟨xphiB1, xphiB2⟩
        · linarith only [zt, n0, nv, parts, m8, m10, m11, m12, m13, m29, ss, df, nzrow, c2, p2, xphiA]
        · linarith only [zt, n0, nv, parts, m8, m10, m11, m12, m13, m29, ss, bb, df, nzrow, c2, fa, xphiB1, xphiB2]
      · rcases poles with poleA | poleB
        · linarith only [zt, n0, nv, parts, m8, m10, m11, m12, m13, m29, ss, df, nzrow, c2, p2, f2, poleA]
        · rcases xphi with xphiA | ⟨xphiB1, xphiB2⟩
          · linarith only [zt, n0, nv, parts, m10, m11, m12, m13, m15, m29, ss, df, nzrow, c2, p2, poleB, xphiA]
          · linarith only [zt, n0, nv, parts, m8, m10, m11, m12, m13, m29, ss, bb, df, nzrow, c2, f2, xphiB1, xphiB2]
  · rcases splitC with cc | ⟨c2, p2⟩
    · linarith only [zt, n0, nv, parts, m6, m8, m10, m11, m13, m14, m15, m29, fu, nzrow, cc]
    · rcases splitF with fa | f2
      · rcases xphi with xphiA | ⟨xphiB1, xphiB2⟩
        · linarith only [zt, n0, nv, parts, m8, m10, m11, m12, m13, m29, ss, df, nzrow, c2, p2, xphiA]
        · linarith only [zt, n0, nv, parts, m8, m10, m11, m12, m13, m29, ss, bb, df, nzrow, c2, fa, xphiB1, xphiB2]
      · rcases poles with poleA | poleB
        · linarith only [zt, n0, nv, parts, m8, m10, m11, m12, m13, m29, ss, df, nzrow, c2, p2, f2, poleA]
        · rcases xphi with xphiA | ⟨xphiB1, xphiB2⟩
          · linarith only [zt, n0, nv, parts, m10, m11, m12, m13, m15, m29, ss, df, nzrow, c2, p2, poleB, xphiA]
          · linarith only [zt, n0, nv, parts, m8, m10, m11, m12, m13, m29, ss, bb, df, nzrow, c2, f2, xphiB1, xphiB2]

/-- Closes the `product` and `flat` routes of `A.P ≠ 0` against the existing 64.38
companion objective (`275525`). -/
theorem nonzero_product_flat6438
    (t p v z n₀ n₁ a h k e c o r j y u d P fo b Z : ℤ)
    (n0 : 0 ≤ n₀) (n1 : 0 ≤ n₁) (nv : 0 ≤ v)
    (parts : p = n₀ + n₁) (m6 : 0 ≤ u)
    (m8 : a ≤ t) (m9 : h + 2 ≤ t) (m10 : 0 ≤ c)
    (m11 : k + c + 5 ≤ 2 * t) (m12 : 2 * o + c + 3 ≤ 2 * t) (m13 : o = j + 2 * y)
    (m14 : 2097152 - b - 4 * u ≤ 4 * Z) (m15 : 4 * u + 2 * d ≤ j)
    (m26 : 524288 + 4 * v ≤ r + k + 3 * p)
    (m29 : 1048576 + o - e + 2 * Z + j - 2 * d ≤ 3 * k + 10 * p - 12 * v + a - z)
    (splitC : 2 * e - 2 * o - 2 * t + 7 - c ≤ 0 ∨ (e ≤ 2 * o + 2 * c - 2 ∧ e ≤ 2 * a + 4 * r))
    (splitF : b - t + a - 2 * c + 4 ≤ 0 ∨ b ≤ 4 * c - 4)
    (fu : b - t + a - 4 * c + 4 ≤ 0)
    (ss : 4 * (a + r + fo - j - y - t) + 2 * o + c + 7 ≤ 0)
    (bb : 4 * (P + r - y - t) + 2 * o + c + 11 ≤ 0)
    (m27 : 2 * P + j + 1 ≤ a + h)
    (m28 : 2 * (1048576 + o - e) + 2 * Z ≤ 4 * k + P + d + 14 * p - 16 * v)
    (df : d ≤ fo)
    (m30 : 0 ≤ 6 * (k - 4 * v) - 4 * (1048576 + o - e) - 2 * Z + a + 11 * d - 4 * j - z + 28 * p - 6 * n₁ + 3 * P)
    (poles : 2097152 - b - 2 * (fo - d) ≤ 4 * Z ∨ 524288 - r - u ≤ Z)
    (route :
      (0 ≤ 2 * (k - 4 * v) - 8 * d + 5 * j + 8 * p + 2 * P + (b - 2097152)) ∨
      (0 ≤ k - 4 * v - (1048576 + o - e) - d + j - z + 5 * p + P)) :
    275525 * 1000000 ≤ 1000000 * t + 2486891 * n₀ + 1243347 * n₁ - 1104111 * v - 63522 * z := by
  rcases route with nzrow | nzrow
  · rcases splitC with cc | ⟨c2, p2⟩
    · linarith only [n0, n1, nv, parts, m8, m9, m11, m13, m14, m15, m26, m29, fu, bb, m27, nzrow, cc, m30]
    · rcases splitF with fa | f2
      · linarith only [n0, n1, nv, parts, m8, m10, m11, m12, m13, m14, m15, m29, bb, nzrow, c2, p2, fa, m30]
      · rcases poles with poleA | poleB
        · linarith only [n0, n1, nv, parts, m8, m11, m12, m13, m26, m29, fu, ss, bb, nzrow, c2, p2, poleA, m30]
        · linarith only [n0, n1, nv, parts, m8, m10, m11, m12, m13, m15, m29, fu, bb, nzrow, c2, p2, poleB, m30]
  · rcases splitC with cc | ⟨c2, p2⟩
    · linarith only [n0, nv, parts, m6, m8, m9, m10, m11, m14, m15, fu, m27, m28, nzrow, cc, m30]
    · rcases splitF with fa | f2
      · linarith only [n0, nv, parts, m8, m9, m11, m12, m13, m14, m15, ss, bb, m27, m28, df, nzrow, c2, p2, fa, m30]
      · rcases poles with poleA | poleB
        · linarith only [n0, nv, parts, m8, m10, m11, m12, m13, fu, ss, bb, m28, df, nzrow, c2, p2, poleA, m30]
        · linarith only [n0, nv, parts, m8, m9, m10, m11, m12, m13, m15, ss, bb, m27, m28, df, nzrow, c2, p2, poleB, m30]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
