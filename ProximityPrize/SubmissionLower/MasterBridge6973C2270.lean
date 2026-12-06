import ProximityPrize.SubmissionLower.MasterBridge6973
import ProximityPrize.SubmissionLower.Low6973Below2270

/-!
# 69.73 closing bridge with the low window at ceiling 2270 (C7 / C20)

Same tiling machinery as `MasterBridge6973` (which keeps the ceiling-2269 statements), with
the boundaries moved by one height:

| window | heights | budget | status |
|---|---|---|---|
| low    | `[1, 2270]`      | `windowBudget 1`    | proved here from `Koala6973.LowBelow2270.below_2270` |
| bands  | `[2271, 2371]`   | any `windowBudget w`, `w ≤ M.overhead` | **OPEN**: hypothesis `BandCover2271` |
| middle | `[2372, 2622]`   | `windowBudget 2372` | **OPEN**: hypothesis `MiddleWindow2372_2622` |
| far    | `[2623, 33813]`  | `windowBudget 2623` | proved in `MasterBridge6973` (`Far6973Geometry`) |

The low window needs the C7 reference patch (`Low6969Prices.anchorCutoff` raised by 2331 in
`Z6969Pack0832`, one `.trans (by decide)` in `Z6970H2307OrderExclusions`).
-/

namespace Koala6973.Closing

open Koala6973.Protocol (MarkBound claim_of_marks)
open Koala6973Front
open ProximityPrize.Benchmark

noncomputable section

/-- Window 1 (C7, ceiling 2270): low height window `1 ≤ M.overhead ≤ 2270`. -/
def LowWindow2270 : Prop := WindowBound 1 2270 lowBudget73

/-- Window 2 (OPEN): any cover of `2271 ≤ M.overhead ≤ 2371` by bounds `windowBudget w` with
`w ≤ M.overhead`. -/
def BandCover2271 : Prop :=
  ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
    AnchoredFamily M Γ → 2271 ≤ M.overhead → M.overhead ≤ 2371 →
    ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w

/-- The low window `[1, 2270]` is discharged by the C7 low-window chain. -/
theorem low_window_2270 : LowWindow2270 := by
  intro _ _ M _ F lo hi
  exact Koala6973.LowBelow2270.below_2270 M F lo hi (by decide)

/-- Closing theorem, all three non-far windows as hypotheses. -/
theorem protocol_of_low_bands_middle_2270
    (hLow : LowWindow2270)
    (hBands : BandCover2271)
    (hMid : MiddleWindow2372_2622) :
    ProtocolClaim 6973 423 1345 := by
  apply protocol_of_positive_cover
  intro u D M Γ hFam h1 hTop
  by_cases hA : M.overhead ≤ 2270
  · exact ⟨1, h1, windowBudget_1_eq.symm ▸ hLow u D M Γ hFam h1 hA⟩
  · by_cases hB : M.overhead ≤ 2371
    · exact hBands u D M Γ hFam (by omega) hB
    · exact ⟨2372, by omega, windowBudget_2372_eq.symm ▸ hMid u D M Γ hFam (by omega) hTop⟩

/-- **Main reduction at ceiling 2270**: low `[1, 2270]` and far `[2623, 33813]` proved; the
claim follows from a band cover of `[2271, 2371]` and the middle window `[2372, 2622]`. -/
theorem protocol_of_bands_middle_2270
    (hBands : BandCover2271)
    (hMid : MiddleWindow2372_2622) :
    ProtocolClaim 6973 423 1345 :=
  protocol_of_low_bands_middle_2270 low_window_2270 hBands hMid

/-- Band cover from a single transition window `[2271, 2371]` against `windowBudget 2271`. -/
theorem bandCover2271_of_window
    (hTrans : WindowBound 2271 2371 (windowBudget 2271)) : BandCover2271 := by
  intro u D M Γ hFam hlo hhi
  exact ⟨2271, by omega, hTrans u D M Γ hFam hlo hhi⟩

/-- Band cover from two transition windows `[2271, s - 1]` and `[s, 2371]`. -/
theorem bandCover2271_of_two_windows (s : ℕ)
    (hA : WindowBound 2271 ((s : ℤ) - 1) (windowBudget 2271))
    (hB : WindowBound (s : ℤ) 2371 (windowBudget s)) : BandCover2271 := by
  intro u D M Γ hFam hlo hhi
  by_cases h : M.overhead ≤ (s : ℤ) - 1
  · exact ⟨2271, by omega, hA u D M Γ hFam hlo h⟩
  · exact ⟨s, by omega, hB u D M Γ hFam (by omega) hhi⟩

end

end Koala6973.Closing

#print axioms Koala6973.Closing.low_window_2270
#print axioms Koala6973.Closing.protocol_of_bands_middle_2270
