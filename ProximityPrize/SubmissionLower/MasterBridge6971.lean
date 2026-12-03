import ProximityPrize.SubmissionLower.ScalarBound6971
import ProximityPrize.SubmissionLower.RefinedThin6971
import ProximityPrize.SubmissionLower.Anchor6971
import ProximityPrize.SubmissionLower.RankStep6971
import ProximityPrize.SubmissionLower.Far6971Geometry

set_option autoImplicit false
set_option Elab.async false

/-!
# Master Closing Reduction for `ProtocolClaim 6971 194 617` (`A = 179,720`, `H = 33,775`)

Combines:
1. Unconditional scalar list bound `57,521,652,379,574` (`ScalarList6971`),
2. Query score & cell bridge `Protocol6971` / `ScalarBound6971`,
3. Overhead-dependent anchor normalization `RefinedThin6971.from_direction` + `Anchor6971`,
   which halves the anchor exception reserve for positive-overhead models, freeing
   `+35.98T` (`h ≥ 1`), `+38.46T` (`h ≥ 2330`), and `+38.73T` (`h ≥ 2580`) of mark budget,
4. Nonpositive-overhead discharge via `P1.anchored_list_count`,
5. Complete Rank 1–4 specialization `Koala6971.RankStep.rank_direction_step` (`RankStep6971`),
6. Complete Far window `[2580, 33775]` count `Research6969.Far6971TerminalCount.count` (`Far6971Geometry`),

to reduce `ProximityPrize.Benchmark.ProtocolClaim 6971 194 617` cleanly to ONLY:
- `LowWindow2329` (`1 ≤ M.overhead ≤ 2329 → Γ.card ≤ 274,815,260,609,362,299`),
- `MiddleWindow2579` (`2330 ≤ M.overhead ≤ 2579 → Γ.card ≤ 274,817,742,882,356,744`).
-/

namespace Koala6971.Closing

open Koala6971.Protocol (MarkBound claim_of_marks)
open Koala6971Front
open Koala6971Direction (Direction)
open Koala6971Normalize (from_direction)
open ProximityPrize.Benchmark

noncomputable section

abbrev mcaCap : ℕ := 274923206459015513
abbrev rankFee : ℕ := 71964609823223
abbrev fullAnchorFee : ℕ := 71964610104271

abbrev lowBudget : ℕ := 274815260609362299
abbrev midBudget : ℕ := 274817742882356744
abbrev farBudget : ℕ := 274818009220660869

/-- Rank 1–4 reduction at `A = 179,720`: either `Γ.card ≤ mcaCap`, or after discarding
at most `rankFee` rank-exceptional slopes, the remaining normal slopes admit a
`Direction u D` whose bad marks avoid `D`. -/
def RankDirectionStep : Prop :=
  ∀ (u : Words) (Γ : Finset K),
    (∀ γ ∈ Γ, Nonempty (P1.BadMarkAt agreement u γ)) →
    Γ.card ≤ mcaCap ∨
      ∃ (D : Finset I) (F : Direction u D) (N : Finset K),
        N ⊆ Γ ∧ Γ.card ≤ N.card + rankFee ∧
        ∀ γ ∈ N, ∃ m : BadMark u γ, Disjoint m.support D

/-- Low height window `1 ≤ M.overhead ≤ 2329` with the `w = 1` anchor reserve (`+35.98T`). -/
def LowWindow2329 : Prop :=
  ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
    AnchoredFamily M Γ → 1 ≤ M.overhead → M.overhead ≤ 2329 → Γ.card ≤ lowBudget

/-- Shifted middle height window `2330 ≤ M.overhead ≤ 2579` with the `w = 2330` anchor reserve (`+38.46T`). -/
def MiddleWindow2579 : Prop :=
  ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
    AnchoredFamily M Γ → 2330 ≤ M.overhead → M.overhead ≤ 2579 → Γ.card ≤ midBudget

/-- Far height window `2580 ≤ M.overhead ≤ 33775` with the `w = 2580` anchor reserve (`+38.73T`). -/
def FarWindow33775 : Prop :=
  ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
    AnchoredFamily M Γ → 2580 ≤ M.overhead → M.overhead ≤ 33775 → Γ.card ≤ farBudget

private theorem low_reserve_budget :
    lowBudget + (2130706433 * ((33775 - 1) / 2) + 33775 + 262144 + 1) + rankFee ≤ mcaCap := by
  decide

private theorem mid_reserve_budget :
    midBudget + (2130706433 * ((33775 - 2330) / 2) + 33775 + 262144 + 1) + rankFee ≤ mcaCap := by
  decide

private theorem far_reserve_budget :
    farBudget + (2130706433 * ((33775 - 2580) / 2) + 33775 + 262144 + 1) + rankFee ≤ mcaCap := by
  decide

private theorem nonpos_reserve_budget :
    57521652379574 + fullAnchorFee + rankFee ≤ mcaCap := by
  decide

private theorem cheap_anchor_budget :
    fullAnchorFee + rankFee ≤ mcaCap := by
  decide

/-- Verified Rank 1–4 direction step at `A = 179,720`, `H = 33,775`. -/
theorem rank_direction_step : RankDirectionStep :=
  Koala6971.RankStep.rank_direction_step

/-- Verified far-height window `2580 ≤ M.overhead ≤ 33775` (`Γ.card ≤ 272e15 ≤ farBudget`). -/
theorem far_window_33775 : FarWindow33775 := by
  intro u D M Γ hF hlo hhi
  exact (Research6969.Far6971TerminalCount.count M hF hlo hhi).trans (by decide)

/-- Closing reduction from a `Direction` and three height windows to the global `mcaCap`. -/
theorem mark_bound_of_three_windows
    (hRank : RankDirectionStep)
    (hLow : LowWindow2329)
    (hMid : MiddleWindow2579)
    (hFar : FarWindow33775) :
    MarkBound mcaCap := by
  intro u Γ hΓ
  rcases hRank u Γ hΓ with hDone | ⟨D, F, N, _, hNcard, hNavoid⟩
  · exact hDone
  · rcases from_direction F N hNavoid with hSmall | ⟨book, hbookSub, hbookFull, M, ⟨hFam⟩, hbookOver⟩
    · exact (hNcard.trans (Nat.add_le_add_right hSmall rankFee)).trans cheap_anchor_budget
    · have hpart : (N \ book).card + book.card = N.card :=
        Finset.card_sdiff_add_card_eq_card hbookSub
      have htotal : Γ.card ≤ (N \ book).card + book.card + rankFee := by
        omega
      have hwmax : M.overhead ≤ (heightCap : ℤ) := by
        have hh := M.height_bound
        change (M.E.natDegree : ℤ) - M.factor.natDegree - amplitudeDegree M.A₀ M.A₁ ≤ heightCap
        omega
      by_cases hw0 : M.overhead ≤ 0
      · have hList : (N \ book).card ≤ 57521652379574 :=
          P1.anchored_list_count Koala6971.ProfileList.scalar_list M (N \ book) hFam hw0
        exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hList hbookFull) rankFee)).trans
          nonpos_reserve_budget
      · by_cases hwLow : M.overhead ≤ 2329
        · have hCard := hLow u D M (N \ book) hFam (by omega) hwLow
          have hBook := hbookOver 1 (by omega)
          exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
            low_reserve_budget
        · by_cases hwMid : M.overhead ≤ 2579
          · have hCard := hMid u D M (N \ book) hFam (by omega) hwMid
            have hBook := hbookOver 2330 (by omega)
            exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
              mid_reserve_budget
          · have hCard := hFar u D M (N \ book) hFam (by omega) hwmax
            have hBook := hbookOver 2580 (by omega)
            exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
              far_reserve_budget

/-- End-to-end conditional proof of `ProtocolClaim 6971 194 617` from `RankDirectionStep`
and the three positive-overhead windows `[1, 2329]`, `[2330, 2579]`, `[2580, 33775]`. -/
theorem protocol_of_three_windows
    (hRank : RankDirectionStep)
    (hLow : LowWindow2329)
    (hMid : MiddleWindow2579)
    (hFar : FarWindow33775) :
    ProtocolClaim 6971 194 617 :=
  claim_of_marks (mark_bound_of_three_windows hRank hLow hMid hFar)

/-- End-to-end reduction discharging `RankDirectionStep` and `FarWindow33775` unconditionally,
leaving ONLY `LowWindow2329` and `MiddleWindow2579` to complete `ProtocolClaim 6971 194 617`. -/
theorem protocol_of_low_and_middle
    (hLow : LowWindow2329)
    (hMid : MiddleWindow2579) :
    ProtocolClaim 6971 194 617 :=
  protocol_of_three_windows rank_direction_step hLow hMid far_window_33775

abbrev midBudget2295 : ℕ := 274817704529640950

/-- Low height window `1 ≤ M.overhead ≤ 2294` with the `w = 1` anchor reserve. -/
def LowWindow2294 : Prop :=
  ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
    AnchoredFamily M Γ → 1 ≤ M.overhead → M.overhead ≤ 2294 → Γ.card ≤ lowBudget

/-- Middle height window `2295 ≤ M.overhead ≤ 2579` with the `w = 2295` anchor reserve. -/
def MiddleWindow2295_2579 : Prop :=
  ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
    AnchoredFamily M Γ → 2295 ≤ M.overhead → M.overhead ≤ 2579 → Γ.card ≤ midBudget2295

private theorem mid2295_reserve_budget :
    midBudget2295 + (2130706433 * ((33775 - 2295) / 2) + 33775 + 262144 + 1) + rankFee ≤ mcaCap := by
  decide

/-- Closing reduction splitting at `2294 / 2295` with the `w = 2295` anchor reserve. -/
theorem mark_bound_of_2294_and_2295
    (hLow : LowWindow2294)
    (hMid : MiddleWindow2295_2579) :
    MarkBound mcaCap := by
  intro u Γ hΓ
  rcases rank_direction_step u Γ hΓ with hDone | ⟨D, F, N, _, hNcard, hNavoid⟩
  · exact hDone
  · rcases from_direction F N hNavoid with hSmall | ⟨book, hbookSub, hbookFull, M, ⟨hFam⟩, hbookOver⟩
    · exact (hNcard.trans (Nat.add_le_add_right hSmall rankFee)).trans cheap_anchor_budget
    · have hpart : (N \ book).card + book.card = N.card :=
        Finset.card_sdiff_add_card_eq_card hbookSub
      have htotal : Γ.card ≤ (N \ book).card + book.card + rankFee := by
        omega
      have hwmax : M.overhead ≤ (heightCap : ℤ) := by
        have hh := M.height_bound
        change (M.E.natDegree : ℤ) - M.factor.natDegree - amplitudeDegree M.A₀ M.A₁ ≤ heightCap
        omega
      by_cases hw0 : M.overhead ≤ 0
      · have hList : (N \ book).card ≤ 57521652379574 :=
          P1.anchored_list_count Koala6971.ProfileList.scalar_list M (N \ book) hFam hw0
        exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hList hbookFull) rankFee)).trans
          nonpos_reserve_budget
      · by_cases hwLow : M.overhead ≤ 2294
        · have hCard := hLow u D M (N \ book) hFam (by omega) hwLow
          have hBook := hbookOver 1 (by omega)
          exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
            low_reserve_budget
        · by_cases hwMid : M.overhead ≤ 2579
          · have hCard := hMid u D M (N \ book) hFam (by omega) hwMid
            have hBook := hbookOver 2295 (by omega)
            exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
              mid2295_reserve_budget
          · have hCard := far_window_33775 u D M (N \ book) hFam (by omega) hwmax
            have hBook := hbookOver 2580 (by omega)
            exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
              far_reserve_budget

/-- End-to-end proof of `ProtocolClaim 6971 194 617` from `[1, 2294]` and `[2295, 2579]`. -/
theorem protocol_of_2294_and_2295
    (hLow : LowWindow2294)
    (hMid : MiddleWindow2295_2579) :
    ProtocolClaim 6971 194 617 :=
  claim_of_marks (mark_bound_of_2294_and_2295 hLow hMid)
#print axioms protocol_of_three_windows
#print axioms protocol_of_low_and_middle

end
end Koala6971.Closing
