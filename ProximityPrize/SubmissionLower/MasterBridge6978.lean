import ProximityPrize.SubmissionLower.ScalarBound6978
import ProximityPrize.SubmissionLower.RefinedThin6978
import ProximityPrize.SubmissionLower.Anchor6978
import ProximityPrize.SubmissionLower.RankStep6978
import ProximityPrize.SubmissionLower.Far6978Geometry

set_option autoImplicit false
set_option Elab.async false

/-!
# Master Closing Reduction for `ProtocolClaim 6982 295 937` (`A = 179,613`, `H = 33,989`)

Combines:
1. Unconditional scalar list bound `79,909,217,188,239` (`ScalarList6978`),
2. Query score & cell bridge `Protocol6978` / `ScalarBound6978`,
3. Overhead-dependent anchor normalization `RefinedThin6978.from_direction` + `Anchor6978`,
   which halves the anchor exception reserve for positive-overhead models,
4. Nonpositive-overhead discharge via `P1.anchored_list_count`,
5. Complete Rank 1..4 specialization `Koala6978.RankStep.rank_direction_step` (`RankStep6978`),
6. Complete Far window `[2822, 33989]` count `Research6978.Far6978TerminalCount.count` (`Far6978Geometry`),

to reduce `ProximityPrize.Benchmark.ProtocolClaim 6982 295 937` cleanly to the four
positive-overhead windows inside `[1, 2821]`:
- `LowWindow2387` (`[1, 2387]`, budget `274,792,189,087,788,534`),
- `Band2388Window` (`[2388, 2428]`, budget `274,794,733,151,269,536`),
- `Band2429Window` (`[2429, 2580]`, budget `274,794,775,765,398,196`),
- `Band2581Window` (`[2581, 2821]`, budget `274,794,937,699,087,104`).
-/

namespace Koala6978.Closing

open Koala6978.Protocol (MarkBound claim_of_marks)
open Koala6978Front
open Koala6978Direction (Direction)
open Koala6978Normalize (from_direction)
open ProximityPrize.Benchmark

noncomputable section

abbrev countBudget : ℕ := 274980728111395087
abbrev listCap : ℕ := 79909217188239
abbrev mcaCap : ℕ := 274900818894206848
abbrev rankFee : ℕ := 72420580999778
abbrev fullAnchorFee : ℕ := 72420581281361
abbrev farStart : ℕ := 2822

/-- Overhead-dependent anchor exception reserve for models with `M.overhead ≥ w`. -/
def anchorReserve (w : ℕ) : ℕ :=
  2130706433 * ((33989 - w) / 2) + 33989 + 262144 + 1

/-- Exact mark budget available for a window whose minimum overhead is `w`. -/
def windowBudget (w : ℕ) : ℕ :=
  mcaCap - rankFee - anchorReserve w

abbrev lowBudget78 : ℕ := 274792189087788534
abbrev band2388Budget78 : ℕ := 274794733151269536
abbrev band2429Budget78 : ℕ := 274794775765398196
abbrev band2581Budget78 : ℕ := 274794937699087104
abbrev farBudget78 : ℕ := 274795195514565497

/-- Rank 1..4 reduction at `A = 179,613`: either `Γ.card ≤ mcaCap`, or after discarding
at most `rankFee` rank-exceptional slopes, the remaining normal slopes possess a
`Direction u D` whose bad marks avoid `D`. -/
def RankDirectionStep : Prop :=
  ∀ (u : Words) (Γ : Finset K),
    (∀ γ ∈ Γ, Nonempty (P1.BadMarkAt agreement u γ)) →
    Γ.card ≤ mcaCap ∨
      ∃ (D : Finset I) (_F : Direction u D) (N : Finset K),
        N ⊆ Γ ∧ Γ.card ≤ N.card + rankFee ∧
        ∀ γ ∈ N, ∃ m : BadMark u γ, Disjoint m.support D

/-- Generic anchored family count bound on an overhead window `[lo, hi]`. -/
def WindowBound (lo hi : ℤ) (cap : ℕ) : Prop :=
  ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
    AnchoredFamily M Γ → lo ≤ M.overhead → M.overhead ≤ hi → Γ.card ≤ cap

/-- Window 1: Low height window `1 ≤ M.overhead ≤ 2387` (`w = 1` anchor reserve). -/
def LowWindow2387 : Prop := WindowBound 1 2387 lowBudget78

/-- Window 2A: Hard transition window `2388 ≤ M.overhead ≤ 2428` (`w = 2388` anchor reserve). -/
def Band2388Window : Prop := WindowBound 2388 2428 band2388Budget78

/-- Window 2B: Upper transition window `2429 ≤ M.overhead ≤ 2580` (`w = 2429` anchor reserve). -/
def Band2429Window : Prop := WindowBound 2429 2580 band2429Budget78

/-- Window 3: Upper transition window `2581 ≤ M.overhead ≤ 2821` (`w = 2581` anchor reserve). -/
def Band2581Window : Prop := WindowBound 2581 2821 band2581Budget78

/-- Window 4: Far height window `2822 ≤ M.overhead ≤ 33989` (`w = 2822` anchor reserve). -/
def FarWindow33911 : Prop := WindowBound 2822 33989 farBudget78

private theorem anchorReserve_le (w : ℕ) : anchorReserve w ≤ anchorReserve 0 := by
  unfold anchorReserve
  have hsub : (33989 - w) / 2 ≤ (33989 - 0) / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
  have hmul := Nat.mul_le_mul_left 2130706433 hsub
  omega

private theorem windowBudget_add_le (w : ℕ) :
    windowBudget w + anchorReserve w + rankFee ≤ mcaCap := by
  have h0 : anchorReserve 0 + rankFee ≤ mcaCap := by
    unfold anchorReserve
    decide
  have hw := anchorReserve_le w
  unfold windowBudget
  omega

private theorem far_reserve_budget :
    farBudget78 + anchorReserve 2822 + rankFee ≤ mcaCap := by
  unfold anchorReserve
  decide

private theorem nonpos_reserve_budget :
    listCap + fullAnchorFee + rankFee ≤ mcaCap := by
  decide

private theorem cheap_anchor_budget :
    fullAnchorFee + rankFee ≤ mcaCap := by
  decide

theorem windowBudget_1_eq : windowBudget 1 = lowBudget78 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2388_eq : windowBudget 2388 = band2388Budget78 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2429_eq : windowBudget 2429 = band2429Budget78 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2581_eq : windowBudget 2581 = band2581Budget78 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2734_eq : windowBudget 2822 = farBudget78 := by
  unfold windowBudget anchorReserve; decide

/-- Verified Rank 1..4 direction step at `A = 179,613`, `H = 33,989`. -/
theorem rank_direction_step : RankDirectionStep :=
  Koala6978.RankStep.rank_direction_step

/-- Verified far-height window `2822 ≤ M.overhead ≤ 33989` (`Γ.card ≤ 272e15 ≤ farBudget78`). -/
theorem far_window_33911 : FarWindow33911 := by
  intro u D M Γ hF hlo hhi
  exact (Research6978.Far6978TerminalCount.count M hF hlo hhi).trans (by decide)

/-- Master flexible reduction: discharges Rank 1..4, nonpositive overhead, and the far window
`[2822, 33989]` unconditionally, leaving any positive-overhead cover of `[1, 2821]`
whose bound at overhead `M.overhead` respects `windowBudget w` for some `w ≤ M.overhead`. -/
theorem mark_bound_of_positive_cover
    (hPos : ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
      AnchoredFamily M Γ → 1 ≤ M.overhead → M.overhead ≤ 2821 →
      ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w) :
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
      · have hList : (N \ book).card ≤ listCap :=
          P1.anchored_list_count Koala6978.ProfileList.scalar_list M (N \ book) hFam hw0
        exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hList hbookFull) rankFee)).trans
          nonpos_reserve_budget
      · by_cases hwMid : M.overhead ≤ 2821
        · obtain ⟨w, hw, hCard⟩ := hPos u D M (N \ book) hFam (by omega) hwMid
          have hBook : book.card ≤ anchorReserve w := hbookOver w hw
          exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
            (windowBudget_add_le w)
        · have hCard := far_window_33911 u D M (N \ book) hFam (by omega) hwmax
          have hBook : book.card ≤ anchorReserve 2822 := hbookOver 2822 (by omega)
          exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
            far_reserve_budget

/-- End-to-end proof of `ProtocolClaim 6982 295 937` from any positive-overhead cover of `[1, 2821]`. -/
theorem protocol_of_positive_cover
    (hPos : ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
      AnchoredFamily M Γ → 1 ≤ M.overhead → M.overhead ≤ 2821 →
      ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w) :
    ProtocolClaim 6982 295 937 :=
  claim_of_marks (mark_bound_of_positive_cover hPos)

/-- Locked 4-window closing theorem discharging `RankStep6978`, `ScalarList6978`,
`Anchor6978`, and `Far6978Geometry` (`[2822, 33989]`) unconditionally, leaving ONLY:
- `LowWindow2387` (`[1, 2387]`),
- `Band2388Window` (`[2388, 2428]`),
- `Band2429Window` (`[2429, 2580]`),
- `Band2581Window` (`[2581, 2821]`). -/
theorem protocol_of_four_windows
    (hLow : LowWindow2387)
    (hBand2388 : Band2388Window)
    (hBand2429 : Band2429Window)
    (hBand2581 : Band2581Window) :
    ProtocolClaim 6982 295 937 := by
  apply protocol_of_positive_cover
  intro u D M Γ hFam h1 h2733
  by_cases hA : M.overhead ≤ 2387
  · exact ⟨1, h1, windowBudget_1_eq.symm ▸ hLow u D M Γ hFam h1 hA⟩
  · by_cases hB : M.overhead ≤ 2428
    · exact ⟨2388, by omega, windowBudget_2388_eq.symm ▸ hBand2388 u D M Γ hFam (by omega) hB⟩
    · by_cases hC : M.overhead ≤ 2580
      · exact ⟨2429, by omega, windowBudget_2429_eq.symm ▸ hBand2429 u D M Γ hFam (by omega) hC⟩
      · exact ⟨2581, by omega, windowBudget_2581_eq.symm ▸ hBand2581 u D M Γ hFam (by omega) h2733⟩

/-- Flexible 3-window split `[1, hLow]`, `[hLow + 1, hMid]`, `[hMid + 1, 2821]`. -/
theorem protocol_of_three_windows (hLow hMid : ℕ)
    (hLowWin : WindowBound 1 hLow (windowBudget 1))
    (hTransWin : WindowBound (hLow + 1) hMid (windowBudget (hLow + 1)))
    (hMidWin : WindowBound (hMid + 1) 2821 (windowBudget (hMid + 1))) :
    ProtocolClaim 6982 295 937 := by
  apply protocol_of_positive_cover
  intro u D M Γ hFam h1 h2733
  by_cases hA : M.overhead ≤ (hLow : ℤ)
  · exact ⟨1, h1, hLowWin u D M Γ hFam h1 hA⟩
  · by_cases hB : M.overhead ≤ (hMid : ℤ)
    · exact ⟨hLow + 1, by omega, hTransWin u D M Γ hFam (by omega) hB⟩
    · exact ⟨hMid + 1, by omega, hMidWin u D M Γ hFam (by omega) h2733⟩

#print axioms protocol_of_positive_cover
#print axioms protocol_of_four_windows
#print axioms protocol_of_three_windows

end
end Koala6978.Closing
