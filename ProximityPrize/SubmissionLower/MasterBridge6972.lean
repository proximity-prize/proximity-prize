import ProximityPrize.SubmissionLower.ScalarBound6972
import ProximityPrize.SubmissionLower.RefinedThin6972
import ProximityPrize.SubmissionLower.Anchor6972
import ProximityPrize.SubmissionLower.RankStep6972
import ProximityPrize.SubmissionLower.Far6972Geometry

set_option autoImplicit false
set_option Elab.async false

/-!
# Master Closing Reduction for `ProtocolClaim 6972 411 1307` (`A = 179,711`, `H = 33,793`)

Combines:
1. Unconditional scalar list bound `62,935,707,218,182` (`ScalarList6972`),
2. Query score & cell bridge `Protocol6972` / `ScalarBound6972`,
3. Overhead-dependent anchor normalization `RefinedThin6972.from_direction` + `Anchor6972`,
   which halves the anchor exception reserve for positive-overhead models, freeing
   `+36.00T` (`h ≥ 1`), `+38.43T` (`h ≥ 2283`), `+38.47T` (`h ≥ 2316`), `+38.51T` (`h ≥ 2351`),
   and `+38.77T` (`h ≥ 2601`) of mark budget,
4. Nonpositive-overhead discharge via `P1.anchored_list_count`,
5. Complete Rank 1–4 specialization `Koala6972.RankStep.rank_direction_step` (`RankStep6972`),
6. Complete Far window `[2601, 33793]` count `Research6972.Far6972TerminalCount.count` (`Far6972Geometry`),

to reduce `ProximityPrize.Benchmark.ProtocolClaim 6972 411 1307` cleanly to the four
positive-overhead windows inside `[1, 2600]`:
- `LowWindow2282` (`[1, 2282]`, budget `274,809,789,025,449,991`),
- `Band2283Window` (`[2283, 2315]`, budget `274,812,220,161,490,044`),
- `Band2316Window` (`[2316, 2350]`, budget `274,812,256,383,499,405`),
- `MiddleWindow2351_2600` (`[2351, 2600]`, budget `274,812,292,605,508,766`).
-/

namespace Koala6972.Closing

open Koala6972.Protocol (MarkBound claim_of_marks)
open Koala6972Front
open Koala6972Direction (Direction)
open Koala6972Normalize (from_direction)
open ProximityPrize.Benchmark

noncomputable section

abbrev listCap : ℕ := 62935707218182
abbrev mcaCap : ℕ := 274917792404176905
abbrev rankFee : ℕ := 72002962539008
abbrev fullAnchorFee : ℕ := 72002962820101
abbrev farStart : ℕ := 2601

/-- Overhead-dependent anchor exception reserve for models with `M.overhead ≥ w`. -/
def anchorReserve (w : ℕ) : ℕ :=
  2130706433 * ((33793 - w) / 2) + 33793 + 262144 + 1

/-- Exact mark budget available for a window whose minimum overhead is `w`. -/
def windowBudget (w : ℕ) : ℕ :=
  mcaCap - rankFee - anchorReserve w

abbrev lowBudget72 : ℕ := 274809789025449991
abbrev band2283Budget72 : ℕ := 274812220161490044
abbrev band2316Budget72 : ℕ := 274812256383499405
abbrev midBudget72 : ℕ := 274812292605508766
abbrev farBudget72 : ℕ := 274812558943812891

/-- Rank 1–4 reduction at `A = 179,711`: either `Γ.card ≤ mcaCap`, or after discarding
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

/-- Window 1: Low height window `1 ≤ M.overhead ≤ 2282` (`w = 1` anchor reserve). -/
def LowWindow2282 : Prop := WindowBound 1 2282 lowBudget72

/-- Window 2A: Lower transition window `2283 ≤ M.overhead ≤ 2315` (`w = 2283` anchor reserve). -/
def Band2283Window : Prop := WindowBound 2283 2315 band2283Budget72

/-- Window 2B: Upper transition window `2316 ≤ M.overhead ≤ 2350` (`w = 2316` anchor reserve). -/
def Band2316Window : Prop := WindowBound 2316 2350 band2316Budget72

/-- Window 3: Shifted middle window `2351 ≤ M.overhead ≤ 2600` (`w = 2351` anchor reserve). -/
def MiddleWindow2351_2600 : Prop := WindowBound 2351 2600 midBudget72

/-- Window 4: Far height window `2601 ≤ M.overhead ≤ 33793` (`w = 2601` anchor reserve). -/
def FarWindow33793 : Prop := WindowBound 2601 33793 farBudget72

private theorem anchorReserve_le (w : ℕ) : anchorReserve w ≤ anchorReserve 0 := by
  unfold anchorReserve
  have hsub : (33793 - w) / 2 ≤ (33793 - 0) / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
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
    farBudget72 + anchorReserve 2601 + rankFee ≤ mcaCap := by
  unfold anchorReserve
  decide

private theorem nonpos_reserve_budget :
    listCap + fullAnchorFee + rankFee ≤ mcaCap := by
  decide

private theorem cheap_anchor_budget :
    fullAnchorFee + rankFee ≤ mcaCap := by
  decide

theorem windowBudget_1_eq : windowBudget 1 = lowBudget72 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2283_eq : windowBudget 2283 = band2283Budget72 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2316_eq : windowBudget 2316 = band2316Budget72 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2351_eq : windowBudget 2351 = midBudget72 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2601_eq : windowBudget 2601 = farBudget72 := by
  unfold windowBudget anchorReserve; decide

/-- Verified Rank 1–4 direction step at `A = 179,711`, `H = 33,793`. -/
theorem rank_direction_step : RankDirectionStep :=
  Koala6972.RankStep.rank_direction_step

/-- Verified far-height window `2601 ≤ M.overhead ≤ 33793` (`Γ.card ≤ 272e15 ≤ farBudget72`). -/
theorem far_window_33793 : FarWindow33793 := by
  intro u D M Γ hF hlo hhi
  exact (Research6972.Far6972TerminalCount.count M hF hlo hhi).trans (by decide)

/-- Master flexible reduction: discharges Rank 1–4, nonpositive overhead, and the far window
`[2601, 33793]` unconditionally, leaving any positive-overhead cover of `[1, 2600]`
whose bound at overhead `M.overhead` respects `windowBudget w` for some `w ≤ M.overhead`. -/
theorem mark_bound_of_positive_cover
    (hPos : ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
      AnchoredFamily M Γ → 1 ≤ M.overhead → M.overhead ≤ 2600 →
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
          P1.anchored_list_count Koala6972.ProfileList.scalar_list M (N \ book) hFam hw0
        exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hList hbookFull) rankFee)).trans
          nonpos_reserve_budget
      · by_cases hwMid : M.overhead ≤ 2600
        · obtain ⟨w, hw, hCard⟩ := hPos u D M (N \ book) hFam (by omega) hwMid
          have hBook : book.card ≤ anchorReserve w := hbookOver w hw
          exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
            (windowBudget_add_le w)
        · have hCard := far_window_33793 u D M (N \ book) hFam (by omega) hwmax
          have hBook : book.card ≤ anchorReserve 2601 := hbookOver 2601 (by omega)
          exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
            far_reserve_budget

/-- End-to-end proof of `ProtocolClaim 6972 411 1307` from any positive-overhead cover of `[1, 2600]`. -/
theorem protocol_of_positive_cover
    (hPos : ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
      AnchoredFamily M Γ → 1 ≤ M.overhead → M.overhead ≤ 2600 →
      ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w) :
    ProtocolClaim 6972 411 1307 :=
  claim_of_marks (mark_bound_of_positive_cover hPos)

/-- Locked 4-window closing theorem discharging `RankStep6972`, `ScalarList6972`,
`Anchor6972`, and `Far6972Geometry` (`[2601, 33793]`) unconditionally, leaving ONLY:
- `LowWindow2282` (`[1, 2282]`),
- `Band2283Window` (`[2283, 2315]`),
- `Band2316Window` (`[2316, 2350]`),
- `MiddleWindow2351_2600` (`[2351, 2600]`). -/
theorem protocol_of_four_windows
    (hLow : LowWindow2282)
    (hBand2283 : Band2283Window)
    (hBand2316 : Band2316Window)
    (hMid : MiddleWindow2351_2600) :
    ProtocolClaim 6972 411 1307 := by
  apply protocol_of_positive_cover
  intro u D M Γ hFam h1 h2600
  by_cases hA : M.overhead ≤ 2282
  · exact ⟨1, h1, windowBudget_1_eq.symm ▸ hLow u D M Γ hFam h1 hA⟩
  · by_cases hB : M.overhead ≤ 2315
    · exact ⟨2283, by omega, windowBudget_2283_eq.symm ▸ hBand2283 u D M Γ hFam (by omega) hB⟩
    · by_cases hC : M.overhead ≤ 2350
      · exact ⟨2316, by omega, windowBudget_2316_eq.symm ▸ hBand2316 u D M Γ hFam (by omega) hC⟩
      · exact ⟨2351, by omega, windowBudget_2351_eq.symm ▸ hMid u D M Γ hFam (by omega) h2600⟩

/-- Flexible 3-window split `[1, hLow]`, `[hLow + 1, hMid]`, `[hMid + 1, 2600]`. -/
theorem protocol_of_three_windows (hLow hMid : ℕ)
    (hLowWin : WindowBound 1 hLow (windowBudget 1))
    (hTransWin : WindowBound (hLow + 1) hMid (windowBudget (hLow + 1)))
    (hMidWin : WindowBound (hMid + 1) 2600 (windowBudget (hMid + 1))) :
    ProtocolClaim 6972 411 1307 := by
  apply protocol_of_positive_cover
  intro u D M Γ hFam h1 h2600
  by_cases hA : M.overhead ≤ (hLow : ℤ)
  · exact ⟨1, h1, hLowWin u D M Γ hFam h1 hA⟩
  · by_cases hB : M.overhead ≤ (hMid : ℤ)
    · exact ⟨hLow + 1, by omega, hTransWin u D M Γ hFam (by omega) hB⟩
    · exact ⟨hMid + 1, by omega, hMidWin u D M Γ hFam (by omega) h2600⟩

#print axioms protocol_of_positive_cover
#print axioms protocol_of_four_windows
#print axioms protocol_of_three_windows

end
end Koala6972.Closing
