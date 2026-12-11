import ProximityPrize.SubmissionLower.ScalarBound6974
import ProximityPrize.SubmissionLower.RefinedThin6974
import ProximityPrize.SubmissionLower.Anchor6974
import ProximityPrize.SubmissionLower.RankStep6974
import ProximityPrize.SubmissionLower.Far6974Geometry

set_option autoImplicit false
set_option Elab.async false

/-!
# Master Closing Reduction for `ProtocolClaim 6974 251 798` (`A = 179,691`, `H = 33,833`)

Height tiling at 69.74 bits:
- Low window `[1, 2255]`: `windowBudget 1 = 274,808,324,221,823,203`
  (discharged by `Koala6974.LowBelow2255.below_2255` with `Γ.card ≤ 274,806,327,334,922,667`).
- Middle window `[2256, 2645]`: split into `Band74L [2256, 2290]` and `Band74U [2291, 2645]`,
  with flexible `windowBudget w` for any `w ≤ M.overhead`.
- Far window `[2646, 33833]`: `windowBudget 2646 = 274,811,143,146,434,062`
  (discharged here unconditionally from `Far6974Geometry` with `Γ.card ≤ 272,000,000,000,000,000`).
-/

namespace Koala6974.Closing

open Koala6974.Protocol (MarkBound claim_of_marks)
open Koala6974Front
open Koala6974Direction (Direction)
open Koala6974Normalize (from_direction)
open ProximityPrize.Benchmark

noncomputable section

abbrev listCap : ℕ := 64272668458970
abbrev mcaCap : ℕ := 274916455442936117
abbrev rankFee : ℕ := 72088190796308
abbrev fullAnchorFee : ℕ := 72088191077501
/-- Top height of the low window (C7 verbatim reuse). -/
abbrev lowCeil : ℕ := 2255
/-- First height of the lower middle band `Band74L`. -/
abbrev bandLStart : ℕ := 2256
/-- First height of the upper middle band `Band74U`. -/
abbrev bandUStart : ℕ := 2291
/-- First height of the far window. -/
abbrev farStart : ℕ := 2646

/-- Overhead-dependent anchor exception reserve for models with `M.overhead ≥ w`. -/
def anchorReserve (w : ℕ) : ℕ :=
  2130706433 * ((33833 - w) / 2) + 33833 + 262144 + 1

/-- Exact mark budget available for a window whose minimum overhead is `w`. -/
def windowBudget (w : ℕ) : ℕ :=
  mcaCap - rankFee - anchorReserve w

abbrev lowBudget74 : ℕ := 274808324221823203
abbrev bandLBudget74 : ℕ := 274810727658679627
abbrev bandUBudget74 : ℕ := 274810763880688988
abbrev farBudget74 : ℕ := 274811143146434062

/-- Rank 1-4 reduction at `A = 179,691`: either `Γ.card ≤ mcaCap`, or after discarding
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

/-- Flexible band cover on an overhead range `[lo, hi]` using `windowBudget w` for any `w ≤ M.overhead`. -/
def BandCover (lo hi : ℤ) : Prop :=
  ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
    AnchoredFamily M Γ → lo ≤ M.overhead → M.overhead ≤ hi →
    ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w

/-- Window 1 (C7): low height window `1 ≤ M.overhead ≤ 2255` (`w = 1` anchor reserve). -/
def LowWindow2255 : Prop := WindowBound 1 2255 lowBudget74

/-- Middle window `[2256, 2645]` with flexible per-height `windowBudget w` (`w ≤ M.overhead`). -/
def MiddleWindow6974 : Prop := BandCover 2256 2645

/-- Window 4: far height window `2646 ≤ M.overhead ≤ 33833` (`w = 2646` anchor reserve). -/
def FarWindow33833 : Prop := WindowBound 2646 33833 farBudget74

private theorem anchorReserve_le (w : ℕ) : anchorReserve w ≤ anchorReserve 0 := by
  unfold anchorReserve
  have hsub : (33833 - w) / 2 ≤ (33833 - 0) / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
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
    farBudget74 + anchorReserve 2646 + rankFee ≤ mcaCap := by
  unfold anchorReserve
  decide

private theorem nonpos_reserve_budget :
    listCap + fullAnchorFee + rankFee ≤ mcaCap := by
  decide

private theorem cheap_anchor_budget :
    fullAnchorFee + rankFee ≤ mcaCap := by
  decide

theorem windowBudget_1_eq : windowBudget 1 = lowBudget74 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2256_eq : windowBudget 2256 = bandLBudget74 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2291_eq : windowBudget 2291 = bandUBudget74 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2646_eq : windowBudget 2646 = farBudget74 := by
  unfold windowBudget anchorReserve; decide

/-- Verified Rank 1-4 direction step at `A = 179,691`, `H = 33,833`. -/
theorem rank_direction_step : RankDirectionStep :=
  Koala6974.RankStep.rank_direction_step

/-- Verified far-height window `2646 ≤ M.overhead ≤ 33833` (`Γ.card ≤ 272e15 ≤ farBudget74`). -/
theorem far_window_33833 : FarWindow33833 := by
  intro u D M Γ hF hlo hhi
  exact (Research6974.Far6974TerminalCount.count M hF hlo hhi).trans (by decide)

/-- Master flexible reduction: discharges Rank 1-4, nonpositive overhead, and the far window
`[2646, 33833]` unconditionally, leaving any positive-overhead cover of `[1, 2645]`. -/
theorem mark_bound_of_positive_cover
    (hPos : BandCover 1 2645) :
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
          P1.anchored_list_count Koala6974.ProfileList.scalar_list M (N \ book) hFam hw0
        exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hList hbookFull) rankFee)).trans
          nonpos_reserve_budget
      · by_cases hwMid : M.overhead ≤ 2645
        · obtain ⟨w, hw, hCard⟩ := hPos u D M (N \ book) hFam (by omega) hwMid
          have hBook : book.card ≤ anchorReserve w := hbookOver w hw
          exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
            (windowBudget_add_le w)
        · have hCard := far_window_33833 u D M (N \ book) hFam (by omega) hwmax
          have hBook : book.card ≤ anchorReserve 2646 := hbookOver 2646 (by omega)
          exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
            far_reserve_budget

/-- End-to-end proof of `ProtocolClaim 6974 251 798` from any positive-overhead cover of `[1, 2645]`. -/
theorem protocol_of_positive_cover (hPos : BandCover 1 2645) :
    ProtocolClaim 6974 251 798 :=
  claim_of_marks (mark_bound_of_positive_cover hPos)

/-- Combine low window `[1, 2255]` and middle window `[2256, 2645]`. -/
theorem protocol_of_low_middle
    (hLow : LowWindow2255)
    (hMid : MiddleWindow6974) :
    ProtocolClaim 6974 251 798 := by
  apply protocol_of_positive_cover
  intro u D M Γ hFam h1 hTop
  by_cases hA : M.overhead ≤ 2255
  · exact ⟨1, h1, windowBudget_1_eq.symm ▸ hLow u D M Γ hFam h1 hA⟩
  · exact hMid u D M Γ hFam (by omega) hTop

/-- Build a `BandCover` from a single `WindowBound` at the lower endpoint `lo`. -/
theorem bandCover_of_window (lo : ℕ) (hi : ℤ)
    (hW : WindowBound (lo : ℤ) hi (windowBudget lo)) : BandCover (lo : ℤ) hi := by
  intro u D M Γ hFam hlo hhi
  exact ⟨lo, hlo, hW u D M Γ hFam hlo hhi⟩

/-- Split a `BandCover` across two adjacent height ranges `[lo, mid - 1]` and `[mid, hi]`. -/
theorem bandCover_split (lo mid hi : ℤ)
    (hA : BandCover lo (mid - 1))
    (hB : BandCover mid hi) : BandCover lo hi := by
  intro u D M Γ hFam hlo hhi
  by_cases h : M.overhead ≤ mid - 1
  · exact hA u D M Γ hFam hlo h
  · exact hB u D M Γ hFam (by omega) hhi

end
end Koala6974.Closing
