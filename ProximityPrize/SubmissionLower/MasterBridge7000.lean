import ProximityPrize.SubmissionLower.ScalarBound7000
import ProximityPrize.SubmissionLower.RefinedThin7000
import ProximityPrize.SubmissionLower.Anchor6978
import ProximityPrize.SubmissionLower.RankStep7000

set_option autoImplicit false
set_option Elab.async false

namespace Koala7000.Closing

open Koala7000.Protocol (MarkBound claim_of_marks)
open Koala7000Front
open Koala7000Direction (Direction)
open Koala7000Normalize (from_direction)
open ProximityPrize.Benchmark

noncomputable section

abbrev countBudget : ℕ := 274980728111395087
abbrev listCap : ℕ := 1990112086931951
abbrev mcaCap : ℕ := 272990616024463136
abbrev rankFee : ℕ := 75024304260293
abbrev fullAnchorFee : ℕ := 75024304544931
abbrev lowEnd : ℕ := 121
abbrev midStart : ℕ := 122
abbrev farStart : ℕ := 4060

def anchorReserve (w : ℕ) : ℕ :=
  2130706433 * ((35211 - w) / 2) + 35211 + 262144 + 1

def windowBudget (w : ℕ) : ℕ :=
  mcaCap - rankFee - anchorReserve w

abbrev lowBudget7000 : ℕ := 272878080633152522
abbrev midBudget7000 : ℕ := 272878210606244935
abbrev farBudget7000 : ℕ := 272882405967211512

def RankDirectionStep : Prop :=
  ∀ (u : Words) (Γ : Finset K),
    (∀ γ ∈ Γ, Nonempty (P1.BadMarkAt agreement u γ)) →
    Γ.card ≤ mcaCap ∨
      ∃ (D : Finset I) (_F : Direction u D) (N : Finset K),
        N ⊆ Γ ∧ Γ.card ≤ N.card + rankFee ∧
        ∀ γ ∈ N, ∃ m : BadMark u γ, Disjoint m.support D

def WindowBound (lo hi : ℤ) (cap : ℕ) : Prop :=
  ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
    AnchoredFamily M Γ → lo ≤ M.overhead → M.overhead ≤ hi → Γ.card ≤ cap

def LowWindow1640 : Prop := WindowBound 1 121 lowBudget7000
def MiddleWindow3215 : Prop := WindowBound 122 4059 midBudget7000
def FarWindow34339 : Prop := WindowBound 4060 35211 farBudget7000

private theorem anchorReserve_le (w : ℕ) : anchorReserve w ≤ anchorReserve 0 := by
  unfold anchorReserve
  have hsub : (35211 - w) / 2 ≤ (35211 - 0) / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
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

private theorem nonpos_reserve_budget :
    listCap + fullAnchorFee + rankFee ≤ mcaCap := by
  decide

private theorem cheap_anchor_budget :
    fullAnchorFee + rankFee ≤ mcaCap := by
  decide

theorem windowBudget_1_eq : windowBudget 1 = lowBudget7000 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_1641_eq : windowBudget 122 = midBudget7000 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_3216_eq : windowBudget 4060 = farBudget7000 := by
  unfold windowBudget anchorReserve; decide

theorem rank_direction_step : RankDirectionStep :=
  Koala7000.RankStep.rank_direction_step

theorem mark_bound_of_positive_cover
    (hPos : ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
      AnchoredFamily M Γ → 1 ≤ M.overhead → M.overhead ≤ 35211 →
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
          P1.anchored_list_count Koala7000.ProfileList.scalar_list M (N \ book) hFam hw0
        exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hList hbookFull) rankFee)).trans
          nonpos_reserve_budget
      · obtain ⟨w, hw, hCard⟩ := hPos u D M (N \ book) hFam (by omega) hwmax
        have hBook : book.card ≤ anchorReserve w := hbookOver w hw
        exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
          (windowBudget_add_le w)

theorem protocol_of_positive_cover
    (hPos : ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
      AnchoredFamily M Γ → 1 ≤ M.overhead → M.overhead ≤ 35211 →
      ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w) :
    ProtocolClaim 7045 1007 3175 :=
  claim_of_marks (mark_bound_of_positive_cover hPos)

theorem protocol_of_three_bands
    (hLow : LowWindow1640) (hMid : MiddleWindow3215) (hFar : FarWindow34339) :
    ProtocolClaim 7045 1007 3175 := by
  apply protocol_of_positive_cover
  intro u D M Γ hFam hlo hhi
  by_cases h1 : M.overhead ≤ 121
  · exact ⟨1, hlo, (hLow u D M Γ hFam hlo h1).trans_eq windowBudget_1_eq.symm⟩
  · by_cases h2 : M.overhead ≤ 4059
    · exact ⟨122, by omega, (hMid u D M Γ hFam (by omega) h2).trans_eq windowBudget_1641_eq.symm⟩
    · exact ⟨4060, by omega, (hFar u D M Γ hFam (by omega) hhi).trans_eq windowBudget_3216_eq.symm⟩

#print axioms rank_direction_step
#print axioms mark_bound_of_positive_cover
#print axioms protocol_of_three_bands

end
end Koala7000.Closing
