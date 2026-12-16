import ProximityPrize.SubmissionLower.ScalarBound6978
import ProximityPrize.SubmissionLower.RefinedThin6978
import ProximityPrize.SubmissionLower.Anchor6978
import ProximityPrize.SubmissionLower.RankStep6978

set_option autoImplicit false
set_option Elab.async false

namespace Koala6978.Closing

open Koala6978.Protocol (MarkBound claim_of_marks)
open Koala6978Front
open Koala6978Direction (Direction)
open Koala6978Normalize (from_direction)
open ProximityPrize.Benchmark

noncomputable section

abbrev countBudget : ℕ := 274980728111395087
abbrev listCap : ℕ := 98100417138824
abbrev mcaCap : ℕ := 274882627694256263
abbrev rankFee : ℕ := 72625128817298
abbrev fullAnchorFee : ℕ := 72625129099121
abbrev farStart : ℕ := 2776


def anchorReserve (w : ℕ) : ℕ :=
  2130706433 * ((34085 - w) / 2) + 34085 + 262144 + 1


def windowBudget (w : ℕ) : ℕ :=
  mcaCap - rankFee - anchorReserve w

def modelAnchorReserve {u D} (M : AnchorModel u D) : ℕ :=
  2130706433 * amplitudeDegree M.A₀ M.A₁ + 34085 + 262144 + 1

abbrev lowBudget78 : ℕ := 274773691066111549
abbrev band2388Budget78 : ℕ := 274776235129592551
abbrev band2429Budget78 : ℕ := 274776277743721211
abbrev band2581Budget78 : ℕ := 274776439677410119
abbrev farBudget78 : ℕ := 274776648486640553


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


def LowWindow2387 : Prop := WindowBound 1 2387 lowBudget78


def Band2388Window : Prop := WindowBound 2388 2428 band2388Budget78


def Band2429Window : Prop := WindowBound 2429 2580 band2429Budget78


def Band2581Window : Prop := WindowBound 2581 34085 band2581Budget78


def FarWindow33911 : Prop := WindowBound 2776 34085 farBudget78

private theorem anchorReserve_le (w : ℕ) : anchorReserve w ≤ anchorReserve 0 := by
  unfold anchorReserve
  have hsub : (34085 - w) / 2 ≤ (34085 - 0) / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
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
    farBudget78 + anchorReserve 2776 + rankFee ≤ mcaCap := by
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

theorem windowBudget_2734_eq : windowBudget 2776 = farBudget78 := by
  unfold windowBudget anchorReserve; decide


theorem rank_direction_step : RankDirectionStep :=
  Koala6978.RankStep.rank_direction_step

theorem mark_bound_of_model_cover
    (hPos : ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
      AnchoredFamily M Γ → 1 ≤ M.overhead → M.overhead ≤ 34085 →
      Γ.card + modelAnchorReserve M + rankFee ≤ mcaCap) :
    MarkBound mcaCap := by
  intro u Γ hΓ
  rcases rank_direction_step u Γ hΓ with hDone | ⟨D, F, N, _, hNcard, hNavoid⟩
  · exact hDone
  · rcases from_direction F N hNavoid with hSmall | ⟨book, hbookSub, hbookFull, M, ⟨hFam⟩, hBook⟩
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
          (P1.anchored_list_count Koala6978.ProfileList.scalar_list M (N \ book) hFam hw0).trans
            (by decide : Koala6978.Profile.listCap ≤ listCap)
        exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hList hbookFull) rankFee)).trans
          nonpos_reserve_budget
      · have hPrice := hPos u D M (N \ book) hFam (by omega) hwmax
        exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add le_rfl hBook) rankFee)).trans hPrice

theorem mark_bound_of_positive_cover
    (hPos : ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
      AnchoredFamily M Γ → 1 ≤ M.overhead → M.overhead ≤ 34085 →
      ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w) :
    MarkBound mcaCap := by
  apply mark_bound_of_model_cover
  intro u D M Γ F lo hi
  obtain ⟨w, hw, hCard⟩ := hPos u D M Γ F lo hi
  have hReserve : modelAnchorReserve M ≤ anchorReserve w := by
    have hAmp := KoalaAnchor6978.twice_amplitude_le M hw
    change 2 * amplitudeDegree M.A₀ M.A₁ + w ≤ 34085 at hAmp
    have hHalf : amplitudeDegree M.A₀ M.A₁ ≤ (34085-w)/2 := by omega
    unfold modelAnchorReserve anchorReserve
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hHalf) _) _) _
  exact (Nat.add_le_add_right (Nat.add_le_add hCard hReserve) rankFee).trans
    (windowBudget_add_le w)

/-- The inherited public scalar list gives a slightly larger allowance
for the marked families than the independent closing budget uses. -/
theorem claim_of_closing_marks (h : MarkBound mcaCap) : ProtocolClaim 6987 751 2384 :=
  claim_of_marks fun u Γ marks => (h u Γ marks).trans
    (by decide : mcaCap ≤ Koala6978.Protocol.mcaCap)

theorem protocol_of_positive_cover
    (hPos : ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
      AnchoredFamily M Γ → 1 ≤ M.overhead → M.overhead ≤ 34085 →
      ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w) :
    ProtocolClaim 6987 751 2384 :=
  claim_of_closing_marks (mark_bound_of_positive_cover hPos)
#print axioms protocol_of_positive_cover
end
end Koala6978.Closing
