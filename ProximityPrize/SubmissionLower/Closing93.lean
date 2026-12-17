import ProximityPrize.SubmissionLower.ScalarList6993
import ProximityPrize.SubmissionLower.Join2411Cert6993
import ProximityPrize.SubmissionLower.FrontBranch3

set_option autoImplicit false
set_option Elab.async false

namespace Koala6993.Closing

open ProximityPrize.Benchmark
open Koala6993.Protocol (A MarkBound countBudget claim_of_list_and_marks)
open P1 (Words I K ModelAt FamilyAt)

abbrev heightCap : ℕ := (262144 - A) + 1 - (A - 131072) - 2
abbrev rankFee : ℕ := A - 131072 + 2130706433 * heightCap
abbrev fullAnchorFee : ℕ := 2130706433 * heightCap + 2 * heightCap + 262144 + 2

def anchorReserve (w : ℕ) : ℕ :=
  2130706433 * ((heightCap - w) / 2) + heightCap + 262144 + 1

def windowBudget (markCap opening : ℕ) : ℕ :=
  markCap - rankFee - anchorReserve opening

def Window (lo hi : ℤ) (cap : ℕ) : Prop :=
  ∀ (u : Words) (D : Finset I) (M : ModelAt heightCap u D) (Γ : Finset K),
    FamilyAt A M Γ → lo ≤ M.overhead → M.overhead ≤ hi → Γ.card ≤ cap

structure Reserve (u : Words) (Γ : Finset K) where
  deleted : Finset I
  model : ModelAt heightCap u deleted
  retained : Finset K
  family : FamilyAt A model retained
  removed : ℕ
  ledger : Γ.card ≤ retained.card + removed + rankFee
  full : removed ≤ fullAnchorFee
  positive : ∀ w : ℕ, (w : ℤ) ≤ model.overhead → removed ≤ anchorReserve w
  height : model.overhead ≤ 34221

def Front (markCap : ℕ) : Prop :=
  ∀ (u : Words) (Γ : Finset K),
    (∀ γ ∈ Γ, Nonempty (P1.BadMarkAt A u γ)) →
    Γ.card ≤ markCap ∨ Nonempty (Reserve u Γ)

private theorem anchorReserve_le (w : ℕ) : anchorReserve w ≤ fullAnchorFee := by
  unfold anchorReserve
  have h : (heightCap - w) / 2 ≤ (heightCap - 0) / 2 :=
    Nat.div_le_div_right (Nat.sub_le _ _)
  have hm := Nat.mul_le_mul_left 2130706433 h
  unfold fullAnchorFee
  omega

theorem mark_of_windows {listCap markCap linkStart : ℕ}
    (nonpositive : listCap + fullAnchorFee + rankFee ≤ markCap)
    (scalar : CJ0.ScalarList A listCap) (front : Front markCap)
    (low : Window 1 2403 (windowBudget markCap 1))
    (bridge : Window 2404 2427 (windowBudget markCap 2404))
    (middle : Window 2428 ((linkStart : ℤ) - 1) (windowBudget markCap 2428))
    (linked : Window (linkStart : ℤ) 3130 (windowBudget markCap linkStart))
    (far : Window 3131 34221 (windowBudget markCap 3131)) : MarkBound markCap := by
  intro u Γ marked
  rcases front u Γ marked with paid | reserved
  · exact paid
  obtain ⟨r⟩ := reserved
  have bound (w : ℕ) (h : (w : ℤ) ≤ r.model.overhead)
      (card : r.retained.card ≤ windowBudget markCap w) : Γ.card ≤ markCap := by
    have bill := r.ledger
    have removed := r.positive w h
    have leFull := anchorReserve_le w
    unfold windowBudget at card
    omega
  by_cases hneg : r.model.overhead ≤ 0
  · have hc := P1.anchored_list_count scalar r.model r.retained r.family hneg
    have bill := r.ledger
    have hr := r.full
    omega
  by_cases hlow : r.model.overhead ≤ 2403
  · exact bound 1 (by omega) (low u r.deleted r.model r.retained r.family (by omega) hlow)
  by_cases hbridge : r.model.overhead ≤ 2427
  · exact bound 2404 (by omega) (bridge u r.deleted r.model r.retained r.family (by omega) hbridge)
  by_cases hmiddle : r.model.overhead ≤ (linkStart : ℤ) - 1
  · exact bound 2428 (by omega) (middle u r.deleted r.model r.retained r.family (by omega) hmiddle)
  by_cases hlinked : r.model.overhead ≤ 3130
  · exact bound linkStart (by omega) (linked u r.deleted r.model r.retained r.family (by omega) hlinked)
  exact bound 3131 (by omega) (far u r.deleted r.model r.retained r.family (by omega) r.height)

theorem candidate_of_windows {listCap markCap linkStart : ℕ}
    (total : markCap + listCap ≤ countBudget)
    (nonpositive : listCap + fullAnchorFee + rankFee ≤ markCap)
    (scalar : CJ0.ScalarList A listCap) (front : Front markCap)
    (low : Window 1 2403 (windowBudget markCap 1))
    (bridge : Window 2404 2427 (windowBudget markCap 2404))
    (middle : Window 2428 ((linkStart : ℤ) - 1) (windowBudget markCap 2428))
    (linked : Window (linkStart : ℤ) 3130 (windowBudget markCap linkStart))
    (far : Window 3131 34221 (windowBudget markCap 3131)) : ProtocolClaim 6994 518 1643 :=
  claim_of_list_and_marks total scalar
    (mark_of_windows (linkStart := linkStart) nonpositive scalar front low bridge middle linked far)

#print axioms candidate_of_windows

open Koala6993.Protocol (markCap scalarListCap)

theorem assembled_of_front_and_windows
    (front : Front markCap)
    (low : Window 1 2403 (windowBudget markCap 1))
    (bridge : Window 2404 2427 (windowBudget markCap 2404))
    (middle : Window 2428 2703 (windowBudget markCap 2428))
    (linked : Window 2704 3130 (windowBudget markCap 2704))
    (far : Window 3131 34221 (windowBudget markCap 3131)) :
    ProtocolClaim 6994 518 1643 :=
  candidate_of_windows (linkStart := 2704) (listCap := scalarListCap)
    (by decide) (by decide) Koala6993.ProfileList.scalar_list front low bridge middle linked far

#print axioms assembled_of_front_and_windows
end Koala6993.Closing
