/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixTickets93
import ProximityPrize.SubmissionLower.Piece93

/- Suffix payment merger. Adapted by Codex GPT-6 from private q280,
   Close's curve tariff, and the gunjoh001 Apache-2.0 packet system
   (8991a39f-a753-47cb-aeb3-6ecbe7f1583e). -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false

namespace Koala6993.Middle93.Suffix
open Koala6978.Band78A1
noncomputable section
open Finset
open K1 (I K)
open K1_14 (L Jet jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (mass mass_mono dot RowCaps Active sectionDegree)
open _root_.Band78A1.Early80 (dot_dom dom)
open SuffixTickets93
open scoped Classical

abbrev Kept := Fin 25 → Finset (Ideal Ambient)
abbrev allowance : ℕ := 152700000000000000 - maxCost

def bill (S : Kept) : ℕ := ∑ n, dot (extra n) (mass (S n))

theorem invoice {S : Kept} (sm : Antitone S) {a b d : Bool}
    (bounds : ∀ n k, mass (S n) k ≤ raw a b d n k) :
    baseline + bill S + (∑ j, netRescue a b d j) + allowance ≤ 152700000000000000 := by
  have tighter : ∀ n k, mass (S n) k ≤ actual a b d n k :=
    inherited (v := fun n => mass (S n)) (fun _ _ le => mass_mono (sm le)) bounds
  have low : baseline + bill S ≤ regular a b d :=
    Nat.add_le_add_left (sum_le_sum fun i _ => dot_dom (tighter i) (extra i)) _
  have cash := (Nat.add_le_add_right low (∑ j, netRescue a b d j)).trans (funding a b d)
  have le := payable
  unfold allowance
  omega

variable {u : P1.Words} {del : Finset I} {M : P1.ModelAt 34203 u del}
  {Γ : Finset K} {F : P1.FamilyAt 179506 M Γ}
  {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {word : I → L}

theorem use_ticket {T : Finset K} (sub : T ⊆ Γ) (hi : M.overhead.toNat ≤ 2669)
    {J : Ideal Ambient} (act : Active J) (n : Fin 25) (c : Fin 6) (t : Fin 3)
    (fit : dom (sectionDegree J) (cap n c t))
    (on : ∀ z ∈ T, Koala6993.MidRescue.OnMark F J z)
    (cut : ∃ C : Jet, RowCaps C (shapes n t) ∧ toJet C ∉ J ∧
      ∀ z ∈ T, jetAt C (M.label z) (F.scalar z) = 0) :
    T.card ≤ dot (available n c) (sectionDegree J) := by
  have jb : (shapes n t).J ≤ (shapes n t).B := by fin_cases n <;> fin_cases t <;> decide
  exact Koala6993.MiddleRates93.rate_pay (F := F) sub (certified n c t (shapes n t).m) hi act fit jb on cut

private theorem collect {α : Type*} (S : Finset α) (marks : α → Finset K) (fee e v : α → ℕ)
    (piece : ∀ i ∈ S, Nonempty (Piece F Crt word (marks i) (fee i) (e i) (v i))) :
    Nonempty (Piece F Crt word (S.biUnion marks) (∑ i ∈ S, fee i) (∑ i ∈ S, e i) (∑ i ∈ S, v i)) := by
  induction S using Finset.induction_on with
  | empty => simpa using (show Nonempty (Piece F Crt word ∅ 0 0 0) from ⟨Piece.of_card (by simp)⟩)
  | insert i S fresh ih =>
    obtain ⟨P⟩ := piece i (mem_insert_self ..)
    obtain ⟨Q⟩ := ih (fun j hj => piece j (mem_insert_of_mem hj))
    simpa only [biUnion_insert,sum_insert fresh] using (show Nonempty _ from ⟨P.union Q⟩)

/-- The geometric producer supplies one regular and five exceptional pieces.
    The allowance can be shared across their actual invoices. -/
theorem packet {S : Kept} (sm : Antitone S) {a b d : Bool}
    (bounds : ∀ n k, mass (S n) k ≤ raw a b d n k)
    {T : Finset K} {r e v : ℕ} (ordinary : Piece F Crt word T r e v)
    {marks : Fin 5 → Finset K} {f g w : Fin 5 → ℕ}
    (exceptions : ∀ j, Nonempty (Piece F Crt word (marks j) (f j) (g j) (w j)))
    (cover : Γ ⊆ T ∪ univ.biUnion marks)
    (price : r + (∑ j, f j) ≤ baseline + bill S + (∑ j, netRescue a b d j) + allowance)
    (seed : v + (∑ j, w j) ≤ 60000) :
    ∃ z m q : ℕ, z ≤ 152700000000000000 ∧ q ≤ 60000 ∧
      Nonempty (Piece F Crt word Γ z m q) := by
  obtain ⟨E⟩ := collect (F := F) (Crt := Crt) (word := word) univ marks f g w
    (fun j _ => exceptions j)
  exact ⟨_,_,_,price.trans (invoice sm bounds),seed,⟨(ordinary.union E).restrict cover⟩⟩

#print axioms invoice
#print axioms use_ticket
#print axioms packet
end
end Koala6993.Middle93.Suffix
