/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixSettlement93
import ProximityPrize.SubmissionLower.SuffixRegular93
import ProximityPrize.SubmissionLower.SuffixBoost93
import ProximityPrize.SubmissionLower.SuffixExceptions93
import ProximityPrize.SubmissionLower.MiddleWindow93

/-! From the chart to the paid 2412..2669 packet. Codex GPT-6 math and
    integration lanes, using the q280 construction and gunjoh001 8991a39f
    (Apache-2.0). -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala6993.Middle93.Suffix
open Koala6978.Band78A1
noncomputable section
open Finset
open K1 (I K)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2 (mass)
open Koala6993.MidRescue (Model Family word)
open SuffixRows93 (Rows Initial flag fee exceptionMarks activeExceptions exception_cover funded)
open SuffixTickets93 (baseline raw netRescue)
open scoped Classical

def Rescues (extra : Fin 5 → ℕ) : Prop :=
  ∀ {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt),
    2412 ≤ M.overhead.toNat → M.overhead.toNat ≤ 2669 →
    (∀ j i, (D.block j).eval (nodeL i) ≠ 0) →
    (∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) →
    ∀ k : Fin 5, ∃ f v e : ℕ, f ≤ fee R k + extra k ∧ e ≤ 235 ∧ v ≤ 2566 ∧
      Nonempty (Piece F Crt (word M) (exceptionMarks R k) f e v)

theorem producer {extra : Fin 5 → ℕ}
    (room : SuffixRegular93.overhead + (∑ j, extra j) ≤ allowance)
    (supply : Rescues extra) : ProducerAt 2412 2669 := by
  intro u del M Γ F D Crt lo hi safe res
  obtain ⟨R⟩ := SuffixRows93.exists_rows F Crt lo hi safe res
  obtain ⟨ini⟩ := R.initial_cover lo hi safe res
  have ledger : ∀ i k, mass (ini.survivors i) k ≤ raw (flag R 1) (flag R 2) (flag R 3) i k := by
    refine funded R lo hi (ini.history_bound lo hi) ?_
    intro i mem
    simp only [SuffixCredits93.charged,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;>
      exact ini.boosted _ (by decide) (by unfold SuffixRows93.needExtra; decide)
  obtain ⟨ordinary⟩ := SuffixRegular93.regular ini lo hi
    (SuffixSettlement93.loss_invoice ini lo hi safe res)
  have active (k : Fin 5) : ∃ f v e : ℕ,
      f ≤ netRescue (flag R 1) (flag R 2) (flag R 3) k + extra k ∧ e ≤ 235 ∧ v ≤ 2566 ∧
      Nonempty (Piece F Crt (word M) (activeExceptions R k) f e v) := by
    by_cases unused : k = 0
    · refine ⟨0,0,0,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,?_⟩
      rw [activeExceptions,if_pos unused]
      exact ⟨Piece.of_card (by simp)⟩
    · rw [activeExceptions,if_neg unused,netRescue,if_neg unused]
      exact supply R lo hi safe res k
  choose f v e paid using active
  have cover : Γ ⊆ R.marks ∪ univ.biUnion (activeExceptions R) := by
    intro z mem
    by_cases hz : z ∈ R.marks
    · exact mem_union_left _ hz
    · exact mem_union_right _ (exception_cover R (mem_sdiff.mpr ⟨mem,hz⟩))
  refine packet ini.descending ledger ordinary (marks := activeExceptions R) (f := f)
    (g := e) (w := v) (fun j => (paid j).2.2.2) cover ?_ ?_
  · have pay : (∑ j, f j) ≤ ∑ j, (netRescue (flag R 1) (flag R 2) (flag R 3) j + extra j) :=
      sum_le_sum (fun j _ => (paid j).1)
    rw [sum_add_distrib] at pay
    unfold SuffixRegular93.cash
    omega
  · have small : (∑ j, v j) ≤ ∑ _j : Fin 5, (2566 : ℕ) := sum_le_sum (fun j _ => (paid j).2.2.1)
    exact (Nat.add_le_add_left small _).trans (by decide +kernel)

theorem window {extra : Fin 5 → ℕ}
    (room : SuffixRegular93.overhead + (∑ j, extra j) ≤ allowance)
    (supply : Rescues extra) :
    Koala6993.Closing.Window 2412 2669
      (Koala6993.Closing.windowBudget Koala6993.Protocol.markCap 2412) :=
  window_of_producer_on (by decide) le_rfl (producer room supply)

#print axioms producer
#print axioms window
end
end Koala6993.Middle93.Suffix
