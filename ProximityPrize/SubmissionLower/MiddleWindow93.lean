/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Closing93
import ProximityPrize.SubmissionLower.Mid93Rescue
import ProximityPrize.SubmissionLower.Far6978Chart
import ProximityPrize.SubmissionLower.Piece93

set_option autoImplicit false

namespace Koala6993.Middle93

open K1 (I K)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open Koala6993.MidRescue (word)

/-- The geometric and tariff proofs must supply a paid piece covering the
entire marked family, with the bounds used by `Piece.pay`. -/
def ProducerAt (start stop : ℕ) : Prop :=
  ∀ {u : P1.Words} {del : Finset I} {M : P1.ModelAt 34203 u del}
    {Γ : Finset K} (F : P1.FamilyAt 179506 M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D),
    start ≤ M.overhead.toNat → M.overhead.toNat ≤ stop →
    (∀ j i, (D.block j).eval (nodeL i) ≠ 0) →
    (∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) →
    ∃ a e v : ℕ, a ≤ 152700000000000000 ∧ v ≤ 60000 ∧
      Nonempty (Piece F Crt (word M) Γ a e v)

abbrev Producer := ProducerAt 2412 2669

theorem window_of_producer_on {start stop : ℕ} (lower : 2412 ≤ start) (upper : stop ≤ 2669)
    (produce : ProducerAt start stop) :
    Koala6993.Closing.Window (start : ℤ) (stop : ℤ)
      (Koala6993.Closing.windowBudget Koala6993.Protocol.markCap 2412) := by
  intro u del M Γ F lo hi
  have low : start ≤ M.overhead.toNat := by omega
  have high : M.overhead.toNat ≤ stop := by omega
  obtain ⟨D, ⟨Crt⟩, safe, res⟩ := Lower6960.Far6978PoleChart.of_family M F
  obtain ⟨a, e, v, cheap, seed, ⟨piece⟩⟩ := produce F Crt low high safe res
  have hcap : 274740684965377448 =
      Koala6993.Closing.windowBudget Koala6993.Protocol.markCap 2412 := by decide
  exact hcap ▸ piece.pay (lower.trans low) (high.trans upper) cheap seed

theorem window_of_producer (produce : Producer) :
    Koala6993.Closing.Window 2412 2669
      (Koala6993.Closing.windowBudget Koala6993.Protocol.markCap 2412) :=
  window_of_producer_on le_rfl le_rfl produce

theorem window_of_split {cut : ℤ}
    (head : Koala6993.Closing.Window 2412 cut
      (Koala6993.Closing.windowBudget Koala6993.Protocol.markCap 2412))
    (suffix : Koala6993.Closing.Window (cut + 1) 2669
      (Koala6993.Closing.windowBudget Koala6993.Protocol.markCap 2412)) :
    Koala6993.Closing.Window 2412 2669
      (Koala6993.Closing.windowBudget Koala6993.Protocol.markCap 2412) := by
  intro u del M Γ F lo hi
  by_cases split : M.overhead ≤ cut
  · exact head u del M Γ F lo split
  · exact suffix u del M Γ F (by omega) hi

#print axioms window_of_producer
#print axioms window_of_producer_on
#print axioms window_of_split

end Koala6993.Middle93
