import ProximityPrize.SubmissionLower.Cases7101
/- GoalPacket7101 -/
section GateDefinitions
namespace GoalPacket7101
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def Exclude (lower upper : ℕ) : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
    {F : Decoders} {a : ℕ} {w : K},
    Chord r g t B V F a w →
    186150464405449706 = t.card →
    (∀ z ∈ t, 178460 ≤ (marks r (g z)).card) →
    a + lower ≤ B.natDegree →
    B.natDegree ≤ a + upper → False
def Low : Prop := Exclude 1 940
def High : Prop := Exclude 940 5310
end GoalPacket7101
end GateDefinitions
