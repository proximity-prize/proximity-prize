import ProximityPrize.SubmissionLower.Tiny7101
/- GoalPacket7101 -/
section GateDefinitions
namespace GoalPacket7101
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def Exclude (lower upper : ℕ) : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
    {F : Decoders} {a : ℕ} {w : K},
    Chord r g t B V F a w →
    242500000000000000 = t.card →
    (∀ z ∈ t, 178421 ≤ (marks r (g z)).card) →
    a + lower ≤ B.natDegree →
    B.natDegree ≤ a + upper → False
def Low : Prop := Exclude 1 934
def High : Prop := Exclude 935 5309
end GoalPacket7101
end GateDefinitions
