import ProximityPrize.SubmissionLower.Tiny7101
set_option linter.all false
set_option Elab.async false
/- GoalPacket7101 -/
section GateDefinitions
namespace GoalPacket7101
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def ExcludeAt (budget lower upper : ℕ) : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
    {F : Decoders} {a : ℕ} {w : K},
    Chord r g t B V F a w →
    budget = t.card →
    (∀ z ∈ t, 178344 ≤ (marks r (g z)).card) →
    a + lower ≤ B.natDegree →
    B.natDegree ≤ a + upper → False

abbrev Exclude (lower upper : ℕ) := ExcludeAt 245700000000000000 lower upper

def Low : Prop := ExcludeAt 245700000000000000 1 969
def High : Prop := ExcludeAt 250220000000000000 970 5473
end GoalPacket7101
end GateDefinitions
