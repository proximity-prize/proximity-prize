import ProximityPrize.SubmissionLower.Gate7101
import ProximityPrize.SubmissionLower.LiftPrereq
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
namespace GoalPacket7101
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit

def ExcludeSea (budget lower upper : ℕ) : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
    {F : Decoders} {a : ℕ} {w : K},
    Chord r g t B V F a w →
    budget = t.card →
    (∀ z ∈ t, 178363 ≤ (marks r (g z)).card) →
    a + lower ≤ B.natDegree →
    B.natDegree ≤ a + upper →
    Atlas71.Lift.HasLift g w t (B.natDegree-a) (45478+(B.natDegree-a)) (3*(B.natDegree-a)) → False

def ExcludeHill (budget lower upper : ℕ) : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
    {F : Decoders} {a : ℕ} {w : K},
    Chord r g t B V F a w →
    budget = t.card →
    (∀ z ∈ t, 178363 ≤ (marks r (g z)).card) →
    a + lower ≤ B.natDegree →
    B.natDegree ≤ a + upper →
    Atlas71.Lift.HasLift g w t (B.natDegree-a) (47294+(B.natDegree-a)) (3*((B.natDegree-a)-19)) → False

end GoalPacket7101
