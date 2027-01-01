import ProximityPrize.SubmissionLower.Last7101
import ProximityPrize.SubmissionLower.FineScore

/-!
We use an equal budget for all three height ranges. Restrict once, retaining
the anchor, before choosing the low, middle or high argument. The reduction
and chord interface come from the KoalaBear lower-bound submissions by
patternrecognition9-del (PR 1014) and Harry0597 (PR 1020).
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace RadiusInterval
open ProximityPrize.Benchmark Koala73.Slices.Orbit.Hemlock7101

def coversAll := GoalPacket7101.ExcludeAt 264940000000000000 1 5547

theorem anchor_of_exclusion
    (scalar : CJ0.ScalarList 178295 9999999999999999) (covered : coversAll) :
    ProtocolClaim 7118 182 569 := by
  apply reduction scalar
  intro r g t B V F a w chord total agree positive cap
  have deg := pole_bound chord (by omega) agree cap
  exact GoalPacket7101.exclude_large covered (by decide) chord total agree (by omega) (by omega)

theorem throughout (scalar : CJ0.ScalarList 178295 9999999999999999)
    (covered : coversAll) {p q : ℕ}
    (lo : claimedRadius 182 569 ≤ claimedRadius p q)
    (hi : claimedRadius p q < claimedRadius 41925 131072) :
    ProtocolClaim 7118 p q :=
  interval (anchor_of_exclusion scalar covered) lo hi

open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit

/-- The middle and high estimates use degree plus offset, whereas the low
one uses degree minus offset. Keep both boundaries explicit. -/
def Middle : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
    {F : Decoders} {a : ℕ} {w : K}, Chord r g t B V F a w →
    264940000000000000 = t.card → (∀ z ∈ t, 178295 ≤ (marks r (g z)).card) →
    a + 953 ≤ B.natDegree → B.natDegree + a ≤ 1074 → False

def High : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
    {F : Decoders} {a : ℕ} {w : K}, Chord r g t B V F a w →
    264940000000000000 = t.card → (∀ z ∈ t, 178295 ≤ (marks r (g z)).card) →
    a + 953 ≤ B.natDegree → 1075 ≤ B.natDegree + a → B.natDegree ≤ a + 5547 → False

theorem assemble
    (scalar : CJ0.ScalarList 178295 9999999999999999)
    (low : GoalPacket7101.ExcludeAt 264940000000000000 1 952)
    (middle : Middle) (high : High) :
    ProtocolClaim 7118 2950209599648539867 9223372036854702861 := by
  have allCovered : coversAll := by
    intro r g t B V F a w c total agree lo hi
    by_cases small : B.natDegree ≤ a + 952
    · exact low c total agree lo small
    have lower : a + 953 ≤ B.natDegree := by omega
    by_cases peak : 1075 ≤ B.natDegree + a
    · exact high c total agree lower peak hi
    exact middle c total agree lower (by omega)
  have transferred := throughout scalar allCovered anchor_le right_open
  exact ⟨transferred.admissible, transferred.reduction, centibitScore⟩

end RadiusInterval
