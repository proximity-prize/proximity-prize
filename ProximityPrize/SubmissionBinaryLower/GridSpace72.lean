import ProximityPrize.SubmissionBinaryLower.BandInterp70

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402SeedCoordinates
open B6407TotalDegree
local notation (priority := high) "X" => Polynomial.X
open scoped BigOperators

variable {K I:Type} [Field K] [Fintype I]

/-- At each ordinary specialization the extra spatial degree can be removed
without decreasing the local orders at the evaluation sites. -/
def GridReduce72 (x:I→K) (F G:ContactPoly (Polynomial K)) (w W q:ℕ) : Prop :=
  ∃ E:Finset K,E.card≤300000000*q ∧
   ∀ z∉E,∀ P:K[X],P.natDegree≤w→evalContact (evalZContact F z) P=0 →
    ∀ n:I→ℕ,(∀ i,(X-C (x i))^(n i)∣evalContact (evalZContact G z) P) →
     W<∑ i,n i → evalContact (evalZContact G z) P=0

abbrev GridInput72 (K Aux72:Type) (w W s q S J:ℕ) :=
  (TotalSlots w W s q S J → K) × (Aux72 → K)

/-- The extra source columns preserve the original bound on the space of
multiples. They contribute to the row surplus through the index type Aux72. -/
structure GridSpace72 (x:I→K) (F:ContactPoly (Polynomial K)) (Aux72:Type)
    (w W W' s q S T J:ℕ) where
 lift : GridInput72 K Aux72 w W s q S J →ₗ[K] (TotalSlots w W' s q T J → K)
 proper : ∀ u,u∉LinearMap.range ((LinearMap.inl K _ (Aux72→K)).comp (totalMultiples F w W s q S J)) →
    resultant F (source q T (B6407TotalDegree.extend w W' s q T J (lift u))) 1 s ≠ 0
 reduce : ∀ u,GridReduce72 x F (source q T (B6407TotalDegree.extend w W' s q T J (lift u))) w W q

end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
