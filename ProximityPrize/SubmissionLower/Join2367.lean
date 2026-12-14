import ProximityPrize.SubmissionLower.Jet4_LayerHull2387
import ProximityPrize.SubmissionLower.Hull2367

namespace Koala6978.Jet4.Case2C
open K1_13
theorem layer_equations_6982 {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hits : ∀ γ ∈ Γ, ∃ T : Finset K1.I, 179613 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (K1.node i) = w i)
    (P : PoleData Γ s) (hh : P.H.natDegree ≤ 2367) :
    Narrow6980.Equations P 13372 := by
  by_cases lo : P.H.natDegree ≤ 2363
  · exact layer_equations_2387 hits P lo
  · exact Koala6978.Jet4.Case2C67.layer_equations_2367 hits P (by omega) hh
#print axioms layer_equations_6982
end Koala6978.Jet4.Case2C
