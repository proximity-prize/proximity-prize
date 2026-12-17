import ProximityPrize.SubmissionLower.Contact99
import ProximityPrize.SubmissionLower.Link09Height
import ProximityPrize.SubmissionLower.Join2403Cert6994

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/


/-! The residual pair and the lower ideal conversion from the independent
69.79 construction. The concrete estimates are now in Height2415. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Koala6979.Finish14
section ContactElimRay79
noncomputable section
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6993Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair toGeneric
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open Koala6993.HeightContact (seed_motion)
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

def Joined99 (Γ : Finset K) (s : K → Polynomial K) : Prop :=
  ∃ (i : ℕ) (E : Finset K) (Q R : Lower), E ⊆ Γ ∧ E.card ≤ 59600 ∧ Q ≠ 0 ∧ R ≠ 0 ∧
    Q.totalDegree ≤ smallMax97 i ∧ MvPolynomial.weightedTotalDegree Fin.val Q ≤ smallIdx97 i ∧
    R.totalDegree ≤ largeMax99 i ∧ MvPolynomial.weightedTotalDegree Fin.val R ≤ largeIdx99 i ∧
    ∀ a ∈ Γ, a ∉ E →
      MvPolynomial.eval (trajectory (extend (s a))) Q = 0 ∨
      R ∈ RingHom.ker (MvPolynomial.eval (trajectory (extend (s a)))) ^ K99 i


end
end ContactElimRay79
end Koala6979.Finish14
