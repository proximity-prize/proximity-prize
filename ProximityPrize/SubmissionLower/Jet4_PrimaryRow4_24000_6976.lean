import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 25000

/-!
Primary rank at agreement 179662 and degree 133441.
The wrapper preserves the explicit-basis module's legacy names.
-/

namespace Koala6978.Jet4.Row4Bank24000_6976

noncomputable section

open Polynomial Finset ProximityPrize.Benchmark
open P3 (I K node)
open K1_13 (Geom Row Shape shape InBox extend embed OrderAt atJet)
open K1_13_2 (SourcePolynomial SourceExponent Local topWeight toRow)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open PolynomialDifferential ReedSolomon.HiddenDerivative
open MvPolynomial (mem_support_iff monomial)
open P0_9_2 (weight_eq_sum map_independent_family pointContact)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators

abbrev agreement6976 : ℕ := 179662
abbrev bankDegree6976_2350 : ℕ := 133441
abbrev cutoff24000_6976 : ℕ := 24000 * agreement6976 - 1
abbrev layerWidth24000_6976 : ℕ := agreement6976 - bankDegree6976_2350 + 3
abbrev maxOrder24000_6976 : ℕ := 93283
abbrev sourceRank24000_6976 : ℕ := 32334135463354761003672
abbrev layerNeed24000_6976 : ℕ := 699449443392357312

def BankRow24000_6976 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) primaryBox24000 ∧ TrueWeightLE24000 bankDegree6976_2350 P T ∧
    JetsBounded24000 P ∧ Contact24000 w P

theorem row4_24000_primary_rank_76_2350 (w : I → K) :
    ∃ e : Fin sourceRank24000_6976 → Row 4, LinearIndependent Geom e ∧
      ∀ i, BankRow24000_6976 w cutoff24000_6976 (e i) :=
  row4_24000_primary_rank_77 w

end

end Koala6978.Jet4.Row4Bank24000_6976
