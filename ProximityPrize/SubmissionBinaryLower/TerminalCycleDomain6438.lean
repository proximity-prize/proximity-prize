import ProximityPrize.SubmissionBinaryLower.TerminalCycleCut6438

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6422Locator B6438Cycle
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Ndom

theorem cycle_period (i : I) :
    BinaryIRSProfile.domain i ^ (2^64 : ℕ) = BinaryIRSProfile.domain i := by
  have h := FiniteField.pow_card (BinaryIRSProfile.baseDomain i)
  rw [BF64.card_bf64] at h
  change (algebraMap BF64 K (BinaryIRSProfile.baseDomain i))^(2^64 : ℕ) =
    algebraMap BF64 K (BinaryIRSProfile.baseDomain i)
  rw [← map_pow,h]

theorem root_comes_from_domain (x : L) (hx : (Ndom.map jK).eval x=0) :
    ∃ i : I, x=jK (BinaryIRSProfile.domain i) := by
  unfold Ndom at hx
  rw [Polynomial.map_prod,eval_prod] at hx
  obtain ⟨i,_,h⟩ := Finset.prod_eq_zero_iff.mp hx
  refine ⟨i, ?_⟩
  simpa only [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C,sub_eq_zero] using h


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
