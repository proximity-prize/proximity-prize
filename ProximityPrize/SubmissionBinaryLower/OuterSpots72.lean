import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Outer72
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6407Table4Common
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
noncomputable def spots (D:KerD45Data):Finset L:=
 ((D.gj 2).map jK).roots.toFinset.filter fun x=>
  (¬ ∃ i:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain i)) ∧
  ((D.gj 2).map jK).derivative.eval x≠0 ∧
  ((D.gj 1).map jK).eval x=0 ∧ ((D.gj 0).map jK).eval x=0
end ProximityPrize.SubmissionBinaryLower.Outer72
