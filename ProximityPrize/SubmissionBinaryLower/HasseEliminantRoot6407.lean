import ProximityPrize.SubmissionBinaryLower.GroupOfHighThreeProfile6407
import Mathlib.FieldTheory.Perfect
set_option Elab.async false

-- merged module HasseEliminant6407
section Merged_HasseEliminant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HasseEliminant

open Polynomial B6407ExteriorHasse
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500

section Field
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def L (κ T : K[X]) : K[X] :=
  hasseDeriv 2 T+κ*T.derivative





end Field


open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407ExteriorNative
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X






end ProximityPrize.SubmissionBinaryLower.B6407HasseEliminant

end Merged_HasseEliminant6407

-- merged module HasseEliminantRoot6407
section Merged_HasseEliminantRoot6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HasseEliminant

open Polynomial B6407ExteriorHasse
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5700

section Field
variable {K : Type*} [Field K] [CharP K 2]

theorem derivative_hasse2 (T : K[X]) : (hasseDeriv 2 T).derivative=hasseDeriv 3 T := by
  have e := LinearMap.congr_fun (hasseDeriv_comp (R:=K) 1 2) T
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at e
  change (hasseDeriv 2 T).derivative=_
  have three : (3:K[X])=1 := by
    have two : (2:K[X])=0 := CharP.cast_eq_zero _ 2
    linear_combination two
  change _ = 3 • _ at e
  have h : ((3:ℕ):K[X])=1 := by exact_mod_cast three
  simpa only [nsmul_eq_mul,h,one_mul] using e




end Field

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407ExteriorNative
local notation "K" => BinaryIRSProfile.Field
local notation "E" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X




end ProximityPrize.SubmissionBinaryLower.B6407HasseEliminant

end Merged_HasseEliminantRoot6407
