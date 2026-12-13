import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallBudget6407
import ProximityPrize.SubmissionBinaryLower.GateOrdinaryLabels6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SmallGateOrdinary

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor
open B6407Table4Common B6407NativeLabelAssembly
open B6407GradedTailSource B6407GradedTailInterpolation
open B6401FactorBound (G_val)
open B6407HybridP64 (A arklibBoundPowQ)
open B6407GateOrdinary (count sum_by_k same_counts forced_a3 fit_counts_sum determinant_sum DeterminantGate FourthGate)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- Native geometric region left by the short-degree ordinary ticket. -/
structure Geometry {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop where
  determinant : DeterminantGate f
  fourth : FourthGate f
  plane : (f.WF-5242874)+2*(count f.k 0+count f.k 1)<457000
  plane6408 : (f.WF-5242874)+2*(count f.k 0+count f.k 1)<454900
  middle38 : 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤ 301930000+1051*count f.k 3
  short39 : 1000*(f.WF-5242874)+1314*(2*count f.k 0+count f.k 1) ≤ 296700000+1186*count f.k 3
  tight42 : 1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1) ≤ 297570000+1142*count f.k 3
  height : (f.WF-5242874)+(count f.k 0+count f.k 1)<524288
  ramification : 5*(f.WF-5242874)+6*(count f.k 0+count f.k 1)<2*1048576

/-- The sharper low-order gate used in the native determinant comparison. -/
def DerivativeGate {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  3*(f.WF-5242874)+4*(count f.k 0+count f.k 1)<1048576+count f.k 3

end ProximityPrize.SubmissionBinaryLower.B6407SmallGateOrdinary
