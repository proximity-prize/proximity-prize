import ProximityPrize.SubmissionBinaryLower.PackOfFourthWeightedSlack47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthExpMiss47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47

def LayerBound47 (m:ℕ):ℕ:=
  if m=1 then 490000000000000000
  else if m=2 then 275000000000000000
  else if m=3 then 165000000000000000
  else if m=5 then 94000000000000000
  else if m=7 then 67000000000000000
  else if m=12 then 90000010000
  else 1650000000000000000

def LayerCap47 (m:ℕ):ℤ:=
  if m=1 then 510
  else if m=2 then 501
  else if m=3 then 486
  else if m=5 then 452
  else if m=7 then 427
  else if m=12 then 277
  else 516

def LayerBudget47 (D:KerD45Data) (m loss drop:ℕ):Prop:=
  325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+7000000*((D.n0:ℤ)+
      (D.n1:ℤ)+(D.n3:ℤ))+8451200000*(loss:ℤ)≤ LayerCap47 m*10000000000+892780000*(drop:ℤ)+
      200000000*(Graph47.thinCount6451 D 1:ℤ)+17766125*(back49 D 1 1 1:ℤ)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
