import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCollisionMove47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}
namespace Layer47
variable {T:Type*} [DecidableEq T] (tag:K→ T) (U:Finset K)
open B6407Prefix.Sphere47
theorem peel48 (m k:ℕ) (lo:2≤ m) (hi:m< k):
  U.card≤(keep tag U k).card+(m-1)*(hits tag U 1).card+(k-m)*(hits tag U m).card:=by
 rw [←sizes tag U,(keep_spec tag U k).2.2]
 simp only [hits,Finset.card_filter,Finset.sum_filter,Finset.mul_sum,←Finset.sum_add_distrib]
 exact Finset.sum_le_sum (fun a _=>by split_ifs<;>simp only [mul_zero,mul_one]<;>omega)
theorem charge54 (n:ℕ) (hn:35≤n)
  (width:∀j:T,2≤(group tag U j).card→(group tag U j).card≤n):
  U.card≤2*(hits tag U 1).card+5*(hits tag U 3).card+28*(hits tag U 8).card+
   (n-35)*(hits tag U 36).card:=by
 rw [←sizes tag U]
 simp only [hits,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun a _=>?_
 have :=width a
 split_ifs<;>simp only [mul_zero,mul_one]<;>omega
