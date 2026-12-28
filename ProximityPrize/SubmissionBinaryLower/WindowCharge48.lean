import ProximityPrize.SubmissionBinaryLower.TailPayer47
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
abbrev uhT (q:ℕ):=
 5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
theorem uqZ (window:ResidualWindow f):
  exceptionalCount f+3*(three f).card<=275570:=by
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.exceptional f)
 have e:B.filter (ueK.exceptional f)=uc1.exceptions f:=by
  unfold B uc1.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ ueK.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:exceptionalCount f=B.card-(regular f).card:=rfl
 have h:=window.charge
 change (uc1.exceptions f).card+3*(three f).card<275571 at h
 omega
