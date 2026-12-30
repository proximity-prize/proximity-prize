import ProximityPrize.SubmissionBinaryLower.TailPayer47
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucZ ucK
open udD (VJ)
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (VF)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
abbrev uhT (q:ℕ):=
 5940000000000000000*q-500000000*q-ASq q-ASp q
variable {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
variable {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K}
theorem uqZ (Wv:ANY f):
  VF f+3*(three f).card<=289412:=by
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.yY f)
 have e:B.filter (ueK.yY f)=uc1.BO0 f:=by
  unfold B uc1.BO0
  rw[Finset.filter_filter]
 have r:B.filter (fun i=>¬ ueK.yY f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:VF f=B.card-(regular f).card:=rfl
 have h:=Wv.charge
 change (uc1.BO0 f).card+3*(three f).card<289413 at h
 omega
