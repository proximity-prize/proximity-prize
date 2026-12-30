import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
def JiV (x:ℕ->ℚ) (z db dp dt O7:ℚ):Prop:=
 uwU x z db dp dt O7 \/H9z x z db dp dt \/up6 x db dp O7 dt
def uoJ {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
    (A:Ym s p q R T)
    (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
    (r:K[X]):Prop:=
 ∀ (MG Qw tP:K[X]),tP≠0 ->MG≠0 ->Qw≠0 ->
  (∀ data:A.AFC B r,um0 data MG Qw tP) ->
  JiV (SV A B r)
    ((uby.Px (D.gj 2)).natDegree:ℚ)
    MG.natDegree Qw.natDegree tP.natDegree (ujD D MG Qw)
end ProximityPrize.SubmissionBinaryLower.T60
