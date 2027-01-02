import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
import ProximityPrize.SubmissionBinaryLower.Bypass69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
open ubl lY Fl
def aWX(D:kA)(jS a t:K[X]):ℕ:=
 (Finset.univ.filter fun i:BinaryIRSProfile.Index=>D.k i=1/\t.eval (BinaryIRSProfile.domain i)≠0/\0<uhB D jS a (jK (BinaryIRSProfile.domain i))).card
def ukG(t:K[X]):ℕ:=
 50*(t.natDegree-(t.map jK).roots.toFinset.card)
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
open jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
def u54{D:kA}{s:pX D}{p q:K[X]}{R T:E}
    (A:CQ s p q R T)
    (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
    (r:K[X]):Prop:=
 ∀ (jS OY T₀:K[X]),T₀≠0->jS≠0->OY≠0 ->
  (∀ data:A.OR B r,um0 data jS OY T₀) ->
  (let x:=pU A B r
   jY.uiR .f 128 jS.natDegree OY.natDegree (ujD D jS OY) T₀.natDegree
    (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)
    (x 8-((sY.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (x 23) (aWX D jS OY T₀))
def u9Z{D:kA}{s:pX D}{p q:K[X]}{R T:E}
  (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (r:K[X]):Prop:=
 ufj (pU A B r)/\afU (pU A B r)/\u54 A B r
