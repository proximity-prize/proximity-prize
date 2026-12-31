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
open ubl ubY ucB
def heavy79(D:ubN)(cut pole t:K[X]):ℕ:=
 (Finset.univ.filter fun i:BinaryIRSProfile.Index=>D.k i=1/\t.eval (BinaryIRSProfile.domain i)≠0/\0<uhB D cut pole (jK (BinaryIRSProfile.domain i))).card
def ukG(t:K[X]):ℕ :=
 50*(t.natDegree-(t.map jK).roots.toFinset.card)
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
def u54{D:ubN}{s:ubh D}{p q:K[X]}{R T:E}
    (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r:K[X]):Prop :=
 ∀ (cut pole T₀:K[X]),T₀≠0->cut≠0->pole≠0 ->
  (∀ data:A.TerminalData B r,um0 data cut pole T₀) ->
  (let x:=terminalCoordinates A B r
   ubf.uiR .f 128 cut.natDegree pole.natDegree (ujD D cut pole) T₀.natDegree
    (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)
    (x 8-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (x 23) (heavy79 D cut pole T₀))
def u9Z{D:ubN}{s:ubh D}{p q:K[X]}{R T:E}
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]):Prop :=
 ufj (terminalCoordinates A B r)/\lossE (terminalCoordinates A B r)/\u54 A B r
end ProximityPrize.SubmissionBinaryLower.T60
