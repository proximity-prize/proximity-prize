import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def H87:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594]
def Heh:List BF64:=[HE 18433010755362860723,HE 8556972696170984457,HE 11821946058436123297,HE 9987272087023918810,HE 17238781532404800204,HE 17990884516848347489,HE 8837484785089110965,HE 10809624825448730369,HE 1068195326101411974,HE 4451690038215092448,HE 9456366901015734698,HE 18254965420506210029,HE 14757212915094548533,HE 6239528568338144328,HE 11631134180490856360,1]
private theorem K2:Ai1=plus H87 (shift 6 Heh):=by decide+kernel
theorem FIF:LY=linear emb H87+(linear emb Heh)^(2^6):=by
 have t:=DnC (φ:=C) 21 le_rfl (X:Fld[X])
 rw[Dmq,K2,Agc,BXK,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY ucB ubQ ube
open scoped Classical BigOperators
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
end
end ProximityPrize.SubmissionBinaryLower.ucG
