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
def low4:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594]
def high4:List BF64:=[elt 18433010755362860723,elt 8556972696170984457,elt 11821946058436123297,elt 9987272087023918810,elt 17238781532404800204,elt 17990884516848347489,elt 8837484785089110965,elt 10809624825448730369,elt 1068195326101411974,elt 4451690038215092448,elt 9456366901015734698,elt 18254965420506210029,elt 14757212915094548533,elt 6239528568338144328,elt 11631134180490856360,1]
private theorem uDJq:row21=plus low4 (shift 6 high4):=by decide +kernel
theorem split4:Ndom=linear emb low4+(linear emb high4)^(2^6):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJq,lplus,lshift,upX] at t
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
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
end
end ProximityPrize.SubmissionBinaryLower.ucG
