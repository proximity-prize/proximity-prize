import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.Fq
open Polynomial ubl
local notation (priority:=high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def fjm:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594]
def jmD:List BF64:=[iU 18433010755362860723,iU 8556972696170984457,iU 11821946058436123297,iU 9987272087023918810,iU 17238781532404800204,iU 17990884516848347489,iU 8837484785089110965,iU 10809624825448730369,iU 1068195326101411974,iU 4451690038215092448,iU 9456366901015734698,iU 18254965420506210029,iU 14757212915094548533,iU 6239528568338144328,iU 11631134180490856360,1]
private lemma nVd:aou=plus fjm (shift 6 jmD):=by decide+kernel
end
end ProximityPrize.SubmissionBinaryLower.Fq
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial Fq
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl lY Fl ubQ jZ
open scoped Classical BigOperators
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
