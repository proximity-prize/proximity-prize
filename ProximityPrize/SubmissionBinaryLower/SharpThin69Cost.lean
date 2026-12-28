import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem uDcT:affineMoments 1048575 2820 16503 2821 = ![3980431,7483210280,0,7846703477745860,16597739531301930365,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbt:affineMoments 1048575 2820 16503 16503 = ![42570512,380321281282,0,398795329376299610,4424985891195510171755,0,0,0]:=by
 apply udB 1048575 2820 16503 2821 6841 0 2820 0 2821 0 0 (by decide) _ _ uDcT
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbu:affineMoments 1048575 2820 16503 16504 = ![42573332,380367819742,0,398844128438019320,4425791222111070545885,0,0,0]:=by
 rw[show (16504:ℕ)=16503+1 by decide,momentsNext,uDbt]
 decide +kernel
theorem ufc:affineMoments 1048575 2820 16503 19324 = ![46549532,449726663972,3739615630,471572071051235100,5696263094940615633040,70242635883645069815,66988669186720,5273792444830]:=by
 apply udB 1048575 2820 16503 16504 1410 1 2820 2 2818 2 (-2) (by decide) _ _ uDbu
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfF:affineMoments 1048575 2819 16499 2820 = ![3977610,7475255060,0,7838361836911970,16574216104150360565,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeZ:affineMoments 1048575 2819 16499 16500 = ![42548370,380049514700,0,398510361783079730,4421007918852774301805,0,0,0]:=by
 apply udB 1048575 2819 16499 2820 6840 0 2819 0 2820 0 0 (by decide) _ _ uBfF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBen:affineMoments 1048575 2819 16499 19318 = ![46521750,449341950750,3735639430,471168670446903000,5689947675951385365750,70150322454190932215,66900632145340,5266317189770]:=by
 apply udB 1048575 2819 16499 16500 1409 1 2818 2 2818 2 (-2) (by decide) _ _ uBeZ
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2819 16499 19319 = ![46521750,449341950750,3735639430,471168670446903000,5689947675951385365750,70150322454190932215,66900632145340,5266317189770]:=by
 rw[show (19319:ℕ)=19318+1 by decide,momentsNext,uBen]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1693,11341891464,170,86,428319,17377920972,(if q=1 then 28717715284 else 48747576120),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5552 27783 30126972756 443170000 q (341517871*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5h:rankKerD 5552 2820=68610673858/\localMoment 5552 2820=324453140521237:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5f:rankKerD 5551 2819=68564192514/\localMoment 5551 2819=324161505538235:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5g:rankKerD 5552 2819=68591525452/\localMoment 5552 2819=324335298711153:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5e:rankKerD 5550 2819=68536865215/\localMoment 5550 2819=323987774969495:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA67:rankKerD 6903 2820=110700454696/\localMoment 6903 2820=621173080443643:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA66:rankKerD 6901 2819=110598391239/\localMoment 6901 2819=620412770697335:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA65:rankKerD 6840 2820=108508852150/\localMoment 6840 2820=604392411273805:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA64:rankKerD 6838 2819=108408187419/\localMoment 6838 2819=603647814326207:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA71:rankKerD 8246 2820=162745686691/\localMoment 8246 2820=1056967471578375:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA70:rankKerD 8243 2819=162569404564/\localMoment 8243 2819=1055440024625547:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.u1U
