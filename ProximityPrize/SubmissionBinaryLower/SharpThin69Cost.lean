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
private theorem a7:JrG 1048575 2820 16503 2821 = ![3980431,7483210280,0,7846703477745860,0xe657042a45b5c57d,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem a8:JrG 1048575 2820 16503 16503 = ![42570512,380321281282,0,0x588ce3d398f2a5a,0xefe103e77657b1a86b,0,0,0]:=by
 apply udB 1048575 2820 16503 2821 6841 0 2820 0 2821 0 0 (by decide) _ _ a7
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem a9:JrG 1048575 2820 16503 16504 = ![42573332,380367819742,0,0x588fa9f244c64f8,0xefec3103a9c44f67dd,0,0,0]:=by
 rw[show (16504:ℕ)=16503+1 by decide,JrM,a8]
 decide +kernel
theorem ufc:JrG 1048575 2820 16503 19324 = ![46549532,449726663972,3739615630,0x68b5c4cd5010f1c,0x134cb87d0c0ce98e890,0x3cecff92cbbc569f7,66988669186720,5273792444830]:=by
 apply udB 1048575 2820 16503 16504 1410 1 2820 2 2818 2 (-2) (by decide) _ _ a9
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ab:JrG 1048575 2819 16499 2820 = ![3977610,7475255060,0,7838361836911970,0xe60371bb9670e1f5,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ai:JrG 1048575 2819 16499 16500 = ![42548370,380049514700,0,0x587cb1009649332,0xefa9cf4eb15898106d,0,0,0]:=by
 apply udB 1048575 2819 16499 2820 6840 0 2819 0 2820 0 0 (by decide) _ _ ab
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aj:JrG 1048575 2819 16499 19318 = ![46521750,449341950750,3735639430,0x689ed68cf47ded8,0x13473e2f0a499c54cf6,0x3cd8802998928c0f7,66900632145340,5266317189770]:=by
 apply udB 1048575 2819 16499 16500 1409 1 2818 2 2818 2 (-2) (by decide) _ _ ai
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 2819 16499 19319 = ![46521750,449341950750,3735639430,0x689ed68cf47ded8,0x13473e2f0a499c54cf6,0x3cd8802998928c0f7,66900632145340,5266317189770]:=by
 rw[show (19319:ℕ)=19318+1 by decide,JrM,aj]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1693,11346036423,170,86,428239,17381163863,(if q=1 then 28725103134 else 48760730396),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5552 27783 30137952964 443170000 q (341454135*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem kWX:Jcl 5552 2820=68610673858/\JQS 5552 2820=324453140521237:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kWY:Jcl 5551 2819=68564192514/\JQS 5551 2819=324161505538235:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kWZ:Jcl 5552 2819=68591525452/\JQS 5552 2819=324335298711153:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kXa:Jcl 5550 2819=68536865215/\JQS 5550 2819=323987774969495:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kXb:Jcl 6903 2820=110700454696/\JQS 6903 2820=621173080443643:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kXc:Jcl 6901 2819=110598391239/\JQS 6901 2819=620412770697335:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kXd:Jcl 6840 2820=108508852150/\JQS 6840 2820=604392411273805:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kXe:Jcl 6838 2819=108408187419/\JQS 6838 2819=603647814326207:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kXf:Jcl 8246 2820=162745686691/\JQS 8246 2820=0x3c14e6aaebd07:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kXg:Jcl 8243 2819=162569404564/\JQS 8243 2819=0x3bfeac7bfe18b:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.u1U
