import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem mGC:oN 1048575 2820 16503 2821 = ![3980431,7483210280,0,7846703477745860,16597739531301930365,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem mGo:oN 1048575 2820 16503 16503 = ![42570512,380321281282,0,398795329376299610,4424985891195510171755,0,0,0]:=by
 apply Iq 1048575 2820 16503 2821 6841 0 2820 0 2821 0 0 (by decide) _ _ mGC
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem mGp:oN 1048575 2820 16503 16504 = ![42573332,380367819742,0,398844128438019320,4425791222111070545885,0,0,0]:=by
 rw[show (16504:ℕ)=16503+1 by decide,Xp,mGo]
 decide+kernel
theorem Vi:oN 1048575 2820 16503 19324 = ![46549532,449726663972,3739615630,471572071051235100,5696263094940615633040,70242635883645069815,66988669186720,5273792444830]:=by
 apply Iq 1048575 2820 16503 16504 1410 1 2820 2 2818 2 (-2) (by decide) _ _ mGp
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem lqq:oN 1048575 2819 16499 2820 = ![3977610,7475255060,0,7838361836911970,16574216104150360565,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem lqc:oN 1048575 2819 16499 16500 = ![42548370,380049514700,0,398510361783079730,4421007918852774301805,0,0,0]:=by
 apply Iq 1048575 2819 16499 2820 6840 0 2819 0 2820 0 0 (by decide) _ _ lqq
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem lqi:oN 1048575 2819 16499 19318 = ![46521750,449341950750,3735639430,471168670446903000,5689947675951385365750,70150322454190932215,66900632145340,5266317189770]:=by
 apply Iq 1048575 2819 16499 16500 1409 1 2818 2 2818 2 (-2) (by decide) _ _ lqc
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem VA:oN 1048575 2819 16499 19319 = ![46521750,449341950750,3735639430,471168670446903000,5689947675951385365750,70150322454190932215,66900632145340,5266317189770]:=by
 rw[show (19319:ℕ)=19318+1 by decide,Xp,lqi]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,1411,3221561017,600,153,427693,14499357589,(if q=1 then 17715852581 else 28184616986),0,0⟩
theorem aqQ(q:ℕ)(hq:q=1\/q=2):
  uhe.ail 5552 27783 30202317344 458679999 q (408646347*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem ebC:rankKerD 5552 2820=68610673858/\tH 5552 2820=324453140521237:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ebA:rankKerD 5551 2819=68564192514/\tH 5551 2819=324161505538235:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ebB:rankKerD 5552 2819=68591525452/\tH 5552 2819=324335298711153:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem eby:rankKerD 5550 2819=68536865215/\tH 5550 2819=323987774969495:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ebQ:rankKerD 6903 2820=110700454696/\tH 6903 2820=621173080443643:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ebP:rankKerD 6901 2819=110598391239/\tH 6901 2819=620412770697335:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ebN:rankKerD 6853 2820=108959254271/\tH 6853 2820=607829916264543:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ebL:rankKerD 6851 2819=108858301564/\tH 6851 2819=607082093249035:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem eb7:rankKerD 8246 2820=162745686691/\tH 8246 2820=1056967471578375:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ebR:rankKerD 8243 2819=162569404564/\tH 8243 2819=1055440024625547:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.u1U
