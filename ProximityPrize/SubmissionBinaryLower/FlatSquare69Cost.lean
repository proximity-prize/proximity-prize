import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uu8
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
private theorem mGE:oN 1048575 3288 20239 3289 = ![5410405,11859607760,0,12435682277138120,30669501415991888450,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem hDo:oN 1048575 3288 20239 20239 = ![61150480,667557984260,0,699984515792875220,9517996561705459415150,0,0,0]:=by
 apply Iq 1048575 3288 20239 3289 8475 0 3288 0 3289 0 0 (by decide) _ _ mGE
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem hDp:oN 1048575 3288 20239 20240 = ![61153768,667624530092,0,700054294083260792,9519408804524573006858,0,0,0]:=by
 rw[show (20240:ℕ)=20239+1 by decide,Xp,hDo]
 decide+kernel
theorem Vi:oN 1048575 3288 20239 23528 = ![66559240,782952977400,5927099500,820984808870451720,12102926059632960757040,136004566330430558390,129704199457280,9745632676780]:=by
 apply Iq 1048575 3288 20239 20240 1644 1 3288 2 3286 2 (-2) (by decide) _ _ hDp
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem lqs:oN 1048575 3287 20235 3288 = ![5407116,11848793528,0,12424342749225836,30632217048216298658,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem hC2:oN 1048575 3287 20235 20236 = ![61123666,667159000590,0,699566151563039580,9510876296621933304420,0,0,0]:=by
 apply Iq 1048575 3287 20235 3288 8474 0 3287 0 3288 0 0 (by decide) _ _ lqs
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem hC3:oN 1048575 3287 20235 23522 = ![66525850,782393887858,5921694028,820398561642096808,12091772703691644323990,135852589119988010990,129559262539832,9733783883252]:=by
 apply Iq 1048575 3287 20235 20236 1643 1 3286 2 3286 2 (-2) (by decide) _ _ hC2
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem VA:oN 1048575 3287 20235 23523 = ![66525850,782393887858,5921694028,820398561642096808,12091772703691644323990,135852589119988010990,129559262539832,9733783883252]:=by
 rw[show (23523:ℕ)=23522+1 by decide,Xp,hC3]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,870,9635644485,240,156,427690,8942877928,(if q=1 then 18576425261 else 32682529053),0,0⟩
theorem aqQ(q:ℕ)(hq:q=1\/q=2):
  uhe.ail 6991 33391 36133798310 282767999 q (657760346*q)
   (5939900000000000000*q) (agV q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem hAJ:rankKerD 6991 3288=128868654080/\tH 6991 3288=753978281657102:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAH:rankKerD 6990 3287=128796793591/\tH 6990 3287=753423247361660:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAI:rankKerD 6991 3287=128837355588/\tH 6991 3287=753744553882238:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAG:rankKerD 6989 3287=128756238169/\tH 6989 3287=753102032759582:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAD:rankKerD 8378 3288=191473852003/\tH 8378 3288=1294134017859340:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAC:rankKerD 8376 3287=191326439308/\tH 8376 3287=1292813231237018:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAB:rankKerD 8344 3288=189787912040/\tH 8344 3288=1278501500860690:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAA:rankKerD 8341 3287=189591958413/\tH 8341 3287=1276735445505038:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uu8
