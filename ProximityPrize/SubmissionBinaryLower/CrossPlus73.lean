import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma uwF:oN 1048575 2770 15407 2771 = ![3840606,7092319080,0,7436824933151460,15451863004855446015,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2770 15407 15407 = ![38848644,325262875602,0,341062467760825410,3536041838143176692085,0,0,0]:=by
 apply Iq 1048575 2770 15407 2771 6318 0 2770 0 2771 0 0 (by decide) _ _ uwF
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2770 15407 15408 = ![38851414,325305552992,0,341107218201209595,3536731308178175830380,0,0,0]:=by
 rw[show (15408:ℕ)=15407+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2770 15407 18178 = ![42687864,387957978072,3544239930,406802977744825800,4611312608751286424280,62406733284615723465,59515762484640,4909657883130]:=by
 apply Iq 1048575 2770 15407 15408 1385 1 2770 2 2768 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uvX:oN 1048575 2769 15403 2770 = ![3837835,7084643410,0,7428776421319045,15429568627079656465,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2769 15403 15404 = ![38827698,325020036718,0,340807833024535708,3532703584620274649728,0,0,0]:=by
 apply Iq 1048575 2769 15403 2770 6317 0 2769 0 2770 0 0 (by decide) _ _ uvX
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2769 15403 18172 = ![42661378,387610613238,3540403480,406438739722021428,4605938916117364500628,62322475635717305740,59435408042160,4902573239720]:=by
 apply Iq 1048575 2769 15403 15404 1384 1 2768 2 2768 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2769 15403 18173 = ![42661378,387610613238,3540403480,406438739722021428,4605938916117364500628,62322475635717305740,59435408042160,4902573239720]:=by
 rw[show (18173:ℕ)=18172+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,742,11013321604,164,168,427678,7631293401,(if q=1 then 18642517853 else 33470491409),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5136 26487 28221822795 238220000 q (777771137*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma uqL:rankKerD 5145 2770=57148889615/\tH 5145 2770=254020276213495:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqK:rankKerD 5145 2769=57132830030/\tH 5145 2769=253925927862885:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqM:rankKerD 5146 2770=57173565766/\tH 5146 2770=254166984509300:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqJ:rankKerD 5144 2769=57108166940/\tH 5144 2769=253779329518500:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqQ:rankKerD 6455 2770=94225473120/\tH 6455 2770=499246361777025:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqP:rankKerD 6453 2769=94134012104/\tH 6453 2769=498602046349577:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqO:rankKerD 6334 2770=90402253060/\tH 6334 2770=471830177217140:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqN:rankKerD 6331 2769=90282107019/\tH 6331 2769=470990847222415:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ecV
namespace ProximityPrize.SubmissionBinaryLower.ecV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def tT:sN.qZ:=
 ⟨5136,2770,1334,1183,0,15407,26487,28224484545,238220000,777654797,777771137,5936200000000000000,true,202986441833,3,
  ⟨true,741,11081917271,163,168,427678,7612097927,18691918046,0,0⟩,⟨true,741,11081917271,163,168,427678,7612097927,33578889538,0,0⟩,
  42687864,387957978072,3544239930,406802977744825800,4611312608751286424280,62406733284615723465,59515762484640,4909657883130,
  42661378,387610613238,3540403480,406438739722021428,4605938916117364500628,62322475635717305740,59435408042160,4902573239720,
  56927053601,252702465981460,56911061624,252608593301220,56886448385,252462507425115,56927053601,252702465981460,56861840685,252316478434540,94705077840,502717627943220,94613298314,502069912141572,89933951980,468503473302905,89814203454,467668497164100⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 19059947775 2770 19054704900 2769 20760998047 (-2668) (-302) (-2668)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-9652141459605351665180) 33175437467071516 76553262590943454 38272348203486610 (-36087038579924376) 48562055560 (-2983371097362020)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-9652868456696804242778) 33175435888600530 76553637991923586 38272725425846428 (-36085363349086788) 427605385178 (-2983502092290780)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-9653384709108261749633) 33175304893671770 76554016710921786 38273104144844628 (-36085320480594488) 806324383378 (-2983239960484610)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-19304282906799359371350) 66350874891481654 153106525083445030 76544696357757820 (-72174077113443408) 97124111120 (-5966742190887590)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-19305736900982264526546) 66350871734539682 153107275885405294 76545450802477456 (-72170726651768232) 855210770356 (-5967004180745110)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-19306769405805179540256) 66350609744682162 153108033323401694 76546208240473856 (-72170640914783632) 1612648766756 (-5966479917132770)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:291073285076<=1000000*t+2308008*n₀+1153875*n₁-1087569*n₃-89769*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b]
 ·apply sN.agm Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acz];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acC];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acA];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acD];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acB];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acE];linarith only[f,d,e,k,h,l,g,j,c,a,b]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
