import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecA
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
private lemma uwF:oN 1048575 2622 14441 2623 = ![3441376,6015525248,0,6307726379158976,12405720856210916048,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2622 14441 14441 = ![34434081,270429790910,0,283565874372001070,2756072111786757726785,0,0,0]:=by
 apply Iq 1048575 2622 14441 2623 5909 0 2622 0 2623 0 0 (by decide) _ _ uwF
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2622 14441 14442 = ![34436703,270467655212,0,283605577929034589,2756645470853878774664,0,0,0]:=by
 rw[show (14442:ℕ)=14441+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2622 14441 17064 = ![37874145,323113797726,3006042592,338809000807003086,3603490148906994323793,49652048272372483952,47351933989824,3941672918752]:=by
 apply Iq 1048575 2622 14441 14442 1311 1 2622 2 2620 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uvX:oN 1048575 2621 14437 2622 = ![3438753,6008647742,0,6300514801743779,12386812100228269514,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2621 14437 14438 = ![34414397,270215406194,0,283341075959710651,2753306625597474178154,0,0,0]:=by
 apply Iq 1048575 2621 14437 2622 5908 0 2621 0 2622 0 0 (by decide) _ _ uvX
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2621 14437 17058 = ![37849217,322806507684,3002605150,338486784202811921,3599026318072148527499,49581102569021314355,47284274821560,3935664271010]:=by
 apply Iq 1048575 2621 14437 14438 1310 1 2620 2 2620 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2621 14437 17059 = ![37849217,322806507684,3002605150,338486784202811921,3599026318072148527499,49581102569021314355,47284274821560,3935664271010]:=by
 rw[show (17059:ℕ)=17058+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,1291,11068931671,154,104,427742,13279039526,(if q=1 then 24345874045 else 42053327705),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 4844 24929 26634603255 419248656 q (446960450*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma uqL:rankKerD 4844 2622=47894928889/\tH 4844 2622=200702221852137:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqK:rankKerD 4844 2621=47880724546/\tH 4844 2621=200623434104269:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqM:rankKerD 5172 2622=55383440965/\tH 5172 2622=243865511693561:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma flo:rankKerD 4843 2621=47858763585/\tH 4843 2621=200500432551582:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqJ:rankKerD 5170 2621=55319454975/\tH 5170 2621=243489870129265:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqQ:rankKerD 6009 2622=77050058119/\tH 6009 2622=381330415441082:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqP:rankKerD 6007 2621=76970130627/\tH 6007 2621=380804239629898:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqO:rankKerD 5757 2622=70140166585/\tH 5757 2622=335577544328966:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqN:rankKerD 5754 2621=70038448771/\tH 5754 2621=334926279615649:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ecA
namespace ProximityPrize.SubmissionBinaryLower.ecA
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
 ⟨4844,2622,1166,913,327,14441,24929,26636810505,421455905,445486930,445597054,5936200000000000000,true,157742114695,2,
  ⟨true,1295,10927882661,156,104,427742,13319673221,24245458730,0,0⟩,⟨true,1295,10927882661,156,104,427742,13319673221,41832180231,0,0⟩,
  37874145,323113797726,3006042592,338809000807003086,3603490148906994323793,49652048272372483952,47351933989824,3941672918752,
  37849217,322806507684,3002605150,338486784202811921,3599026318072148527499,49581102569021314355,47284274821560,3935664271010,
  47894928889,200702221852137,47880724546,200623434104269,47858763585,200500432551582,55359752578,243725233813868,55295784796,243349754176744,77078141816,381519837281885,76998194440,380993463229637,70140166585,335577544328966,70038448771,334926279615649⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uqL,uqK,flo,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),uqO,uqN⟩
private lemma Xj:tT.agN 17891835225 2622 17886592350 2621 19194125111 (-2332) (-506) (-1678)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-4898857415153507940628) 16861008526329258 39128158715989492 19561762703303094 (-18565439347124776) 334862411445958 (-1531282840927988)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-4899404080285486872558) 16861007125908229 39128452330269452 19562057942694168 (-18564228235638512) 334221060920106 (-1531393937318538)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-4899802765124995657267) 16860896029517679 39128748926514980 19562354538939696 (-18564163879849388) 334434477944118 (-1531171617352084)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-9797714819311123913188) 33722017014809299 78256317344145626 39123525362694752 (-37130878652574496) 669724822139816 (-3062565678418534)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-9798808149575081777048) 33722014213967241 78256904572705546 39124115841476900 (-37128456429601968) 668442121088112 (-3062787871199634)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-9799605519254099346466) 33721792021186141 78257497765196602 39124709033967956 (-37128327718023720) 668868955136136 (-3062343231266726)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (width:0<=1301186054-1*t-2330*n₀-2330*n₁-504*n₃-1674*E-2622*tau)
  (f:1<=-290601564504560+1000000000*t+2320632483*n₀+1160179016*n₁-1101088056*n₃+19823068*E-90825385*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 ·apply sN.agm Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acz];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acC];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acA];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acD];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acB];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acE];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
