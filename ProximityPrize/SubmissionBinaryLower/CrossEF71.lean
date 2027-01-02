import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossFour73
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioCost6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.cfk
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
private lemma fv1:oN 1048575 2664 8133 2665 = ![3552445,6309142320,0,6615605753622840,13219634197176840030,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2664 8133 8133 = ![18121931,84962513858,0,89089545411167526,496519648324319396538,0,0,0]:=by
 apply Iq 1048575 2664 8133 2665 2734 0 2664 0 2665 0 0 (by decide) _ _ fv1
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2664 8133 8134 = ![18124595,84984180170,0,89112264160725810,496704419914476920310,0,0,0]:=by
 rw[show (8134:ℕ)=8133+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2664 8133 10798 = ![21673043,116996503358,3152795604,122679579645538818,800998963660425682488,31291566907964568114,29841998146872,4200311499540]:=by
 apply Iq 1048575 2664 8133 8134 1332 1 2664 2 2662 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma fnl:oN 1048575 2663 8129 2664 = ![3549780,6302042760,0,6608161336045620,13199802268751125950,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2663 8129 8130 = ![18108471,84868020108,0,88990461652466643,495784314117419448030,0,0,0]:=by
 apply Iq 1048575 2663 8129 2664 2733 0 2663 0 2664 0 0 (by decide) _ _ fnl
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2663 8129 10792 = ![21654255,116840945400,3149247156,122516465495577015,799558687844509650780,31241488486445988762,29794239587904,4194009456780]:=by
 apply Iq 1048575 2663 8129 8130 1331 1 2662 2 2662 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2663 8129 10793 = ![21654255,116840945400,3149247156,122516465495577015,799558687844509650780,31241488486445988762,29794239587904,4194009456780]:=by
 rw[show (10793:ℕ)=10792+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,714,10982820569,118,168,427678,7339842921,(if q=1 then 18320566338 else 32972298415),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 2679 18789 20249670137 229104000 q (808687633*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma dgK:rankKerD 2679 2664=12771524700/\tH 2679 2664=36260591009890:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma dgJ:rankKerD 2679 2663=12767934720/\tH 2679 2663=36244618205330:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ekL:rankKerD 2680 2664=12782256640/\tH 2680 2664=36298855287550:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma cKX:rankKerD 2678 2663=12757210803/\tH 2678 2663=36206396831840:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma niM:rankKerD 3854 2664=29057098725/\tH 3854 2664=103796311732940:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma niL:rankKerD 3852 2663=29015000538/\tH 3852 2663=103596818661762:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma hAc:rankKerD 2716 2664=13172155594/\tH 2716 2664=37695475347010:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma hAb:rankKerD 2713 2663=13135717463/\tH 2713 2663=37561197163690:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.cfk
namespace ProximityPrize.SubmissionBinaryLower.cfk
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
 ⟨2679,2664,1189,37,0,8133,18789,20249753387,229104000,808575745,808687633,5936200000000000000,true,83929732445,3,
  ⟨true,712,11269328932,115,168,427678,7321380678,18588612458,0,0⟩,⟨true,712,11269328932,115,168,427678,7321380678,33517621775,0,0⟩,
  21673043,116996503358,3152795604,122679579645538818,800998963660425682488,31291566907964568114,29841998146872,4200311499540,
  21654255,116840945400,3149247156,122516465495577015,799558687844509650780,31241488486445988762,29794239587904,4194009456780,
  12771524700,36260591009890,12767934720,36244618205330,12757210803,36206396831840,12771524700,36260591009890,12746492213,36168203989762,29295492874,104908538214082,29253174705,104707476215852,13172155594,37695475347010,13135717463,37561197163690⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,dgK,dgJ,cKX,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 11321464275 2664 11316221400 2663 12897691173 (-2378) (-2304) (-2378)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-4812699432936577142076) 17508988441482555 34675656068130238 17333534241482224 (-17320378334672754) 26923716000 (-2869156976419020)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-4813531930529583529536) 17508987640275120 34675966882100698 17333845849022542 (-17320035447275086) 339324431978 (-2869273498563792)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-4813983310838810227692) 17508871118130348 34676279095846426 17334158062768270 (-17319732949179982) 651538177706 (-2869040322981672)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-9625398859921202776700) 35017976861310855 69351312093375462 34667068461527268 (-34640756647924532) 53847432000 (-5738313949289592)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-9627063855107215551620) 35017975258895985 69351933721316382 34667691676607904 (-34640070873129196) 678648863956 (-5738546993579136)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-9627966615725668947932) 35017742214606441 69352558148807838 34668316104099360 (-34639465876938988) 1303076355412 (-5738080642414896)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:275145*1000000<=1000000*t+1978040*n₀+988800*n₁-987960*n₃-163660*tau):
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
lemma ibH(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:274945385020<=1000000*t+1980449*n₀+989979*n₁-989228*n₃+11*E-163876*tau):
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
end ProximityPrize.SubmissionBinaryLower.cfk
end
namespace ProximityPrize.SubmissionBinaryLower.cQr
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
local notation "K76" => BinaryIRSProfile.Field
local notation "I76" => BinaryIRSProfile.Index
private lemma fv1:oN 1048575 2484 7267 2485 = ![3088855,5115143880,0,5363609436399060,9993745282370548545,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2484 7267 7267 = ![14969734,63040370640,0,66102539333183964,329866690317779652375,0,0,0]:=
by
 apply Iq 1048575 2484 7267 2485 2391 0 2484 0 2485 0 0 (by decide) _ _ fv1
 all_goals first | (intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega) | decide+kernel
private lemma ulY:oN 1048575 2484 7267 7268 = ![14972218,63058421868,0,66121467396500178,330004240553898579513,0,0,0]:=
by
 rw[show (7268:ℕ)=7267+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2484 7267 9752 = ![18057346,88034075178,2556028134,92310307957061046,543124922678016768768,22806377770522361499,21749882013288,3175225563510]:=
by
 apply Iq 1048575 2484 7267 7268 1242 1 2484 2 2482 2 (-2) (by decide) _ _ ulY
 all_goals first | (intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega) | decide+kernel
private lemma fnl:oN 1048575 2483 7263 2484 = ![3086370,5108971140,0,5357136858639930,9977667399216869625,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2483 7263 7264 = ![14957500,62962924390,0,66021331152717970,329325592632569540755,0,0,0]:=
by
 apply Iq 1048575 2483 7263 2484 2390 0 2483 0 2484 0 0 (by decide) _ _ fnl
 all_goals first | (intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega) | decide+kernel
private lemma ulT:oN 1048575 2483 7263 9746 = ![18040144,87905110768,2552943006,92175079131225952,542047068371925175408,22766804171452161387,21712141644948,3170116592370]:=
by
 apply Iq 1048575 2483 7263 7264 1241 1 2482 2 2482 2 (-2) (by decide) _ _ ulS
 all_goals first | (intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega) | decide+kernel
lemma VA:oN 1048575 2483 7263 9747 = ![18040144,87905110768,2552943006,92175079131225952,542047068371925175408,22766804171452161387,21712141644948,3170116592370]:=
by
 rw[show (9747:ℕ)=9746+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,706,11386890083,104,168,427678,7261694253,(if q=1 then 18646487184 else 33663211110),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
 uhe.ail 2368 17203 18503841215 226659616 q (817396372*q)
  (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma dgK:rankKerD 2368 2484=9183229504/\tH 2368 2484=23585162956272:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma dgJ:rankKerD 2368 2483=9180424608/\tH 2368 2483=23573769468720:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma hXW:rankKerD 2367 2483=9171739968/\tH 2367 2483=23545910283792:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ekL:rankKerD 2390 2484=9375573260/\tH 2390 2484=24204225270120:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma cKX:rankKerD 2388 2483=9355137658/\tH 2388 2483=24135853435345:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma niM:rankKerD 3475 2484=21839873770/\tH 3475 2484=71100156900135:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma niL:rankKerD 3473 2483=21804994773/\tH 3473 2483=70949725275795:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma hAc:rankKerD 2403 2484=9490339314/\tH 2403 2484=24575379999507:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma hAb:rankKerD 2400 2483=9460900400/\tH 2400 2483=24477609636200:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.cQr
namespace ProximityPrize.SubmissionBinaryLower.cQr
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
local notation "K76" => BinaryIRSProfile.Field
local notation "I76" => BinaryIRSProfile.Index
private def tT:sN.qZ:=
 ⟨2368,2484,1119,35,22,7267,17203,18503989715,226808115,817292044,817396372,5936200000000000000,true,66274716092,3,
  ⟨true,705,10668949062,111,169,427677,7248180833,17915032743,0,0⟩,⟨true,705,10668949062,111,169,427677,7248180833,32207058939,0,0⟩,
  18057346,88034075178,2556028134,92310307957061046,543124922678016768768,22806377770522361499,21749882013288,3175225563510,
  18040144,87905110768,2552943006,92175079131225952,542047068371925175408,22766804171452161387,21712141644948,3170116592370,
  9183229504,23585162956272,9180424608,23573769468720,9171739968,23545910283792,9375573260,24204225270120,9355137658,24135853435345,22010432212,71822728633943,21975380259,71671176475171,9490339314,24575379999507,9460900400,24477609636200⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,dgK,dgJ,hXW,ekL,cKX,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),hAc,hAb⟩
private lemma Xj:tT.agN 10224654825 2484 10219411950 2483 11685756031 (-2238) (-2168) (-2194)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-4031284386201719279518) 14743978186542992 28372437216680136 14176718650518792 (-14178803580291894) (-8721658896718) (-2521425596553450)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-4031989227566324379790) 14743977519057664 28372691579879430 14176973656381446 (-14178523248328248) (-8491110202340) (-2521520055444672)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-4032354166337137944004) 14743883060166442 28372947046988598 14177229123490614 (-14178275771700600) (-8240665681556) (-2521331023512492)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-8062568767471036822710) 29487956355045840 56744874398644986 28353437283691578 (-28357607143235178) (-17443317782746) (-5042851190021772)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-8063978450200247023254) 29487955020075184 56745383125043574 28353947295416886 (-28357046479307886) (-16982220393990) (-5043040107804216)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-8064708327741874151682) 29487766102292740 56745894059261910 28354458229635222 (-28356551526052590) (-16481331352422) (-5042662043939856)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:273493363308<=1000000*t+1924341*n₀+961526*n₁-961668*n₃-592*E-171022*tau):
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
lemma Tr{c e:I76->K76}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K76[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K76)(P:K76->K76[X])(Az:K76->Finset I76)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
end ProximityPrize.SubmissionBinaryLower.cQr
namespace ProximityPrize.SubmissionBinaryLower.cV5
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
local notation "K76" => BinaryIRSProfile.Field
local notation "I76" => BinaryIRSProfile.Index
private lemma fv1:oN 1048575 2324 7989 2325 = ![2703975,4189358600,0,4392854599315700,7657843780257094025,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2324 7989 7989 = ![15869943,72079674008,0,75580926782695268,411646891731607423433,0,0,0]:=
by
 apply Iq 1048575 2324 7989 2325 2832 0 2324 0 2325 0 0 (by decide) _ _ fv1
 all_goals first | (intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega) | decide+kernel
private lemma ulY:oN 1048575 2324 7989 7990 = ![15872267,72098240444,0,75600395080624642,411802423963765192319,0,0,0]:=
by
 rw[show (7990:ℕ)=7989+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2324 7989 10314 = ![18572755,95765766970,2093327894,100417567523668630,630153907735219624970,20087093123976012519,19156566552116,2432970006950]:=
by
 apply Iq 1048575 2324 7989 7990 1162 1 2324 2 2322 2 (-2) (by decide) _ _ ulY
 all_goals first | (intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega) | decide+kernel
private lemma fnl:oN 1048575 2323 7985 2324 = ![2701650,4183955300,0,4387188836719850,7644676547984338625,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2323 7985 7986 = ![15857307,71994790722,0,75491920312336101,411006824385273873873,0,0,0]:=
by
 apply Iq 1048575 2323 7985 2324 2831 0 2323 0 2324 0 0 (by decide) _ _ fnl
 all_goals first | (intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega) | decide+kernel
private lemma ulT:oN 1048575 2323 7985 10308 = ![18555471,95630257668,2090627406,100275475886681403,628954830701883474030,20051315055462363687,19122445888560,2428786051650]:=
by
 apply Iq 1048575 2323 7985 7986 1161 1 2322 2 2322 2 (-2) (by decide) _ _ ulS
 all_goals first | (intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega) | decide+kernel
lemma VA:oN 1048575 2323 7985 10309 = ![18555471,95630257668,2090627406,100275475886681403,628954830701883474030,20051315055462363687,19122445888560,2428786051650]:=
by
 rw[show (10309:ℕ)=10308+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,625,10625070812,112,189,427657,6424350255,(if q=1 then 17047323915 else 30883556743),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
 uhe.ail 2640 17285 18594022715 200456528 q (923939783*q)
  (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma dgK:rankKerD 2640 2324=11166593530/\tH 2640 2324=29734991242705:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma dgJ:rankKerD 2640 2323=11163057324/\tH 2640 2323=29720629334781:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma hXW:rankKerD 2639 2323=11153488570/\tH 2639 2323=29688251172335:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ekL:rankKerD 2641 2324=11176169889/\tH 2641 2324=29767407888115:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma cKX:rankKerD 2639 2323=11153488570/\tH 2639 2323=29688251172335:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma niM:rankKerD 3757 2324=24761043147/\tH 3757 2324=83403731150563:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma niL:rankKerD 3755 2323=24723442024/\tH 3755 2323=83235158812511:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma hAc:rankKerD 2862 2324=13406589847/\tH 2862 2324=37550596745403:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma hAb:rankKerD 2859 2323=13370560680/\tH 2859 2323=37418792523615:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.cV5
namespace ProximityPrize.SubmissionBinaryLower.cV5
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
local notation "K76" => BinaryIRSProfile.Field
local notation "I76" => BinaryIRSProfile.Index
private def tT:sN.qZ:=
 ⟨2640,2324,1050,206,1,7989,17285,18594486215,200463277,923842175,923939783,5936200000000000000,true,63768864775,3,
  ⟨true,623,11018902642,108,189,427657,6408406680,17425212170,0,0⟩,⟨true,623,11018902642,108,189,427657,6408406680,31647305042,0,0⟩,
  18572755,95765766970,2093327894,100417567523668630,630153907735219624970,20087093123976012519,19156566552116,2432970006950,
  18555471,95630257668,2090627406,100275475886681403,628954830701883474030,20051315055462363687,19122445888560,2428786051650,
  11166593530,29734991242705,11163057324,29720629334781,11153488570,29688251172335,11176169889,29767407888115,11153488570,29688251172335,23782091005,79084892543055,23745455888,78922814234005,13237487119,36944670771595,13201735168,36814399772255⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,dgK,dgJ,cKX,ekL,cKX,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 10813953975 2324 10808711100 2323 12199522079 (-2100) (-1688) (-2098)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-4758925657050172606466) 17142230982309873 35351377662399610 17671405480474634 (-17594268910246994) 724959169860 (-2494801042655362)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-4759457210549802142012) 17142230295757446 35351586229225046 17671614755387866 (-17593928345982090) 933832664246 (-2494878395869384)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-4759757927622418976914) 17142152942543424 35351796057142646 17671824583305466 (-17593759684303562) 1143460745734 (-2494723589523284)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-9517851308949199517440) 34284461946064275 70702755286533498 35342810941821054 (-35188537801449228) 1449918338956 (-4989602082610236)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-9518914415948458588532) 34284460572959421 70703172420184370 35343229491647518 (-35187856672919420) 1867665327728 (-4989756789038280)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-9519515850093692258336) 34284305866531377 70703592076019570 35343649147482718 (-35187519349562364) 2286921490704 (-4989447176346080)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:277663951756<=1000000*t+2062239*n₀+1030870*n₁-1026443*n₃+42*E-145541*tau):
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
lemma Tr{c e:I76->K76}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K76[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K76)(P:K76->K76[X])(Az:K76->Finset I76)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
end ProximityPrize.SubmissionBinaryLower.cV5
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.b9W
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
lemma enY(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:287865304889<=1000000*t+2282276*n₀+1140995*n₁-1098913*n₃-99221*tau+95*E):
  F78.MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl F78.bJV;linarith only[d,e,k,h,l,g,a,c,j,b]
 ·apply sN.agm F78.bJV;linarith only[d,e,k,h,l,g,a,c,j,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI F78.cwa];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI F78.ugzRm20];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI F78.cwb];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI F78.cwf];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI F78.cwc];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI F78.cwg];linarith only[f,d,e,k,h,l,g,j,c,a,b]
end ProximityPrize.SubmissionBinaryLower.b9W
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.bNe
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
lemma enY(q:ℕ)(o:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (f:0<=n₀)(g:0<=n₁)(m:0<=n₃)(k:0<=E)(n:0<=tau)
  (d:t+2*(n₀+n₁)<=537680)(j:E+3*n₃<=299639)
  (c:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(e:t<=434716)(l:tau<=t)
  (a:16201532325+2796*tau<=OO n₀ n₁ n₃ E)
  (b:16196289450+2795*tau<=OO n₀ n₁ n₃ E-(t+5242874))
  (h:284764316086<=1000000*t+2228049*n₀+1113873*n₁-1112974*n₃-110522*tau+92*E):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl bJV;unfold OO at a b;linarith only[a,b,h,f,g,m,k,n,j,l,e,c,d]
 ·apply sN.agm bJV;unfold OO at a b;linarith only[a,b,h,f,g,m,k,n,j,l,e,c,d]
 · rcases o with rfl | rfl
   ·rw[sN.CI cwa];unfold OO at a b;linarith only[a,b,h,f,g,m,k,n,j,l,e,c,d]
   ·rw[sN.CI ugzRm20];unfold OO at a b;linarith only[a,b,h,f,g,m,k,n,j,l,e,c,d]
 · rcases o with rfl | rfl
   ·rw[sN.CI cwb];unfold OO at a b;linarith only[a,b,h,f,g,m,k,n,j,l,e,c,d]
   ·rw[sN.CI cwf];unfold OO at a b;linarith only[a,b,h,f,g,m,k,n,j,l,e,c,d]
 · rcases o with rfl | rfl
   ·rw[sN.CI cwc];unfold OO at a b;linarith only[a,b,h,f,g,m,k,n,j,l,e,c,d]
   ·rw[sN.CI cwg];unfold OO at a b;linarith only[a,b,h,f,g,m,k,n,j,l,e,c,d]
