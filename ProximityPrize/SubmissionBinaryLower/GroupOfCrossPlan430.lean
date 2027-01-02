import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ecN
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma nV7:oN 1048575 2858 21079 2859 = ![4088370,7789707640,0,8168088793759180,17510340351621242125,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nVW:oN 1048575 2858 21079 21079 = ![56170240,631131573290,0,661788711155733890,9351149996546498150195,0,0,0]:=by
 apply Iq 1048575 2858 21079 2859 9110 0 2858 0 2859 0 0 (by decide) _ _ nV7
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nVX:oN 1048575 2858 21079 21080 = ![56173098,631191817072,0,661851881275361887,9352481559498136698958,0,0,0]:=by
 rw[show (21080:ℕ)=21079+1 by decide,Xp,nVW]
 decide+kernel
lemma Vi:oN 1048575 2858 21079 23938 = ![60257180,721172991900,3892810350,756203883889093940,11433203920705267438780,91876498112272794635,87620348049520,5563798681870]:=by
 apply Iq 1048575 2858 21079 21080 1429 1 2858 2 2856 2 (-2) (by decide) _ _ nVX
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nS5:oN 1048575 2857 21075 2858 = ![4085511,7781536618,0,8159520868451041,17485853221090580863,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nSZ:oN 1048575 2857 21075 21076 = ![56143446,630732820350,0,661370588855985000,9343891528993050465130,0,0,0]:=by
 apply Iq 1048575 2857 21075 2858 9109 0 2857 0 2858 0 0 (by decide) _ _ nS5
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uBe7:oN 1048575 2857 21075 23932 = ![60224670,720633342418,3888726268,755638021010066788,11422339419648139595580,91761758007815448350,87510923243352,5556017145252]:=by
 apply Iq 1048575 2857 21075 21076 1428 1 2856 2 2856 2 (-2) (by decide) _ _ nSZ
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2857 21075 23933 = ![60224670,720633342418,3888726268,755638021010066788,11422339419648139595580,91761758007815448350,87510923243352,5556017145252]:=by
 rw[show (23933:ℕ)=23932+1 by decide,Xp,uBe7]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,766,11043331159,201,168,427678,7873251690,(if q=1 then 18914485697 else 33893460278),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 7133 32511 34683020537 245788000 q (753844165*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.ecN
namespace ProximityPrize.SubmissionBinaryLower.ecO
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma fv1:oN 1048575 2664 10097 2665 = ![3552445,6309142320,0,6615605753622840,13219634197176840030,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2664 10097 10097 = ![23355009,132659403780,0,139103304791976804,954133899352492938870,0,0,0]:=by
 apply Iq 1048575 2664 10097 2665 3716 0 2664 0 2665 0 0 (by decide) _ _ fv1
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2664 10097 10098 = ![23357673,132686302188,0,139131509786598288,954418685183186062818,0,0,0]:=by
 rw[show (10098:ℕ)=10097+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2664 10097 12762 = ![26906121,171667777248,3152795604,180006503695593696,1404917936955789150708,37784438273476453314,36034088713128,4200311499540]:=by
 apply Iq 1048575 2664 10097 10098 1332 1 2664 2 2662 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma fnl:oN 1048575 2663 10093 2664 = ![3549780,6302042760,0,6608161336045620,13199802268751125950,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2663 10093 10094 = ![23339585,132531315810,0,138968994979270535,952926899698307813880,0,0,0]:=by
 apply Iq 1048575 2663 10093 2664 3715 0 2663 0 2664 0 0 (by decide) _ _ fnl
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2663 10093 12756 = ![26885369,171468160878,3149247156,179797191001500107,1402732934324204575638,37727052173533691562,35979361002288,4194009456780]:=by
 apply Iq 1048575 2663 10093 10094 1331 1 2662 2 2662 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2663 10093 12757 = ![26885369,171468160878,3149247156,179797191001500107,1402732934324204575638,37727052173533691562,35979361002288,4194009456780]:=by
 rw[show (12757:ℕ)=12756+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,714,10706868683,134,170,427676,7339885505,(if q=1 then 18044657036 else 32420462654),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 3386 20753 22417517679 229104000 q (808675728*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.ecO
namespace ProximityPrize.SubmissionBinaryLower.ecS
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma nWa:oN 1048575 3400 15505 3401 = ![5785101,13112895600,0,13749847947322200,35065549727658440550,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nVM:oN 1048575 3400 15505 15505 = ![46944753,402174509156,0,421710059420684900,4418233229131638801150,0,0,0]:=by
 apply Iq 1048575 3400 15505 3401 6052 0 3400 0 3401 0 0 (by decide) _ _ nWa
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nVN:oN 1048575 3400 15505 15506 = ![46948153,402227226156,0,421765337143181600,4419090310218950134650,0,0,0]:=by
 rw[show (15506:ℕ)=15505+1 by decide,Xp,nVM]
 decide+kernel
lemma Vi:oN 1048575 3400 15505 18906 = ![52728153,498399682256,6553556100,522609357196905200,6100909496638342925700,118232655486408373050,112755570366600,11142683036100]:=by
 apply Iq 1048575 3400 15505 15506 1700 1 3400 2 3398 2 (-2) (by decide) _ _ nVN
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nS8:oN 1048575 3399 15501 3400 = ![5781700,13101332200,0,13737722860948900,35024324433989220550,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nSu:oN 1048575 3399 15501 15502 = ![46922449,401901983650,0,421424296046713399,4414374031777135082800,0,0,0]:=by
 apply Iq 1048575 3399 15501 3400 6051 0 3399 0 3400 0 0 (by decide) _ _ nS8
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nST:oN 1048575 3399 15501 18900 = ![52699049,497992836350,6547776100,522182748826840299,6094328290623164297750,118097482301282138050,112626659030000,11129581703900]:=by
 apply Iq 1048575 3399 15501 15502 1699 1 3398 2 3398 2 (-2) (by decide) _ _ nSu
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 3399 15501 18901 = ![52699049,497992836350,6547776100,522182748826840299,6094328290623164297750,118097482301282138050,112626659030000,11129581703900]:=by
 rw[show (18901:ℕ)=18900+1 by decide,Xp,nST]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,905,10841618355,185,144,427702,9304447203,(if q=1 then 20143968406 else 35636821560),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5200 29105 31339132759 293585056 q (637893680*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma k3n:rankKerD 5200 3400=68453028700/\tH 5200 3400=324353179903550:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3m:rankKerD 5200 3399=68437885200/\tH 5200 3399=324252878672550:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3l:rankKerD 5199 3399=68408308700/\tH 5199 3399=324069063289050:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ecS
namespace ProximityPrize.SubmissionBinaryLower.ecP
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma nWc:oN 1048575 3600 16487 3601 = ![6485401,15564962400,0,16321022666098800,44070841454133284700,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nVO:oN 1048575 3600 16487 16487 = ![52881444,481543623492,0,504934513719362700,5624647048148392243500,0,0,0]:=by
 apply Iq 1048575 3600 16487 3601 6443 0 3600 0 3601 0 0 (by decide) _ _ nWc
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nVP:oN 1048575 3600 16487 16488 = ![52885044,481602976692,0,504996749994574500,5625673137617809190100,0,0,0]:=by
 rw[show (16488:ℕ)=16487+1 by decide,Xp,nVO]
 decide+kernel
lemma Vi:oN 1048575 3600 16487 20088 = ![59365044,596217976092,7779239400,625179157438428900,7756291686018979542600,149171196874342859700,142260894907200,14004574919400]:=by
 apply Iq 1048575 3600 16487 16488 1800 1 3600 2 3598 2 (-2) (by decide) _ _ nVP
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nTa:oN 1048575 3599 16483 3600 = ![6481800,15551998800,0,16307429365710600,44021905572735764700,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nSw:oN 1048575 3599 16483 16484 = ![52857758,481236184278,0,504612140711360408,5620019989012293994278,0,0,0]:=by
 apply Iq 1048575 3599 16483 3600 6442 0 3599 0 3600 0 0 (by decide) _ _ nTa
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nSU:oN 1048575 3599 16483 20082 = ![59334158,595759444878,7772759400,624698353155963008,7748411291605411139778,149010262868732489700,142107416110800,13989022920600]:=by
 apply Iq 1048575 3599 16483 16484 1799 1 3598 2 3598 2 (-2) (by decide) _ _ nSw
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 3599 16483 20083 = ![59334158,595759444878,7772759400,624698353155963008,7748411291605411139778,149010262868732489700,142107416110800,13989022920600]:=by
 rw[show (20083:ℕ)=20082+1 by decide,Xp,nSU]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,958,10818762318,198,139,427707,9848528470,(if q=1 then 20665193636 else 36407235453),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5600 30887 33470563751 310785056 q (602644544*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma k3q:rankKerD 5600 3600=84409762200/\tH 5600 3600=428567734765100:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3p:rankKerD 5600 3599=84392078400/\tH 5600 3599=428442867754300:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3o:rankKerD 5599 3599=84358242200/\tH 5599 3599=428217140950500:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ecP
namespace ProximityPrize.SubmissionBinaryLower.ecQ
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma u8s:oN 1048575 2800 12959 2801 = ![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nVE:oN 1048575 2800 12959 12959 = ![32371680,231477088520,0,242721044612911400,2124624852336854301500,0,0,0]:=by
 apply Iq 1048575 2800 12959 2801 5079 0 2800 0 2801 0 0 (by decide) _ _ u8s
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nVF:oN 1048575 2800 12959 12960 = ![32374480,231513373720,0,242759092362582800,2125117913124845974100,0,0,0]:=by
 rw[show (12960:ℕ)=12959+1 by decide,Xp,nVE]
 decide+kernel
lemma Vi:oN 1048575 2800 12959 15760 = ![36294480,285973279920,3660626200,299864381188914000,2920262478443076708000,55117127417804713100,52563846272000,5125791346200]:=by
 apply Iq 1048575 2800 12959 12960 1400 1 2800 2 2798 2 (-2) (by decide) _ _ nVF
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma u6V:oN 1048575 2799 12955 2800 = ![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nSo:oN 1048575 2799 12955 12956 = ![32353122,231288224994,0,242523007081329072,2122393479625653944994,0,0,0]:=by
 apply Iq 1048575 2799 12955 2800 5078 0 2799 0 2800 0 0 (by decide) _ _ u6V
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nSv:oN 1048575 2799 12955 15754 = ![36270322,285692257194,3656706200,299569707835948872,2916474338380870217094,55040850479116763100,52491102834800,5118474013800]:=by
 apply Iq 1048575 2799 12955 12956 1399 1 2798 2 2798 2 (-2) (by decide) _ _ nSo
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2799 12955 15755 = ![36270322,285692257194,3656706200,299569707835948872,2916474338380870217094,55040850479116763100,52491102834800,5118474013800]:=by
 rw[show (15755:ℕ)=15754+1 by decide,Xp,nSv]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,754,11090295313,151,164,427682,7751574301,(if q=1 then 18839772462 else 33804856257),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 4400 24159 26166268215 241985056 q (765710604*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma k3f:rankKerD 4400 2800=40634508400/\tH 4400 2800=161615010952100:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3e:rankKerD 4400 2799=40623545400/\tH 4400 2799=161554554554100:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3d:rankKerD 4399 2799=40602828400/\tH 4399 2799=161446178631100:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ecQ
namespace ProximityPrize.SubmissionBinaryLower.ecR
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma nV8:oN 1048575 3000 14235 3001 = ![4504501,9009002000,0,9446609767649000,21257233629652162250,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nVI:oN 1048575 3000 14235 14235 = ![38212118,299484394306,0,314031793701912950,3017739406123035547250,0,0,0]:=by
 apply Iq 1048575 3000 14235 3001 5617 0 3000 0 3001 0 0 (by decide) _ _ nV8
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nVJ:oN 1048575 3000 14235 14236 = ![38215118,299527099306,0,314076573092789450,3018376840752162524750,0,0,0]:=by
 rw[show (14236:ℕ)=14235+1 by decide,Xp,nVI]
 decide+kernel
lemma Vi:oN 1048575 3000 14235 17236 = ![42715118,368086848806,4502249500,385966603424751450,4116016681594485869500,74285259066844274750,70844020882000,6754499249500]:=by
 apply Iq 1048575 3000 14235 14236 1500 1 3000 2 2998 2 (-2) (by decide) _ _ nVJ
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nS6:oN 1048575 2999 14231 3000 = ![4501500,8999999000,0,9437169451425500,21228912680981662250,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nSs:oN 1048575 2999 14231 14232 = ![38191884,299259505160,0,313795980612837884,3014829283210265532410,0,0,0]:=by
 apply Iq 1048575 2999 14231 3000 5616 0 2999 0 3000 0 0 (by decide) _ _ nS6
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nSD:oN 1048575 2999 14231 17230 = ![42688884,367754061660,4497749500,385617651203823384,4111113265293180432660,74189787902600249750,70752972385000,6745499250500]:=by
 apply Iq 1048575 2999 14231 14232 1499 1 2998 2 2998 2 (-2) (by decide) _ _ nSs
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2999 14231 17231 = ![42688884,367754061660,4497749500,385617651203823384,4111113265293180432660,74189787902600249750,70752972385000,6745499250500]:=by
 rw[show (17231:ℕ)=17230+1 by decide,Xp,nSD]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,808,10973621106,165,156,427690,8301271213,(if q=1 then 19272795167 else 34396057264),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 4800 26235 28291378951 259185056 q (714996596*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma k29:rankKerD 4800 3000=52038721900/\tH 4800 3000=224615211223650:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k28:rankKerD 4800 2999=52025578600/\tH 4800 2999=224536973325850:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3h:rankKerD 4799 2999=52001281900/\tH 4799 2999=224398780662550:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ecR
namespace ProximityPrize.SubmissionBinaryLower.dg0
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma nVZ:oN 1048575 2600 17917 2601 = ![3383901,5865428400,0,6150338651815800,11994697955703763950,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nVR:oN 1048575 2600 17917 17917 = ![43213159,414453875422,0,434585917719829450,5223516516011503863250,0,0,0]:=by
 apply Iq 1048575 2600 17917 2601 7658 0 2600 0 2601 0 0 (by decide) _ _ nVZ
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nVS:oN 1048575 2600 17917 17918 = ![43215759,414500459622,0,434634764743965750,5224391708142953950350,0,0,0]:=by
 rw[show (17918:ℕ)=17917+1 by decide,Xp,nVR]
 decide+kernel
lemma Vi:oN 1048575 2600 17917 20518 = ![46595759,477990942522,2931022900,501209291992166150,6476269751671993893600,59062238823033376450,56326199402200,3811062102900]:=by
 apply Iq 1048575 2600 17917 17918 1300 1 2600 2 2598 2 (-2) (by decide) _ _ nVS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nSe:oN 1048575 2599 17913 2600 = ![3381300,5858665800,0,6143247561902100,11976261121928143950,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nSI:oN 1048575 2599 17913 17914 = ![43190043,414157042208,0,434274665882409443,5218887974050611682458,0,0,0]:=by
 apply Iq 1048575 2599 17913 2600 7657 0 2599 0 2600 0 0 (by decide) _ _ nSe
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nSV:oN 1048575 2599 17913 20512 = ![46567443,477584051308,2927642900,500782636097533543,6469225559547073167208,58980315032943481450,56248070704800,3805203437100]:=by
 apply Iq 1048575 2599 17913 17914 1299 1 2598 2 2598 2 (-2) (by decide) _ _ nSI
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2599 17913 20513 = ![46567443,477584051308,2927642900,500782636097533543,6469225559547073167208,58980315032943481450,56248070704800,3805203437100]:=by
 rw[show (20513:ℕ)=20512+1 by decide,Xp,nSV]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,1341,10956084413,179,104,427742,13781554274,(if q=1 then 24735541535 else 42581412955),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 6200 28317 30642880571 435132496 q (430651481*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma k3t:rankKerD 6200 2600=81944616000/\tH 6200 2600=415104864363150:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3s:rankKerD 6200 2599=81918911100/\tH 6200 2599=414943036959750:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3r:rankKerD 6199 2599=81890056000/\tH 6199 2599=414743216254850:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.dg0
namespace ProximityPrize.SubmissionBinaryLower.ecN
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def tT:sN.qZ:=
 ⟨7133,2858,1260,1978,0,21079,32511,34687471037,245788000,753724129,753844165,5936200000000000000,true,299649629370,3,
  ⟨true,764,10724612443,207,169,427677,7853465855,18575981146,0,0⟩,⟨true,764,10724612443,207,169,427677,7853465855,33226344101,0,0⟩,
  60257180,721172991900,3892810350,756203883889093940,11433203920705267438780,91876498112272794635,87620348049520,5563798681870,
  60224670,720633342418,3888726268,755638021010066788,11422339419648139595580,91761758007815448350,87510923243352,5556017145252,
  120208799033,694420872029045,120174215672,694175015080939,120137533230,693884274340746,120208799033,694420872029045,120100856503,693593615119313,170984806343,1129487150095745,170846499073,1128284116940693,203978723960,1444084319962627,203773718122,1442153446931114⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 25099739775 2858 25094496900 2857 26347445025 (-2520) 1436 (-2520)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-13651234872180710481168) 45392066065821332 110584048707948758 55287747190802644 (-49381298562144340) 60577367760 (-3078181171123832)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-13651708830772606004798) 45392063837508542 110584424471296752 55288125668651346 (-49378293956580406) 441769294260 (-3078325053995748)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-13652199196193152063805) 45391919954636626 110584805271102432 55288506468457026 (-49378510952025230) 822569099940 (-3078037137140882)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-27302469726250893627834) 90784132071417994 221168097269179178 110575494308251834 (-98762597058771624) 121154735520 (-6156362338163582)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-27303417643434684675094) 90784127614792414 221168848795875166 110576251263949238 (-98756587847643756) 883538588520 (-6156650103907414)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-27304398374275776793108) 90783839849048582 221169610395486526 110577012863560598 (-98757021838533404) 1645138199880 (-6156074270197682)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:300866*1000000<=1000000*t+2436490*n₀+1218181*n₁-1087331*n₃-67688*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 ·apply sN.agm Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acz];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acC];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acA];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acD];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acB];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acE];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
