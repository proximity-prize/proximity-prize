import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Bypass69
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2
def HighRidge (t n₀ n₁ v:ℤ):Prop :=
 ((222000:ℤ)≤t ∧ 54354≤2*n₀+n₁-v) ∨
 ((235000:ℤ)≤t ∧ 46796≤2*n₀+n₁-v) ∨
 ((248000:ℤ)≤t ∧ 39238≤2*n₀+n₁-v) ∨
 ((255000:ℤ)≤t ∧ 35168≤2*n₀+n₁-v)
def uARE75 (t n₀ n₁ v e z:ℤ): Prop :=
 HighRidge t n₀ n₁ v /\
 0<=1007531176-1*t-2566*n₀-2566*n₁-344*v-2566*e-3386*z /\
 0 < -10227931844526906726342+35182513093581742*t+83607223516764124*n₀+41800018441574782*n₁-39788173917810936*v+71957958232*e-3072610735305506*z /\
 0 < -10228637224695279122822+35182510993163374*t+83607689572301148*n₀+41800486993010750*n₁-39786072429176952*v+543004859800*e-3072817686108578*z /\
 0 < -10229256149465775794278+35182304042360302*t+83608160279176924*n₀+41800957699886526*n₁-39786009325838968*v+1013711735576*e-3072403601062498*z /\
 0 < -20455863669974006926074+70365026121525410*t+167214446877548106*n₀+83600036805166264*n₁-79576347761391740*v+143915916464*e-6145221464878514*z /\
 0 < -20457274430310751719034+70365021920688674*t+167215378988622154*n₀+83600973908038200*n₁-79572144784123772*v+1086009719600*e-6145635366484658*z /\
 0 < -20458512279851745061946+70364608019082530*t+167216320402373706*n₀+83601915321789752*n₁-79572018577447804*v+2027423471152*e-6144807196392498*z
end ProximityPrize.SubmissionBinaryLower.ut2
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucl
open uby (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
def ujH (D:ubN):Prop:=
 (299369*1000000<=1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((denominator (D.gj 2)).natDegree:ℤ) \/
 301897*1000000<=1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((denominator (D.gj 2)).natDegree:ℤ) \/
 280163*1000000<=1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((denominator (D.gj 2)).natDegree:ℤ)+63*(ucu.nativeExceptional D:ℤ) \/
 283831*1000000<=1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)+128*(ucu.nativeExceptional D:ℤ) \/
 284848*1000000<=1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((denominator (D.gj 2)).natDegree:ℤ)+126*(ucu.nativeExceptional D:ℤ) \/
 285025*1000000<=1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)+117*(ucu.nativeExceptional D:ℤ) \/
 287071*1000000<=1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((denominator (D.gj 2)).natDegree:ℤ)+129*(ucu.nativeExceptional D:ℤ) \/
 296514*1000000<=1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)+144*(ucu.nativeExceptional D:ℤ) \/
 285098*1000000<=1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((denominator (D.gj 2)).natDegree:ℤ)+125*(ucu.nativeExceptional D:ℤ) \/
 (298041*1000000<=1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((denominator (D.gj 2)).natDegree:ℤ)+22780*(ucu.nativeExceptional D:ℤ) \/
 295823*1000000<=1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(ucu.nativeExceptional D:ℤ) \/
 279401*1000000<=1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((denominator (D.gj 2)).natDegree:ℤ)+104*(ucu.nativeExceptional D:ℤ) \/
 302349*1000000<=1000000*((D.W_F:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ) \/
 294240*1000000<=1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ) \/
 290820*1000000<=1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((denominator (D.gj 2)).natDegree:ℤ)+139*(ucu.nativeExceptional D:ℤ) \/
 291205*1000000<=1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ) \/
 296088*1000000<=1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ) \/
 289770*1000000<=1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((denominator (D.gj 2)).natDegree:ℤ)+135*(ucu.nativeExceptional D:ℤ) \/
 294869*1000000<=1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((denominator (D.gj 2)).natDegree:ℤ)+30003*(ucu.nativeExceptional D:ℤ) \/
 289299*1000000<=1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((denominator (D.gj 2)).natDegree:ℤ)+119*(ucu.nativeExceptional D:ℤ)) \/
 (293734*1000000<=1000000*((D.W_F:ℤ)-5242874)+2387812*(D.n0:ℤ)+1193814*(D.n1:ℤ)-
   1107063*(D.n3:ℤ)-79247*((denominator (D.gj 2)).natDegree:ℤ) \/
 294297*1000000<=1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((denominator (D.gj 2)).natDegree:ℤ) \/
 (292573*1000000<=1000000*((D.W_F:ℤ)-5242874)+2355321*(D.n0:ℤ)+1177491*(D.n1:ℤ)-
   1093916*(D.n3:ℤ)-82106*((denominator (D.gj 2)).natDegree:ℤ)+146691*((urW D).card:ℤ) \/ ¬ (0≤321323510+700*((D.W_F:ℤ)-5242874)+658*((D.n0:ℤ)+D.n1)+2110*(D.n3:ℤ)-2014*((ucu.nativeExceptional D:ℤ)+D.n3) ∨ 0≤(-1073354064)+700*((D.W_F:ℤ)-5242874)-2110*(D.n3:ℤ)+2672*((ucu.nativeExceptional D:ℤ)+D.n3) ∨ 0≤(-1023525965)+700*((D.W_F:ℤ)-5242874)+2800*((D.n0:ℤ)+D.n1)-4072*(D.n3:ℤ)+2672*((ucu.nativeExceptional D:ℤ)+D.n3) ∨ 0≤459886567588876-1000000000*((D.W_F:ℤ)-5242874)-1365497417*((D.n0:ℤ)+D.n1)+1699608650*(D.n3:ℤ)-558894241*((ucu.nativeExceptional D:ℤ)+D.n3))) \/
 297484*1000000<=1000000*((D.W_F:ℤ)-5242874)+2370798*(D.n0:ℤ)+1185232*(D.n1:ℤ)-
   1062815*(D.n3:ℤ)-72994*((denominator (D.gj 2)).natDegree:ℤ)+179412*((urW D).card:ℤ) \/
 ((((urW D).card:ℤ)+(D.n1:ℤ)<=51000 /\ 7296*(((urW D).card:ℤ)+((u2S D).card:ℤ))+320*((uiU.spots D).card:ℤ)<=450000000 /\ 0<=126617066-((D.W_F:ℤ)-5242874)+7296*(((urW D).card:ℤ)+((u2S D).card:ℤ))+320*((uiU.spots D).card:ℤ)-756*(D.n0:ℤ)-756*(D.n1:ℤ)+3236*(D.n3:ℤ)-756*(ucu.nativeExceptional D:ℤ) /\ 318707560000<=1000000*((D.W_F:ℤ)-5242874)+2561525*(D.n0:ℤ)+1280677*(D.n1:ℤ)-1201551*(D.n3:ℤ)+257936*((urW D).card:ℤ)+181857*((u2S D).card:ℤ)+332583*((uo7 D).card:ℤ)+61167*((uiU.spots D).card:ℤ)) \/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=51000 /\ 7296*(((urW D).card:ℤ)+((u2S D).card:ℤ))+600*((uiU.spots D).card:ℤ)<=450000000 /\ 0<=126617066-((D.W_F:ℤ)-5242874)+7296*(((urW D).card:ℤ)+((u2S D).card:ℤ))+600*((uiU.spots D).card:ℤ)-756*(D.n0:ℤ)-756*(D.n1:ℤ)+3236*(D.n3:ℤ)-756*(ucu.nativeExceptional D:ℤ) /\ (319313490000<=1000000*((D.W_F:ℤ)-5242874)+2561525*(D.n0:ℤ)+1280677*(D.n1:ℤ)-1201551*(D.n3:ℤ)+257936*((urW D).card:ℤ)+181857*((u2S D).card:ℤ)+332583*((uo7 D).card:ℤ)+106319*((uiU.spots D).card:ℤ) \/ (318854400000<=1000000*((D.W_F:ℤ)-5242874)+2561506*(D.n0:ℤ)+1280667*(D.n1:ℤ)-1201541*(D.n3:ℤ)+259001*((urW D).card:ℤ)+182159*((u2S D).card:ℤ)+332575*((uo7 D).card:ℤ)+106598*((uiU.spots D).card:ℤ) /\ 173513864000000<=600000000*((D.W_F:ℤ)-5242874)+1536915000*(D.n0:ℤ)+768406200*(D.n1:ℤ)-720930600*(D.n3:ℤ)-620941824*((urW D).card:ℤ)-666589224*((u2S D).card:ℤ)+199549800*((uo7 D).card:ℤ))))) \/
 ((((urW D).card:ℤ)+(D.n1:ℤ)<=80000 /\ 0<=1558452986-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2586*(D.n0:ℤ)-2586*(D.n1:ℤ)+2802*(D.n3:ℤ)-2586*(ucu.nativeExceptional D:ℤ) /\ 290994830000<=1000000*((D.W_F:ℤ)-5242874)+2349896*(D.n0:ℤ)+1174828*(D.n1:ℤ)-1187785*(D.n3:ℤ)-85475*((denominator (D.gj 2)).natDegree:ℤ)+156100*((urW D).card:ℤ)) \/
 ((((urW D).card:ℤ)+(D.n1:ℤ)<=80000 /\ 2702*((urW D).card:ℤ)+600*((uiU.spots D).card:ℤ)<=270000000 /\ 0<=1558452986-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2586*(D.n0:ℤ)-2586*(D.n1:ℤ)+2802*(D.n3:ℤ)-2586*(ucu.nativeExceptional D:ℤ)+600*((uiU.spots D).card:ℤ) /\ 291913860000<=1000000*((D.W_F:ℤ)-5242874)+2349900*(D.n0:ℤ)+1174830*(D.n1:ℤ)-1187820*(D.n3:ℤ)-85480*((denominator (D.gj 2)).natDegree:ℤ)+155800*((urW D).card:ℤ)+137100*((uiU.spots D).card:ℤ))) \/ (((urW D).card:ℤ)+(D.n1:ℤ)≤80000 /\ (D.n3:ℤ)≤10000 /\ 1328*((urW D).card:ℤ)+586*((uiU.spots D).card:ℤ)≤90000000 /\ 0≤837152878-((D.W_F:ℤ)-5242874)-1459*((denominator (D.gj 2)).natDegree:ℤ)+1328*((urW D).card:ℤ)-1342*(D.n0:ℤ)-1342*(D.n1:ℤ)+156*(D.n3:ℤ)-1342*(ucu.nativeExceptional D:ℤ)+586*((uiU.spots D).card:ℤ) /\ (0<(-290841694849505)+1000000000*((D.W_F:ℤ)-5242874)+2347598262*(D.n0:ℤ)+1173560531*(D.n1:ℤ)-1108896337*(D.n3:ℤ)+754*(ucu.nativeExceptional D:ℤ)-87196386*((denominator (D.gj 2)).natDegree:ℤ)+152512834*((urW D).card:ℤ)+190897331*((uiU.spots D).card:ℤ) /\ 0<(-290851728508936)+1000000000*((D.W_F:ℤ)-5242874)+2347604063*(D.n0:ℤ)+1173566332*(D.n1:ℤ)-1108866505*(D.n3:ℤ)+6555*(ucu.nativeExceptional D:ℤ)-87198487*((denominator (D.gj 2)).natDegree:ℤ)+152397287*((urW D).card:ℤ)+190926343*((uiU.spots D).card:ℤ) /\ 0<(-290860350371806)+1000000000*((D.W_F:ℤ)-5242874)+2347614777*(D.n0:ℤ)+1173574585*(D.n1:ℤ)-1108869503*(D.n3:ℤ)+12347*(ucu.nativeExceptional D:ℤ)-87194472*((denominator (D.gj 2)).natDegree:ℤ)+152391876*((urW D).card:ℤ)+190924214*((uiU.spots D).card:ℤ) /\ 0<(-290841694849797)+1000000000*((D.W_F:ℤ)-5242874)+2347598262*(D.n0:ℤ)+1173560531*(D.n1:ℤ)-1108896337*(D.n3:ℤ)+754*(ucu.nativeExceptional D:ℤ)-87196386*((denominator (D.gj 2)).natDegree:ℤ)+152512834*((urW D).card:ℤ)+190897331*((uiU.spots D).card:ℤ) /\ 0<(-290851728509234)+1000000000*((D.W_F:ℤ)-5242874)+2347604063*(D.n0:ℤ)+1173566332*(D.n1:ℤ)-1108866505*(D.n3:ℤ)+6555*(ucu.nativeExceptional D:ℤ)-87198487*((denominator (D.gj 2)).natDegree:ℤ)+152397287*((urW D).card:ℤ)+190926343*((uiU.spots D).card:ℤ) /\ 0<(-290860350372110)+1000000000*((D.W_F:ℤ)-5242874)+2347614777*(D.n0:ℤ)+1173574585*(D.n1:ℤ)-1108869503*(D.n3:ℤ)+12347*(ucu.nativeExceptional D:ℤ)-87194472*((denominator (D.gj 2)).natDegree:ℤ)+152391876*((urW D).card:ℤ)+190924214*((uiU.spots D).card:ℤ)))) \/
 ((((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)<=289412->0<=1787060694-((D.W_F:ℤ)-5242874)-3288*((denominator (D.gj 2)).natDegree:ℤ)
     -2770*(D.n0:ℤ)-2770*(D.n1:ℤ)-66*(D.n3:ℤ)-2770*(ucu.nativeExceptional D:ℤ)) /\
   294338000000<=1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)
     -1153087*(D.n3:ℤ)-81240*((denominator (D.gj 2)).natDegree:ℤ)) \/
  ((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)<=289412 ->
   ut2.uARE75 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (ucu.nativeExceptional D) (denominator (D.gj 2)).natDegree))))
end
section
def uqd {D:ubN} (s:ubh D):Prop:=
 ∃ (p q r:K[X]) (R T:E) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
  NativeInputs A r/\rationalOdd (udN D)≠0 /\
  1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ) /\
  1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318958000+1197*(D.n3:ℤ) /\
  1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322680000+1145*(D.n3:ℤ) /\
  (¬ ujH D)/\A.secondPhi B=0 /\
  StableGuard63 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) /\
  (FitsBare69 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ) /\ (((Fits60 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ) \/ T60.u9Z A B r) /\ ¬T60.uoJ A B r) \/ T60.uoJ A B r))
theorem uqd.uu3 {D:ubN} {s:ubh D} (h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=344954)/\D.n0+D.n1<=20272 /\
  D.n3<=22500/\195350<=(denominator (D.gj 2)).natDegree /\
  4*((D.W_F:ℤ)-5242874)+5*((D.n0:ℤ)+D.n1)<=1048577+((denominator (D.gj 2)).natDegree:ℤ) /\
  (D.W_F:ℤ)-5242874+((D.n0:ℤ)+D.n1)<=108829+((denominator (D.gj 2)).natDegree:ℤ) /\
  2*((D.W_F:ℤ)-5242874)+4*((D.n0:ℤ)+D.n1)<3*((denominator (D.gj 2)).natDegree:ℤ)+32500 /\
  (D.W_F:ℤ)-5242874+3*((D.n0:ℤ)+D.n1)<=348480:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad,zero,sg,h,_⟩:=h
 have sg63:=sg.short63
 simp only[terminalCoordinates] at sg63
 have sgi:1000*((D.W_F:ℤ)-5242874)+1266*(2*(D.n0:ℤ)+D.n1)<=318269000+1186*(D.n3:ℤ):=by
  exact_mod_cast sg63
 obtain ⟨lo,hi,den,ar,siz,gap,wid,rg,_⟩:=h
 simp only[terminalCoordinates] at lo hi siz gap wid rg
 have vl:D.n0+D.n1<=20272:=by exact_mod_cast lo
 have vh:D.n3<=22500:=by norm_cast at hi <;> omega
 have hd:195350<=(denominator (D.gj 2)).natDegree:=by exact_mod_cast den
 refine ⟨by omega,vl,vh,by omega,?_,?_,?_,?_⟩
 .apply (Int.cast_le (R:=ℚ)).mp;push_cast at siz ⊢;exact siz
 .apply (Int.cast_le (R:=ℚ)).mp;push_cast at gap ⊢;exact gap
 .apply (Int.cast_lt (R:=ℚ)).mp;push_cast at wid ⊢;exact wid
 .apply (Int.cast_le (R:=ℚ)).mp;push_cast at rg ⊢;exact rg
theorem uqd.area77x9 {D:ubN} {s:ubh D} (h:uqd s):D.n0+D.n1+D.n3<=24100:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad,zero,sg,fit,_⟩:=h
 have a:=fit.area
 simp only[terminalCoordinates] at a
 exact_mod_cast a
theorem uqd.boundStrong {D:ubN} {s:ubh D} (h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=344954)/\D.n0+D.n1<=20272 /\
  D.n3<=22500/\195350<=(denominator (D.gj 2)).natDegree:=by
 have:=h.uu3
 omega
theorem uqd.bound {D:ubN} {s:ubh D} (h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=344954)/\D.n0+D.n1<=20272 /\
  D.n3<=22500/\195350<=(denominator (D.gj 2)).natDegree:=by
 have:=h.boundStrong
 omega
theorem uqd.nonzero {D:ubN} {s:ubh D} (h:uqd s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,_,_,input,_⟩:=h
 exact input.bn
end
end
section
open ucl
open uby (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open ub2
def uAZU (D:ubN):Prop:=
 1000*cost D+1278*(2*D.n0+D.n1)<=317877000+1210*D.n3 /\
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(((tags47 D).card:ℤ)-D.n3)<295979000000 /\
 1000000*((D.W_F:ℤ)-5242874)+2475327*(D.n0:ℤ)+1237537*(D.n1:ℤ)-1099190*(D.n3:ℤ)-63112*((denominator (D.gj 2)).natDegree:ℤ)+48622*(((tags47 D).card:ℤ)-D.n3)<301986685084 /\
 1000000*((D.W_F:ℤ)-5242874)+2449384*(D.n0:ℤ)+1224559*(D.n1:ℤ)-1102810*(D.n3:ℤ)-68473*((denominator (D.gj 2)).natDegree:ℤ)+40456*(((tags47 D).card:ℤ)-D.n3)<298917634073 /\
 1000000*((D.W_F:ℤ)-5242874)+2297518*(D.n0:ℤ)+1148640*(D.n1:ℤ)-1098530*(D.n3:ℤ)-
     95867*((denominator (D.gj 2)).natDegree:ℤ)<287460*1000000 /\
 1000000*((D.W_F:ℤ)-5242874)+2254000*(D.n0:ℤ)+1127000*(D.n1:ℤ)-1068800*(D.n3:ℤ)-
     95867*((denominator (D.gj 2)).natDegree:ℤ)<287931*1000000 /\
 1000000*((D.W_F:ℤ)-5242874)+2457319*(D.n0:ℤ)+1228544*(D.n1:ℤ)-1085106*(D.n3:ℤ)-63156*((denominator (D.gj 2)).natDegree:ℤ)+50796*(((tags47 D).card:ℤ)-D.n3)<301839286233 /\
 1000000*((D.W_F:ℤ)-5242874)+2703115*(D.n0:ℤ)+1351504*(D.n1:ℤ)+190079*(D.n3:ℤ)-13118*((denominator (D.gj 2)).natDegree:ℤ)+514859*(((tags47 D).card:ℤ)-D.n3)<443609317341 /\
 1000000*((D.W_F:ℤ)-5242874)+2389827*(D.n0:ℤ)+1194786*(D.n1:ℤ)-1092226*(D.n3:ℤ)-75685*((denominator (D.gj 2)).natDegree:ℤ)+33948*(((tags47 D).card:ℤ)-D.n3)<295136890720
def ui1 {D:ubN} (s:ubh D):Prop:=
 ∃f:Twin s,f.C0.derivative=0/\¬ ujH D /\
 2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1) /\
 1000*cost D+1300*(2*D.n0+D.n1)<=318958000+1197*D.n3/\D.gj 1≠0/\uAZU D
theorem ui1.mu63 {D:ubN} {s:ubh D} (h:ui1 s):
  1000000*(cost D:ℤ)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-
  85519*((denominator (D.gj 2)).natDegree:ℤ)<291205000000:=by
 obtain ⟨_,_,bad,_⟩:=h
 by_contra paid
 apply bad
 unfold ujH
 iterate 9 right
 left
 iterate 6 right
 left
 have lo:=D.hWF_lo
 unfold cost at paid
 rw[show wY=1048575 from rfl] at paid lo
 have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
 omega
theorem ui1.nonzero {D:ubN} {s:ubh D} (h:ui1 s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,mid,_⟩:=h
 exact mid
theorem ui1.high49 {D:ubN} {s:ubh D} (h:ui1 s):
  2097166+11*D.n3<=7*cost D+8*(D.n0+D.n1):=by
 obtain ⟨f,_⟩:=h
 have hh:=f.cap.high
 have hs:=f.cap.syz
 have hr:=f.cap.raw
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
private theorem uBS0 (t n m v d:ℤ)
  (nn:0<= n) (mn:0<= m) (vn:0<= v)
  (h:2097166+11*v<=7*t+8*(n+m))
  (even:t-d+2097166+11*v<=7*t+8*(n+m)) (deg:d<=t)
  (sh:1000*t+1278*(2*n+m)<=317877000+1210*v)
  (width:1000*t+1266*(n+m)<=318269000+1186*v)
  (price:1000000*t+2416768*n+1208279*m-1140998*v-74453*d<295979000000)
  (low:1000000*t+2446384*n+1223102*m-1143624*v-74742*d<296088000000)
  (bonus: ¬ 295823*1000000<=1000000*t+2434298*n+1217079*m-1122903*v-74742*d)
  (extra:1000000*t+2460846*n+1230349*m-1146553*v-75293*d<296514000000)
  (no: ¬ 294297*1000000<=1000000*t+2378381*n+1189100*m-1098466*v-78933*d):
  t+n+m<=375731/\n+m+v<=112229/\v<=48450/\171333<= d /\
   t+n+m<=327281+v/\(100*t+200*(n+m)<=39661302/\250*t+493*(n+m)<=98545028)/\4*t+5*(n+m)<=1129748+d/\16*(t+n+m)+(n+m)<=3486273+7*d/\8*t+10*(n+m)<=2150290+2*d+4*v/\2*t+3*(n+m)<=679354+2*v/\t+n+m<=112229+d:=by
 push Not at no bonus
 refine ⟨?_,?_,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩<;>linarith
theorem ui1.low65 {D:ubN} {s:ubh D} (h:ui1 s):
  (denominator (D.gj 2)).natDegree<=cost D /\
  1000000*(cost D:ℤ)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<296088000000:=by
 have deg:=Twin.unP _ D.ucc
 have adeg:=(degABC D).1
 have lo:=D.hWF_lo
 obtain ⟨_,_,bad,_⟩:=h
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<296088000000:=by
  by_contra paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  omega
 unfold cost at adeg ⊢
 unfold wY at lo adeg ⊢
 omega
theorem ui1.all60 {D:ubN} {s:ubh D} (h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=375731)/\D.n0+D.n1+D.n3<=112229 /\
  D.n3<=48450/\171333<=(denominator (D.gj 2)).natDegree /\
   cost D+(D.n0+D.n1)<=327281+D.n3 /\
   (100*cost D+200*(D.n0+D.n1)<=39661302/\250*cost D+493*(D.n0+D.n1)<=98545028) /\
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1129748+(denominator (D.gj 2)).natDegree/\
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3486273+7*(denominator (D.gj 2)).natDegree/\
    8*cost D+10*(D.n0+D.n1)<=2150290+2*(denominator (D.gj 2)).natDegree+4*D.n3/\
    2*cost D+3*(D.n0+D.n1)<=679354+2*D.n3 /\
    cost D+(D.n0+D.n1)<=112229+(denominator (D.gj 2)).natDegree:=by
 have high:=h.high49
 obtain ⟨f,_,bad,_,sh,_,tail⟩:=h
 have width:=f.width63
 rw[loc_deg,low_card] at width
 obtain ⟨shB,tail,_⟩:=tail
 have even:=f.even67
 have deg:=Twin.unP _ D.ucc
 have adeg:=(degABC D).1
 have nrow: ¬uwT D:=by
  intro paid
  apply bad
  unfold ujH
  iterate 10 right
  right;left
  unfold uwT at paid
  omega
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<296088000000:=by
  by_contra paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  omega
 have extra:1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)<296514000000:=by
  by_contra paid
  apply bad
  unfold ujH
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  omega
 have bonus: ¬ 295823*1000000<=1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ):=by
  intro paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have lo:=D.hWF_lo
 unfold cost at high sh shB even adeg width ⊢
 unfold wY at high sh shB lo even adeg width ⊢
 have b:=uBS0 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 _
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) low63 bonus extra nrow
 omega
theorem ui1.narrow {D:ubN} {s:ubh D} (h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=375731)/\D.n0+D.n1<=112229 /\
  D.n3<=48450/\171333<=(denominator (D.gj 2)).natDegree:=by
 have:=h.all60
 omega
theorem ui1.bound {D:ubN} {s:ubh D} (h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=375731)/\D.n0+D.n1<=112229 /\
  D.n3<=48450/\171333<=(denominator (D.gj 2)).natDegree:=by
 have:=h.narrow
 omega
theorem ui1.uu3 {D:ubN} {s:ubh D} (h:ui1 s):
   (100*cost D+200*(D.n0+D.n1)<=39661302/\250*cost D+493*(D.n0+D.n1)<=98545028) /\
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1129748+(denominator (D.gj 2)).natDegree/\
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3486273+7*(denominator (D.gj 2)).natDegree:=
 by have pr:=h.all60;omega
