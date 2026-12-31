import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2
def HighRidge(t n₀ n₁ v:ℤ):Prop :=
 ((200000:ℤ)<=t/\44000<=2*n₀+n₁-v) \/
 ((226200:ℤ)<=t/\28764<=2*n₀+n₁-v) \/
 ((240350:ℤ)<=t/\20545<=2*n₀+n₁-v) \/
 ((251400:ℤ)<=t/\14127<=2*n₀+n₁-v) \/
 ((260250:ℤ)<=t/\8986<=2*n₀+n₁-v)
def uARE75(t n₀ n₁ v e z:ℤ):Prop :=
 HighRidge t n₀ n₁ v /\
 0<=1110288068-1*t-2616*n₀-2616*n₁-394*v-2616*e-3386*z /\
 0 < -12196578179022757109422+41803429818798478*t+99340951603731412*n₀+49666200084204182*n₁-47275770902681184*v+73138656432*e-3650848175445378*z /\
 0 < -12197330000806971592228+41803427652742036*t+99341441687879218*n₀+49666692742247774*n₁-47273594278152138*v+568370148924*e-3651061593461046*z /\
 0 < -12197987705747916199795+41803214234726368*t+99341936562966562*n₀+49667187617335118*n₁-47273519744213142*v+1063245236268*e-3650634568257276*z /\
 0 < -24393156338896522974962+83606859571958882*t+198681903051482682*n₀+99332400090425064*n₁-94551541731132236*v+146277312864*e-7301696345158258*z /\
 0 < -24394659982464951940574+83606855239845998*t+198682883219778294*n₀+99333385406512248*n₁-94547188482074144*v+1136740297848*e-7302123181189594*z /\
 0 < -24395975392346841155708+83606428403814662*t+198683872969952982*n₀+99334375156686936*n₁-94547039414196152*v+2126490472536*e-7301269130782054*z
def uARE80b(t n₀ n₁ v e z:ℤ):Prop :=
 288695319827<1000000*t+2318706*n₀+1159278*n₁-1111318*v-95195*z
def uARE80c(t n₀ n₁ v e z:ℤ):Prop :=
 286113312195<1000000*t+2271143*n₀+1135500*n₁-1099954*v-103694*z
def uARE80m(t n₀ n₁ v e z:ℤ):Prop :=
 287026346862<1000000*t+2288812*n₀+1144333*n₁-1104532*v-100568*z
def uARE80q(t n₀ n₁ v e z:ℤ):Prop :=
 z<=432678/\287779515511<1000000*t+2302447*n₀+1151151*n₁-1107731*v-98060*z
def ARESquare80(t n₀ n₁ v e z:ℤ):Prop:=uARE75 t n₀ n₁ v e z\/uARE80b t n₀ n₁ v e z\/uARE80c t n₀ n₁ v e z\/uARE80m t n₀ n₁ v e z\/uARE80q t n₀ n₁ v e z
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
def ujH(D:ubN):Prop:=
 (300249*1000000<=1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((denominator (D.gj 2)).natDegree:ℤ) \/
 302880*1000000<=1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((denominator (D.gj 2)).natDegree:ℤ) \/
 280433*1000000<=1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((denominator (D.gj 2)).natDegree:ℤ)+63*(ucu.nativeExceptional D:ℤ) \/
 284690*1000000<=1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)+128*(ucu.nativeExceptional D:ℤ) \/
 285715*1000000<=1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((denominator (D.gj 2)).natDegree:ℤ)+126*(ucu.nativeExceptional D:ℤ) \/
 285921*1000000<=1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)+117*(ucu.nativeExceptional D:ℤ) \/
 288012*1000000<=1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((denominator (D.gj 2)).natDegree:ℤ)+129*(ucu.nativeExceptional D:ℤ) \/
 297636*1000000<=1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)+144*(ucu.nativeExceptional D:ℤ) \/
 285994*1000000<=1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((denominator (D.gj 2)).natDegree:ℤ)+125*(ucu.nativeExceptional D:ℤ) \/
 (299181*1000000<=1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((denominator (D.gj 2)).natDegree:ℤ)+22780*(ucu.nativeExceptional D:ℤ) \/
 296892*1000000<=1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(ucu.nativeExceptional D:ℤ) \/
 280195*1000000<=1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((denominator (D.gj 2)).natDegree:ℤ)+104*(ucu.nativeExceptional D:ℤ) \/
 302920*1000000<=1000000*((D.W_F:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ) \/
 294897*1000000<=1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ) \/
 291241*1000000<=1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((denominator (D.gj 2)).natDegree:ℤ)+139*(ucu.nativeExceptional D:ℤ) \/
 291981*1000000<=1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ) \/
 297101*1000000<=1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ) \/
 290369*1000000<=1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((denominator (D.gj 2)).natDegree:ℤ)+135*(ucu.nativeExceptional D:ℤ) \/
 295961*1000000<=1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((denominator (D.gj 2)).natDegree:ℤ)+30003*(ucu.nativeExceptional D:ℤ) \/
 290282*1000000<=1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((denominator (D.gj 2)).natDegree:ℤ)+119*(ucu.nativeExceptional D:ℤ)) \/
 (294516*1000000<=1000000*((D.W_F:ℤ)-5242874)+2387812*(D.n0:ℤ)+1193814*(D.n1:ℤ)-
   1107063*(D.n3:ℤ)-79247*((denominator (D.gj 2)).natDegree:ℤ) \/
 294721*1000000<=1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((denominator (D.gj 2)).natDegree:ℤ) \/
 (293504*1000000<=1000000*((D.W_F:ℤ)-5242874)+2355321*(D.n0:ℤ)+1177491*(D.n1:ℤ)-
   1093916*(D.n3:ℤ)-82106*((denominator (D.gj 2)).natDegree:ℤ)+146691*((urW D).card:ℤ) \/
 ((0<=19493348-((D.W_F:ℤ)-5242874)-944*(D.n0:ℤ)-944*(D.n1:ℤ)+5746*(D.n3:ℤ)/\3188667082041<=10000000*((D.W_F:ℤ)-5242874)+25359682*(D.n0:ℤ)+12679033*(D.n1:ℤ)-12110500*(D.n3:ℤ)) \/
  (0<=19730447-((D.W_F:ℤ)-5242874)-1232*(D.n0:ℤ)-1232*(D.n1:ℤ)+6968*(D.n3:ℤ)/\3204031884844<=10000000*((D.W_F:ℤ)-5242874)+24880840*(D.n0:ℤ)+12439614*(D.n1:ℤ)-11617203*(D.n3:ℤ)) \/
  (0<=9179738-((D.W_F:ℤ)-5242874)-266*(D.n0:ℤ)-266*(D.n1:ℤ)+1552*(D.n3:ℤ)+652*((uiU.spots D).card:ℤ)/\3195856837851<=10000000*((D.W_F:ℤ)-5242874)+25160181*(D.n0:ℤ)+12576842*(D.n1:ℤ)-11896505*(D.n3:ℤ)+3261143*((uiU.spots D).card:ℤ)/\0<=3375023-((D.W_F:ℤ)-5242874)-172*(D.n0:ℤ)-172*(D.n1:ℤ)+1070*(D.n3:ℤ)+384*10000/\3198728382941<=10000000*((D.W_F:ℤ)-5242874)+25276482*(D.n0:ℤ)+12633427*(D.n1:ℤ)-11886707*(D.n3:ℤ)+3123203*10000) \/
  (0<=27161576-((D.W_F:ℤ)-5242874)-244*(D.n0:ℤ)-244*(D.n1:ℤ)+1414*(D.n3:ℤ)+824*((uiU.spots D).card:ℤ)/\3198895522313<=10000000*((D.W_F:ℤ)-5242874)+25197843*(D.n0:ℤ)+12595210*(D.n1:ℤ)-11836191*(D.n3:ℤ)+3998529*((uiU.spots D).card:ℤ)/\0<=3375023-((D.W_F:ℤ)-5242874)-172*(D.n0:ℤ)-172*(D.n1:ℤ)+1070*(D.n3:ℤ)+384*10000/\3198728382941<=10000000*((D.W_F:ℤ)-5242874)+25276482*(D.n0:ℤ)+12633427*(D.n1:ℤ)-11886707*(D.n3:ℤ)+3123203*10000) \/
   (0<=3375023-((D.W_F:ℤ)-5242874)-172*(D.n0:ℤ)-172*(D.n1:ℤ)+1070*(D.n3:ℤ)+384*((uiU.spots D).card:ℤ)/\3198728382941<=10000000*((D.W_F:ℤ)-5242874)+25276482*(D.n0:ℤ)+12633427*(D.n1:ℤ)-11886707*(D.n3:ℤ)+3123203*((uiU.spots D).card:ℤ)))) \/
 298516*1000000<=1000000*((D.W_F:ℤ)-5242874)+2370798*(D.n0:ℤ)+1185232*(D.n1:ℤ)-
   1062815*(D.n3:ℤ)-72994*((denominator (D.gj 2)).natDegree:ℤ)+179412*((urW D).card:ℤ) \/
 ((((urW D).card:ℤ)+(D.n1:ℤ)<=60000/\3648*(((urW D).card:ℤ)+((u2S D).card:ℤ))+160*((D.W_F:ℤ)-5242874)<=290000000/\0<=(-1274248)-((D.W_F:ℤ)-5242874)+3648*(((urW D).card:ℤ)+((u2S D).card:ℤ))+160*((uiU.spots D).card:ℤ)-378*(D.n0:ℤ)-378*(D.n1:ℤ)+2752*(D.n3:ℤ)/\319407003010<=1000000*((D.W_F:ℤ)-5242874)+2572029*(D.n0:ℤ)+1285841*(D.n1:ℤ)-1209858*(D.n3:ℤ)+256814*((urW D).card:ℤ)+183251*((u2S D).card:ℤ)+333990*((uo7 D).card:ℤ)+63952*((uiU.spots D).card:ℤ)) \/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=60000/\3648*(((urW D).card:ℤ)+((u2S D).card:ℤ))+476*((D.W_F:ℤ)-5242874)<=290000000/\0<=(-1274248)-((D.W_F:ℤ)-5242874)+3648*(((urW D).card:ℤ)+((u2S D).card:ℤ))+476*((uiU.spots D).card:ℤ)-378*(D.n0:ℤ)-378*(D.n1:ℤ)+2752*(D.n3:ℤ)/\(319736502724<=1000000*((D.W_F:ℤ)-5242874)+2572029*(D.n0:ℤ)+1285841*(D.n1:ℤ)-1209858*(D.n3:ℤ)+256814*((urW D).card:ℤ)+183251*((u2S D).card:ℤ)+333990*((uo7 D).card:ℤ)+175269*((uiU.spots D).card:ℤ)\/(320272325760<=1000000*((D.W_F:ℤ)-5242874)+2572025*(D.n0:ℤ)+1285839*(D.n1:ℤ)-1209855*(D.n3:ℤ)+257419*((urW D).card:ℤ)+183331*((u2S D).card:ℤ)+333988*((uo7 D).card:ℤ)+379887*((uiU.spots D).card:ℤ)/\409735653677400<=1350000000*((D.W_F:ℤ)-5242874)+3472239150*(D.n0:ℤ)+1735885350*(D.n1:ℤ)-1633308300*(D.n3:ℤ)-292682412*((urW D).card:ℤ)-391992462*((u2S D).card:ℤ)+450886500*((uo7 D).card:ℤ))))) \/
 ((((urW D).card:ℤ)+(D.n1:ℤ)<=80000/\0<=801754322-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ)/\292027152550<=1000000*((D.W_F:ℤ)-5242874)+2349896*(D.n0:ℤ)+1174828*(D.n1:ℤ)-1187785*(D.n3:ℤ)-85475*((denominator (D.gj 2)).natDegree:ℤ)+156100*((urW D).card:ℤ)) \/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=80000/\2702*((urW D).card:ℤ)+600*((D.W_F:ℤ)-5242874)<=270000000/\0<=801754322-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ)/\292824179590<=1000000*((D.W_F:ℤ)-5242874)+2349900*(D.n0:ℤ)+1174830*(D.n1:ℤ)-1187820*(D.n3:ℤ)-85480*((denominator (D.gj 2)).natDegree:ℤ)+155800*((urW D).card:ℤ)+137100*((uiU.spots D).card:ℤ))) \/
 ((((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)<=296264->0<=1787079676-((D.W_F:ℤ)-5242874)-3288*((denominator (D.gj 2)).natDegree:ℤ)
     -2770*(D.n0:ℤ)-2770*(D.n1:ℤ)-66*(D.n3:ℤ)-2770*(ucu.nativeExceptional D:ℤ)) /\
   295443361945<=1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)
     -1153087*(D.n3:ℤ)-81240*((denominator (D.gj 2)).natDegree:ℤ)) \/
  ((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)<=296264 ->
   ut2.ARESquare80 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (ucu.nativeExceptional D) (denominator (D.gj 2)).natDegree))))
end
section
def uqd{D:ubN}(s:ubh D):Prop:=
 ∃ (p q r:K[X])(R T:E)(A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
  NativeInputs A r/\rationalOdd (udN D)≠0 /\
  1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<336766001+1053*(D.n3:ℤ) /\
  1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320179000+1197*(D.n3:ℤ) /\
  1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=324074000+1145*(D.n3:ℤ) /\
  (¬ ujH D)/\A.secondPhi B=0 /\
  StableGuard63 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) /\
  (FitsBare69 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)/\(((Fits60 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)\/T60.u9Z A B r) /\ ¬T60.uoJ A B r)\/T60.uoJ A B r))
theorem uqd.uu3{D:ubN}{s:ubh D}(h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=347630)/\D.n0+D.n1<=20272 /\
  D.n3<=23813/\193329<=(denominator (D.gj 2)).natDegree /\
  4*((D.W_F:ℤ)-5242874)+5*((D.n0:ℤ)+D.n1)<=1048577+((denominator (D.gj 2)).natDegree:ℤ) /\
  (D.W_F:ℤ)-5242874+((D.n0:ℤ)+D.n1)<=118694+((denominator (D.gj 2)).natDegree:ℤ) /\
  2*((D.W_F:ℤ)-5242874)+4*((D.n0:ℤ)+D.n1)<3*((denominator (D.gj 2)).natDegree:ℤ)+32500 /\
  (D.W_F:ℤ)-5242874+3*((D.n0:ℤ)+D.n1)<=348200:=by
 obtain⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad,zero,sg,h,_⟩:=h
 have sg63:=sg.short63
 simp only[terminalCoordinates] at sg63
 have sgi:1000*((D.W_F:ℤ)-5242874)+1266*(2*(D.n0:ℤ)+D.n1)<=319387000+1186*(D.n3:ℤ):=by
  exact_mod_cast sg63
 obtain⟨lo,hi,den,ar,siz,gap,wid,rg,_⟩:=h
 simp only[terminalCoordinates] at lo hi siz gap wid rg
 have vl:D.n0+D.n1<=20272:=by exact_mod_cast lo
 have vh:D.n3<=23813:=by norm_cast at hi<;>omega
 have hd:193329<=(denominator (D.gj 2)).natDegree:=by exact_mod_cast den
 refine⟨by omega,vl,vh,by omega,?_,?_,?_,?_⟩
 ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at siz ⊢;exact siz
 ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at gap ⊢;linarith only[gap]
 ·apply(Int.cast_lt (R:=ℚ)).mp;push_cast at wid ⊢;exact wid
 ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at rg ⊢;exact rg
theorem uqd.area77x9{D:ubN}{s:ubh D}(h:uqd s):D.n0+D.n1+D.n3<=24100:=by
 obtain⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad,zero,sg,fit,_⟩:=h
 have a:=fit.area
 simp only[terminalCoordinates] at a
 exact_mod_cast a
theorem uqd.boundStrong{D:ubN}{s:ubh D}(h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=347630)/\D.n0+D.n1<=20272 /\
  D.n3<=23813/\193329<=(denominator (D.gj 2)).natDegree:=by
 have:=h.uu3
 omega
theorem uqd.bound{D:ubN}{s:ubh D}(h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=347630)/\D.n0+D.n1<=20272 /\
  D.n3<=23813/\193329<=(denominator (D.gj 2)).natDegree:=by
 have:=h.boundStrong
 omega
theorem uqd.nonzero{D:ubN}{s:ubh D}(h:uqd s):
  D.gj 1≠0:=by
 obtain⟨_,_,_,_,_,_,_,input,_⟩:=h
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
def uAZU(D:ubN):Prop:=
 1000*cost D+1278*(2*D.n0+D.n1)<=318991000+1210*D.n3 /\
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
  1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
  33295*(((tags47 D).card:ℤ)-D.n3)<296909000000 /\
 1000000*((D.W_F:ℤ)-5242874)+2475327*(D.n0:ℤ)+1237537*(D.n1:ℤ)-1099190*(D.n3:ℤ)-63112*((denominator (D.gj 2)).natDegree:ℤ)+48622*(((tags47 D).card:ℤ)-D.n3)<303030415110 /\
 1000000*((D.W_F:ℤ)-5242874)+2449384*(D.n0:ℤ)+1224559*(D.n1:ℤ)-1102810*(D.n3:ℤ)-68473*((denominator (D.gj 2)).natDegree:ℤ)+40456*(((tags47 D).card:ℤ)-D.n3)<299859947934 /\
 1000000*((D.W_F:ℤ)-5242874)+2297518*(D.n0:ℤ)+1155158*(D.n1:ℤ)-1107443*(D.n3:ℤ)-
   95867*((denominator (D.gj 2)).natDegree:ℤ)<288494*1000000 /\
 1000000*((D.W_F:ℤ)-5242874)+2254000*(D.n0:ℤ)+1127000*(D.n1:ℤ)-1068800*(D.n3:ℤ)-
   95867*((denominator (D.gj 2)).natDegree:ℤ)<288880*1000000 /\
 1000000*((D.W_F:ℤ)-5242874)+2457319*(D.n0:ℤ)+1228544*(D.n1:ℤ)-1085106*(D.n3:ℤ)-63156*((denominator (D.gj 2)).natDegree:ℤ)+50796*(((tags47 D).card:ℤ)-D.n3)<303074550872 /\
 1000000*((D.W_F:ℤ)-5242874)+2703115*(D.n0:ℤ)+1351504*(D.n1:ℤ)+190079*(D.n3:ℤ)-13118*((denominator (D.gj 2)).natDegree:ℤ)+514859*(((tags47 D).card:ℤ)-D.n3)<447994503029 /\
 1000000*((D.W_F:ℤ)-5242874)+2389827*(D.n0:ℤ)+1194786*(D.n1:ℤ)-1092226*(D.n3:ℤ)-75685*((denominator (D.gj 2)).natDegree:ℤ)+33948*(((tags47 D).card:ℤ)-D.n3)<296230208371 /\
 10000000*((D.W_F:ℤ)-5242874)+24870083*(D.n0:ℤ)+12433986*(D.n1:ℤ)-10724534*(D.n3:ℤ)+609762*(((tags47 D).card:ℤ)-D.n3)-575879*((denominator (D.gj 2)).natDegree:ℤ)<=3069217877999
def ui1{D:ubN}(s:ubh D):Prop:=
 ∃f:Twin s,f.C0.derivative=0/\¬ ujH D /\
 2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1) /\
 1000*cost D+1300*(2*D.n0+D.n1)<=320179000+1197*D.n3/\D.gj 1≠0/\uAZU D
theorem ui1.mu63{D:ubN}{s:ubh D}(h:ui1 s):
  1000000*(cost D:ℤ)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-
  85519*((denominator (D.gj 2)).natDegree:ℤ)<291981000000:=by
 obtain⟨_,_,bad,_⟩:=h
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
theorem ui1.nonzero{D:ubN}{s:ubh D}(h:ui1 s):
  D.gj 1≠0:=by
 obtain⟨_,_,_,_,_,mid,_⟩:=h
 exact mid
theorem ui1.high49{D:ubN}{s:ubh D}(h:ui1 s):
  2097166+11*D.n3<=7*cost D+8*(D.n0+D.n1):=by
 obtain⟨f,_⟩:=h
 have hh:=f.cap.high
 have hs:=f.cap.syz
 have hr:=f.cap.raw
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
private theorem uBS0(t n m v d:ℤ)
  (nn:0<=n)(mn:0<=m)(vn:0<=v)
  (h:2097166+11*v<=7*t+8*(n+m))
  (even:t-d+2097166+11*v<=7*t+8*(n+m))(deg:d<=t)
  (sh:1000*t+1278*(2*n+m)<=318991000+1210*v)
  (width:1000*t+1266*(n+m)<=319387000+1186*v)
  (price:1000000*t+2416768*n+1208279*m-1140998*v-74453*d<296909000000)
  (low:1000000*t+2446384*n+1223102*m-1143624*v-74742*d<297101000000)
  (bonus: ¬ 296892*1000000<=1000000*t+2434298*n+1217079*m-1122903*v-74742*d)
  (extra:1000000*t+2460846*n+1230349*m-1146553*v-75293*d<297636000000)
  (no: ¬ 294721*1000000<=1000000*t+2378381*n+1189100*m-1098466*v-78933*d):
  t+n+m<=380289/\n+m+v<=118694/\v<=51351/\163944<=d /\
   t+n+m<=328939+v/\(100*t+200*(n+m)<=40209267/\250*t+493*(n+m)<=99869035)/\4*t+5*(n+m)<=1143103+d/\16*(t+n+m)+(n+m)<=3530896+7*d/\8*t+10*(n+m)<=2170610+2*d+4*v/\2*t+3*(n+m)<=683972+2*v/\t+n+m<=118694+d:=by
 push Not at no bonus
 refine⟨?_,?_,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩<;>linarith
theorem ui1.low65{D:ubN}{s:ubh D}(h:ui1 s):
  (denominator (D.gj 2)).natDegree<=cost D /\
  1000000*(cost D:ℤ)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<297101000000:=by
 have deg:=Twin.unP _ D.ucc
 have adeg:=(degABC D).1
 have lo:=D.hWF_lo
 obtain⟨_,_,bad,_⟩:=h
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<297101000000:=by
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
theorem ui1.all60{D:ubN}{s:ubh D}(h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=380289)/\D.n0+D.n1+D.n3<=118694 /\
  D.n3<=51351/\163944<=(denominator (D.gj 2)).natDegree /\
   cost D+(D.n0+D.n1)<=328939+D.n3 /\
   (100*cost D+200*(D.n0+D.n1)<=40209267/\250*cost D+493*(D.n0+D.n1)<=99869035) /\
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1143103+(denominator (D.gj 2)).natDegree/\
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3530896+7*(denominator (D.gj 2)).natDegree/\
    8*cost D+10*(D.n0+D.n1)<=2170610+2*(denominator (D.gj 2)).natDegree+4*D.n3/\
    2*cost D+3*(D.n0+D.n1)<=683972+2*D.n3 /\
    cost D+(D.n0+D.n1)<=118694+(denominator (D.gj 2)).natDegree:=by
 have high:=h.high49
 obtain⟨f,_,bad,_,sh,_,tail⟩:=h
 have width:=f.width63
 rw[loc_deg,low_card] at width
 obtain⟨shB,tail,_⟩:=tail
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
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<297101000000:=by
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
   1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)<297636000000:=by
  by_contra paid
  apply bad
  unfold ujH
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  omega
 have bonus: ¬ 296892*1000000<=1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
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
theorem ui1.narrow{D:ubN}{s:ubh D}(h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=380289)/\D.n0+D.n1<=118694 /\
  D.n3<=51351/\163944<=(denominator (D.gj 2)).natDegree:=by
 have:=h.all60
 omega
theorem ui1.bound{D:ubN}{s:ubh D}(h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=380289)/\D.n0+D.n1<=118694 /\
  D.n3<=51351/\163944<=(denominator (D.gj 2)).natDegree:=by
 have:=h.narrow
 omega
theorem ui1.uu3{D:ubN}{s:ubh D}(h:ui1 s):
  (100*cost D+200*(D.n0+D.n1)<=40209267/\250*cost D+493*(D.n0+D.n1)<=99869035) /\
  4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1143103+(denominator (D.gj 2)).natDegree/\
   16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3530896+7*(denominator (D.gj 2)).natDegree:=
 by have pr:=h.all60;omega
