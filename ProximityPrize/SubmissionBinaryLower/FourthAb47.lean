import ProximityPrize.SubmissionBinaryLower.TJoin60
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.AuxBill70Defs
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.TFrame70
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.BlockCrossExtraMoments501
import ProximityPrize.SubmissionBinaryLower.LowRidge74
import ProximityPrize.SubmissionBinaryLower.GateHighPeak72
import ProximityPrize.SubmissionBinaryLower.GateShort63
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucl
open uby (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing K[X]
section
def rawZetaFail (D:ubN):Prop:=
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let ex:ℤ:=ucu.nativeExceptional D
 ¬ueX.uAZE.rawFail0 t D.n0 D.n1 D.n3 ex\/
 ¬ueX.uAZE.rawFail1 t D.n0 D.n1 D.n3 ex\/
 ¬ueX.uAYt.rawFail t D.n0 D.n1 D.n3 ex\/
 ¬ueX.uAZG.rawFail t D.n0 D.n1 D.n3 ex\/
 ¬uAC0.rawFail t D.n0 D.n1 D.n3 ex (denominator (D.gj 2)).natDegree
def ujH (D:ubN):Prop:=
 (298401063142<=1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
  1087331*(D.n3:ℤ)-67688*((denominator (D.gj 2)).natDegree:ℤ)\/
 300917457693<=1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
  1108016*(D.n3:ℤ)-63613*((denominator (D.gj 2)).natDegree:ℤ)\/
 279312*1000000<=1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
  1072975*(D.n3:ℤ)-131578*((denominator (D.gj 2)).natDegree:ℤ)+63*(ucu.nativeExceptional D:ℤ)\/
 283326868238<=1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
  1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)+128*(ucu.nativeExceptional D:ℤ)\/
 28433821173053<100000000*((D.W_F:ℤ)-5242874)+228083626*(D.n0:ℤ)+114029824*(D.n1:ℤ)-
  112645912*(D.n3:ℤ)-10922012*((denominator (D.gj 2)).natDegree:ℤ)+5963*(ucu.nativeExceptional D:ℤ)\/
 284533*1000000<=1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
  1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)+117*(ucu.nativeExceptional D:ℤ)\/
 286555*1000000<=1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
  1124016*(D.n3:ℤ)-98910*((denominator (D.gj 2)).natDegree:ℤ)+129*(ucu.nativeExceptional D:ℤ)\/
 295894*1000000<=1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
  1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)+144*(ucu.nativeExceptional D:ℤ)\/
 284598*1000000<=1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
  1113172*(D.n3:ℤ)-105408*((denominator (D.gj 2)).natDegree:ℤ)+125*(ucu.nativeExceptional D:ℤ)\/
 (297399*1000000<=1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
  1147673*(D.n3:ℤ)-72576*((denominator (D.gj 2)).natDegree:ℤ)+22780*(ucu.nativeExceptional D:ℤ)\/
 295248*1000000<=1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
  1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(ucu.nativeExceptional D:ℤ)\/
 278959*1000000<=1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
  1070781*(D.n3:ℤ)-129025*((denominator (D.gj 2)).natDegree:ℤ)+104*(ucu.nativeExceptional D:ℤ)\/
 30147385086043<100000000*((D.W_F:ℤ)-5242874)+253003302*(D.n0:ℤ)+126491233*(D.n1:ℤ)-
  117190489*(D.n3:ℤ)-6916892*((denominator (D.gj 2)).natDegree:ℤ)+12241*(ucu.nativeExceptional D:ℤ)\/
 (293222141077<=1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
  1123419*(D.n3:ℤ)-78860*((denominator (D.gj 2)).natDegree:ℤ)\/
  293222189247<=1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ))\/
 289755*1000000<=1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
  1116839*(D.n3:ℤ)-87874*((denominator (D.gj 2)).natDegree:ℤ)+139*(ucu.nativeExceptional D:ℤ)\/
 290400902475<=1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
  1103560*(D.n3:ℤ)-85519*((denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ)\/
 295432*1000000<=1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
  1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ)\/
 28875233978192<100000000*((D.W_F:ℤ)-5242874)+234047879*(D.n0:ℤ)+117010894*(D.n1:ℤ)-
  111305912*(D.n3:ℤ)-9053546*((denominator (D.gj 2)).natDegree:ℤ)+10555*(ucu.nativeExceptional D:ℤ)\/
 294713*1000000<=1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
  1118652*(D.n3:ℤ)-76475*((denominator (D.gj 2)).natDegree:ℤ)+30003*(ucu.nativeExceptional D:ℤ)\/
 288783*1000000<=1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
  1114047*(D.n3:ℤ)-90374*((denominator (D.gj 2)).natDegree:ℤ)+119*(ucu.nativeExceptional D:ℤ))\/
 (292852799391<=1000000*((D.W_F:ℤ)-5242874)+2387812*(D.n0:ℤ)+1193814*(D.n1:ℤ)-
  1107063*(D.n3:ℤ)-79247*((denominator (D.gj 2)).natDegree:ℤ)\/
 293005855408<=1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
  1098466*(D.n3:ℤ)-78933*((denominator (D.gj 2)).natDegree:ℤ)\/
 292098609295<=1000000*((D.W_F:ℤ)-5242874)+2355321*(D.n0:ℤ)+1177491*(D.n1:ℤ)-
  1093916*(D.n3:ℤ)-82106*((denominator (D.gj 2)).natDegree:ℤ)+146691*((urW D).card:ℤ)\/
 296926288313<=1000000*((D.W_F:ℤ)-5242874)+2370798*(D.n0:ℤ)+1185232*(D.n1:ℤ)-
  1062815*(D.n3:ℤ)-72994*((denominator (D.gj 2)).natDegree:ℤ)+179412*((urW D).card:ℤ)\/
 ((((urW D).card:ℤ)+(D.n1:ℤ)<=51000/\7296*(((urW D).card:ℤ)+(D.n1:ℤ))+320*((D.W_F:ℤ)-5242874)<=450000000/\0<=-88207966-((D.W_F:ℤ)-5242874)+7296*(((urW D).card:ℤ)+((u2S D).card:ℤ))+320*((uiU.spots D).card:ℤ)-756*(D.n0:ℤ)-756*(D.n1:ℤ)+5504*(D.n3:ℤ)/\318185022631<=1000000*((D.W_F:ℤ)-5242874)+2561511*(D.n0:ℤ)+1280670*(D.n1:ℤ)-1201544*(D.n3:ℤ)+258500*((urW D).card:ℤ)+182000*((u2S D).card:ℤ)+330000*((uo7 D).card:ℤ)+60000*((uiU.spots D).card:ℤ))\/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=51000/\7296*(((urW D).card:ℤ)+(D.n1:ℤ))+600*((D.W_F:ℤ)-5242874)<=450000000/\0<=-88207966-((D.W_F:ℤ)-5242874)+7296*(((urW D).card:ℤ)+((u2S D).card:ℤ))+600*((uiU.spots D).card:ℤ)-756*(D.n0:ℤ)-756*(D.n1:ℤ)+5504*(D.n3:ℤ)/\319076874621<=1000000*((D.W_F:ℤ)-5242874)+2561511*(D.n0:ℤ)+1280670*(D.n1:ℤ)-1201552*(D.n3:ℤ)+257821*((urW D).card:ℤ)+181824*((u2S D).card:ℤ)+332584*((uo7 D).card:ℤ)+106288*((uiU.spots D).card:ℤ)))\/
 ((((urW D).card:ℤ)+(D.n1:ℤ)<=80000/\0<=801731674-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ)/\290470351386<=1000000*((D.W_F:ℤ)-5242874)+2349896*(D.n0:ℤ)+1174828*(D.n1:ℤ)-1187785*(D.n3:ℤ)-85475*((denominator (D.gj 2)).natDegree:ℤ)+156100*((urW D).card:ℤ))\/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=80000/\2702*((urW D).card:ℤ)+600*((D.W_F:ℤ)-5242874)<=270000000/\0<=801731674-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ)/\291428676827<=1000000*((D.W_F:ℤ)-5242874)+2349900*(D.n0:ℤ)+1174830*(D.n1:ℤ)-1187820*(D.n3:ℤ)-85480*((denominator (D.gj 2)).natDegree:ℤ)+155800*((urW D).card:ℤ)+137100*((uiU.spots D).card:ℤ)))\/
 ((((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)<=285962->0<=1787065694-((D.W_F:ℤ)-5242874)-3288*((denominator (D.gj 2)).natDegree:ℤ)
  -2770*(D.n0:ℤ)-2770*(D.n1:ℤ)-66*(D.n3:ℤ)-2770*(ucu.nativeExceptional D:ℤ))/\
  293775*1000000<=1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)
   -1153087*(D.n3:ℤ)-81240*((denominator (D.gj 2)).natDegree:ℤ))\/
  (((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)<=285962->
   ut2.Ridge6477 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (ucu.nativeExceptional D) (denominator (D.gj 2)).natDegree)\/rawZetaFail D))))
private theorem noRaw {D:ubN} (bad:¬ujH D):¬rawZetaFail D:=by
 intro hit
 apply bad
 unfold ujH
 iterate 18 right
 exact hit
end
section
def uqd {D:ubN} (s:ubh D):Prop:=
 ∃ (p q r:K[X]) (R T:E) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
  NativeInputs A r/\rationalOdd (udN D)≠0/\
  1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334037001+1053*(D.n3:ℤ)/\
  1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318339000+1197*(D.n3:ℤ)/\
  1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322017000+1145*(D.n3:ℤ)/\
  (¬ ujH D)/\A.secondPhi B=0/\
  StableGuard63 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)/\
  (∃ g:ℕ,(uiU.spots D).card ≤ g/\∀ j8 pu ou cr mk j:ℤ,
   Bill77.Unpaid (Bill77.terminalPoint A B r g j8 pu ou cr mk j))/\
  (wdA (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)/\(((Fits60 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)\/T60.u9Z A B r)/\¬T60.uoJ A B r)\/T60.uoJ A B r))
theorem uqd.uu3 {D:ubN} {s:ubh D} (h:uqd s):
 ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=344255)/\D.n0+D.n1<=19610/\
 D.n3<=22390/\195350<=(denominator (D.gj 2)).natDegree/\
 4*((D.W_F:ℤ)-5242874)+5*((D.n0:ℤ)+D.n1)<=1048577+((denominator (D.gj 2)).natDegree:ℤ)/\
 (D.W_F:ℤ)-5242874+((D.n0:ℤ)+D.n1)<=108500+((denominator (D.gj 2)).natDegree:ℤ)/\
 2*((D.W_F:ℤ)-5242874)+4*((D.n0:ℤ)+D.n1)<3*((denominator (D.gj 2)).natDegree:ℤ)+40000/\
 (D.W_F:ℤ)-5242874+3*((D.n0:ℤ)+D.n1)<=348200:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad,zero,sg,_,h,_⟩:=h
 have raw:=noRaw bad
 simp only [rawZetaFail,not_or,not_not] at raw
 have short:=raw.2.2.2.1
 unfold ueX.uAZG.rawFail at short
 obtain ⟨lo,hi,den,ar,siz,gap,wid,rg,_⟩:=h
 simp only[terminalCoordinates] at lo hi siz gap wid rg
 have vl:D.n0+D.n1<=19610:=by exact_mod_cast lo
 have vh:D.n3<=22390:=by norm_cast at hi<;>omega
 have hd:195350<=(denominator (D.gj 2)).natDegree:=by exact_mod_cast den
 refine ⟨?_,vl,vh,hd,?_,?_,?_,?_⟩
 ·clear * - short vh;omega
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at siz ⊢;exact siz
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at gap ⊢;exact gap
 ·apply (Int.cast_lt (R:=ℚ)).mp;push_cast at wid ⊢;exact wid
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at rg ⊢;exact rg
theorem uqd.qxK {D:ubN} {s:ubh D} (h:uqd s):
 ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=344255)/\D.n0+D.n1<=19610/\
 D.n3<=22390/\195350<=(denominator (D.gj 2)).natDegree:=by
 obtain ⟨a,b,c,d,_⟩:=h.uu3
 exact ⟨a,b,c,d⟩
theorem uqd.bound {D:ubN} {s:ubh D} (h:uqd s):
 ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=344255)/\D.n0+D.n1<=19610/\
 D.n3<=22390/\195350<=(denominator (D.gj 2)).natDegree:=by
 exact h.qxK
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
local notation "K" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing K[X]
open ub2
def uAZU (D:ubN):Prop:=
 1000*cost D+1278*(2*D.n0+D.n1)<=317345000+1210*D.n3/\
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
  1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
  33295*(((tags47 D).card:ℤ)-D.n3)<295393000000/\
 1000000*((D.W_F:ℤ)-5242874)+2475327*(D.n0:ℤ)+1237537*(D.n1:ℤ)-1099190*(D.n3:ℤ)-63112*((denominator (D.gj 2)).natDegree:ℤ)+48622*(((tags47 D).card:ℤ)-D.n3)<301276355165/\
 1000000*((D.W_F:ℤ)-5242874)+2449384*(D.n0:ℤ)+1224559*(D.n1:ℤ)-1102810*(D.n3:ℤ)-68473*((denominator (D.gj 2)).natDegree:ℤ)+40456*(((tags47 D).card:ℤ)-D.n3)<298266541879/\
 1000000*((D.W_F:ℤ)-5242874)+2297518*(D.n0:ℤ)+1148640*(D.n1:ℤ)-1098530*(D.n3:ℤ)-
  95867*((denominator (D.gj 2)).natDegree:ℤ)<287028*1000000/\
 1000000*((D.W_F:ℤ)-5242874)+2254000*(D.n0:ℤ)+1127000*(D.n1:ℤ)-1068800*(D.n3:ℤ)-
  95867*((denominator (D.gj 2)).natDegree:ℤ)<287506*1000000/\
 1000000*((D.W_F:ℤ)-5242874)+2457319*(D.n0:ℤ)+1228544*(D.n1:ℤ)-1085106*(D.n3:ℤ)-63156*((denominator (D.gj 2)).natDegree:ℤ)+50796*(((tags47 D).card:ℤ)-D.n3)<301158345376/\
 1000000*((D.W_F:ℤ)-5242874)+2703115*(D.n0:ℤ)+1351504*(D.n1:ℤ)+190079*(D.n3:ℤ)-13118*((denominator (D.gj 2)).natDegree:ℤ)+514859*(((tags47 D).card:ℤ)-D.n3)<441195186362/\
 1000000*((D.W_F:ℤ)-5242874)+2389827*(D.n0:ℤ)+1194786*(D.n1:ℤ)-1092226*(D.n3:ℤ)-75685*((denominator (D.gj 2)).natDegree:ℤ)+33948*(((tags47 D).card:ℤ)-D.n3)<294571006716
def ui1 {D:ubN} (s:ubh D):Prop:=
 ∃f:Twin s,f.C0.derivative=0/\¬ ujH D/\
 2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1)/\
 1000*cost D+1300*(2*D.n0+D.n1)<=318339000+1197*D.n3/\D.gj 1≠0/\uAZU D
theorem ui1.qoO {D:ubN} {s:ubh D} (h:ui1 s):
 1000000*(cost D:ℤ)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-
 85519*((denominator (D.gj 2)).natDegree:ℤ)<290715000000:=by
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
theorem ui1.xmg {D:ubN} {s:ubh D} (h:ui1 s):
 2097166+11*D.n3<=7*cost D+8*(D.n0+D.n1):=by
 obtain ⟨f,_⟩:=h
 have hh:=f.cap.high
 have hs:=f.cap.syz
 have hr:=f.cap.raw
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
private theorem uBS0 (t n m v d ex:ℤ)
 (r1:0<=n) (r2:0<=m) (r3:0<=v) (r5:0<=ex) (r6:d<=t)
 (r41:ueX.uAZE.rawFail0 t n m v ex) (r42:ueX.uAZE.rawFail1 t n m v ex)
 (r46:ueX.uAYt.rawFail t n m v ex) (r47:ueX.uAZG.rawFail t n m v ex)
 (r50:uAC0.rawFail t n m v ex d)
 (r55:t-d+2097166+11*v<=7*t+8*(n+m)):
 t+n+m<=373008/\n+m+v<=112561/\v<=46717/\170954<=d/\
 t+n+m<=326290+v/\(100*t+200*(n+m)<=39607602/\250*t+493*(n+m)<=98231079)/\
 4*t+5*(n+m)<=1122037+d/\16*(t+n+m)+(n+m)<=3456936+7*d/\
 8*t+10*(n+m)<=2151334+2*d+4*v/\2*t+3*(n+m)<=679591+2*v/\t+n+m<=112561+d:=by
 unfold ueX.uAZE.rawFail0 at r41
 unfold ueX.uAZE.rawFail1 at r42
 unfold ueX.uAYt.rawFail at r46
 unfold ueX.uAZG.rawFail at r47
 unfold uAC0.rawFail at r50
 refine ⟨?_,?_,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
 ·clear * - r46 r1 r55 r2 r6 r5;omega
 ·clear * - r50 r55 r1 r6 r3 r5;omega
 ·clear * - r46 r55 r1 r6 r2 r5;omega
 ·clear * - r50 r55 r1 r3 r6 r5;omega
 ·clear * - r46 r1 r55 r2 r6 r5;omega
 ·clear * - r50 r1 r55 r6 r3 r5;omega
 ·clear * - r50 r1 r55 r6 r5 r3;omega
 ·clear * - r47 r1 r55 r42 r6 r5;omega
 ·clear * - r50 r1 r55 r41 r5 r6;omega
 ·clear * - r50 r1 r55 r6 r3 r5;omega
 ·clear * - r50 r1 r55 r6 r3 r5;omega
 ·clear * - r50 r55 r1 r3 r6 r5;omega
theorem ui1.ql1 {D:ubN} {s:ubh D} (h:ui1 s):
 (denominator (D.gj 2)).natDegree<=cost D/\
 1000000*(cost D:ℤ)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
  1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<295470000000:=by
 have deg:=Twin.unP _ D.ucc
 have adeg:=(degABC D).1
 have lo:=D.hWF_lo
 obtain ⟨_,_,bad,_⟩:=h
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
  1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<295470000000:=by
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
theorem ui1.zZU {D:ubN} {s:ubh D} (h:ui1 s):
 ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=373008)/\D.n0+D.n1+D.n3<=112561/\
 D.n3<=46717/\170954<=(denominator (D.gj 2)).natDegree/\
  cost D+(D.n0+D.n1)<=326290+D.n3/\
  (100*cost D+200*(D.n0+D.n1)<=39607602/\250*cost D+493*(D.n0+D.n1)<=98231079)/\
  4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1122037+(denominator (D.gj 2)).natDegree/\
   16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3456936+7*(denominator (D.gj 2)).natDegree/\
   8*cost D+10*(D.n0+D.n1)<=2151334+2*(denominator (D.gj 2)).natDegree+4*D.n3/\
   2*cost D+3*(D.n0+D.n1)<=679591+2*D.n3/\
   cost D+(D.n0+D.n1)<=112561+(denominator (D.gj 2)).natDegree:=by
 have deg:=h.ql1.1
 obtain ⟨f,_,bad,_⟩:=h
 have even:=f.even67
 have tc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by
  have lo:=D.hWF_lo
  unfold cost
  unfold wY at lo ⊢
  omega
 have raw:=noRaw bad
 simp only [rawZetaFail,not_or,not_not] at raw
 obtain ⟨r41,r42,r46,r47,r50⟩:=raw
 have b:=uBS0 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
  (ucu.nativeExceptional D) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - tc deg;omega)
  r41 r42 r46 r47 r50 (by rw[<-tc];exact even)
 clear * - b tc
 omega
theorem ui1.narrow {D:ubN} {s:ubh D} (h:ui1 s):
 ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=373008)/\D.n0+D.n1<=112561/\
 D.n3<=46717/\170954<=(denominator (D.gj 2)).natDegree:=by
 obtain ⟨a,b,c,d,_⟩:=h.zZU
 exact ⟨a,by omega,c,d⟩
theorem ui1.bound {D:ubN} {s:ubh D} (h:ui1 s):
 ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=373008)/\D.n0+D.n1<=112561/\
 D.n3<=46717/\170954<=(denominator (D.gj 2)).natDegree:=by
 exact h.narrow
theorem ui1.uu3 {D:ubN} {s:ubh D} (h:ui1 s):
 (100*cost D+200*(D.n0+D.n1)<=39607602/\250*cost D+493*(D.n0+D.n1)<=98231079)/\
 4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1122037+(denominator (D.gj 2)).natDegree/\
  16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3456936+7*(denominator (D.gj 2)).natDegree:=by
 obtain ⟨_,_,_,_,_,pr,w,y,_⟩:=h.zZU
 exact ⟨pr,w,y⟩
