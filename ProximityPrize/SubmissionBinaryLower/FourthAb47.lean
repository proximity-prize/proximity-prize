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
def GTO (t n₀ LG v:ℤ):Prop:=
 ((235000:ℤ)<=t/\ 46020<=2*n₀+LG-v) \/
 ((252000:ℤ)<=t/\ 36142<=2*n₀+LG-v)
def Ha6 (t n₀ LG v e z:ℤ):Prop:=
 GTO t n₀ LG v/\
 0<=1007531176-1*t-2566*n₀-2566*LG-344*v-2566*e-3386*z/\
 0< -10748038650970712665572+36971776994221924*t+87859170904759230*n₀+43925807561206682*LG-41811653392960612*v+71957958232*e-3228876011033920*z/\
 0< -10748744031139085062052+36971774893803556*t+87859636960296254*n₀+43926276112642650*LG-41809551904326628*v+543004859800*e-3229082961836992*z/\
 0< -10749362955909581733508+36971567943000484*t+87860107667172030*n₀+43926746819518426*LG-41809488800988644*v+1013711735576*e-3228668876790912*z/\
 0< -21496077282861618804534+73943553922805774*t+175718341653538318*n₀+87851615044430064*LG-83623306711691092*v+143915916464*e-6457752016335342*z/\
 0< -21497488043198363597494+73943549721969038*t+175719273764612366*n₀+87852552147302000*LG-83619103734423124*v+1086009719600*e-6458165917941486*z/\
 0< -21498725892739356940406+73943135820362894*t+175720215178363918*n₀+87853493561053552*LG-83618977527747156*v+2027423471152*e-6457337747849326*z
end ProximityPrize.SubmissionBinaryLower.ut2
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucl
open uby (Px)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
def ujH (D:Mt):Prop:=
 (299336*1000000<=1000000*((D.Mg:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((Px (D.gj 2)).natDegree:ℤ) \/
 301874*1000000<=1000000*((D.Mg:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((Px (D.gj 2)).natDegree:ℤ) \/
 280138*1000000<=1000000*((D.Mg:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((Px (D.gj 2)).natDegree:ℤ)+63*(ucu.sK D:ℤ) \/
 283796*1000000<=1000000*((D.Mg:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((Px (D.gj 2)).natDegree:ℤ)+128*(ucu.sK D:ℤ) \/
 284810*1000000<=1000000*((D.Mg:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((Px (D.gj 2)).natDegree:ℤ)+126*(ucu.sK D:ℤ) \/
 285002*1000000<=1000000*((D.Mg:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((Px (D.gj 2)).natDegree:ℤ)+117*(ucu.sK D:ℤ) \/
 287047*1000000<=1000000*((D.Mg:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((Px (D.gj 2)).natDegree:ℤ)+129*(ucu.sK D:ℤ) \/
 296483*1000000<=1000000*((D.Mg:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((Px (D.gj 2)).natDegree:ℤ)+144*(ucu.sK D:ℤ) \/
 285071*1000000<=1000000*((D.Mg:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((Px (D.gj 2)).natDegree:ℤ)+125*(ucu.sK D:ℤ) \/
 (298003*1000000<=1000000*((D.Mg:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((Px (D.gj 2)).natDegree:ℤ)+22780*(ucu.sK D:ℤ) \/
 295767*1000000<=1000000*((D.Mg:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((Px (D.gj 2)).natDegree:ℤ)+31034*(ucu.sK D:ℤ) \/
 279377*1000000<=1000000*((D.Mg:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((Px (D.gj 2)).natDegree:ℤ)+104*(ucu.sK D:ℤ) \/
 301918*1000000<=1000000*((D.Mg:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((Px (D.gj 2)).natDegree:ℤ)+146*(ucu.sK D:ℤ) \/
 294189*1000000<=1000000*((D.Mg:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((Px (D.gj 2)).natDegree:ℤ)+147*(ucu.sK D:ℤ) \/
 290794*1000000<=1000000*((D.Mg:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((Px (D.gj 2)).natDegree:ℤ)+139*(ucu.sK D:ℤ) \/
 291180*1000000<=1000000*((D.Mg:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((Px (D.gj 2)).natDegree:ℤ)+146*(ucu.sK D:ℤ) \/
 296003*1000000<=1000000*((D.Mg:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((Px (D.gj 2)).natDegree:ℤ)+147*(ucu.sK D:ℤ) \/
 289742*1000000<=1000000*((D.Mg:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((Px (D.gj 2)).natDegree:ℤ)+135*(ucu.sK D:ℤ) \/
 294832*1000000<=1000000*((D.Mg:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((Px (D.gj 2)).natDegree:ℤ)+30003*(ucu.sK D:ℤ) \/
 289270*1000000<=1000000*((D.Mg:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((Px (D.gj 2)).natDegree:ℤ)+119*(ucu.sK D:ℤ)) \/
 (293707*1000000<=1000000*((D.Mg:ℤ)-5242874)+2387812*(D.n0:ℤ)+1193814*(D.n1:ℤ)-
   1107063*(D.n3:ℤ)-79247*((Px (D.gj 2)).natDegree:ℤ) \/
 294264*1000000<=1000000*((D.Mg:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((Px (D.gj 2)).natDegree:ℤ) \/
 292537*1000000<=1000000*((D.Mg:ℤ)-5242874)+2355321*(D.n0:ℤ)+1177491*(D.n1:ℤ)-
   1093916*(D.n3:ℤ)-82106*((Px (D.gj 2)).natDegree:ℤ)+146691*((urW D).card:ℤ) \/
 297454*1000000<=1000000*((D.Mg:ℤ)-5242874)+2370798*(D.n0:ℤ)+1185232*(D.n1:ℤ)-
   1062815*(D.n3:ℤ)-72994*((Px (D.gj 2)).natDegree:ℤ)+179412*((urW D).card:ℤ) \/
 ((((urW D).card:ℤ)+(D.n1:ℤ)<=51000/\ 7296*(((urW D).card:ℤ)+((u2S D).card:ℤ))+320*((D.Mg:ℤ)-5242874)<=450000000/\ 0<=-92178417-((D.Mg:ℤ)-5242874)+7296*(((urW D).card:ℤ)+((u2S D).card:ℤ))+320*((uiU.Bmr D).card:ℤ)-756*(D.n0:ℤ)-756*(D.n1:ℤ)+5504*(D.n3:ℤ)/\ 318857765592<=1000000*((D.Mg:ℤ)-5242874)+2561525*(D.n0:ℤ)+1280677*(D.n1:ℤ)-1201551*(D.n3:ℤ)+257936*((urW D).card:ℤ)+181857*((u2S D).card:ℤ)+332583*((uo7 D).card:ℤ)+61167*((uiU.Bmr D).card:ℤ)) \/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=51000/\ 7296*(((urW D).card:ℤ)+((u2S D).card:ℤ))+600*((D.Mg:ℤ)-5242874)<=450000000/\ 0<=-92178417-((D.Mg:ℤ)-5242874)+7296*(((urW D).card:ℤ)+((u2S D).card:ℤ))+600*((uiU.Bmr D).card:ℤ)-756*(D.n0:ℤ)-756*(D.n1:ℤ)+5504*(D.n3:ℤ)/\ (319587792477<=1000000*((D.Mg:ℤ)-5242874)+2561525*(D.n0:ℤ)+1280677*(D.n1:ℤ)-1201551*(D.n3:ℤ)+257936*((urW D).card:ℤ)+181857*((u2S D).card:ℤ)+332583*((uo7 D).card:ℤ)+106319*((uiU.Bmr D).card:ℤ) \/(319154238755<=1000000*((D.Mg:ℤ)-5242874)+2561506*(D.n0:ℤ)+1280667*(D.n1:ℤ)-1201541*(D.n3:ℤ)+259001*((urW D).card:ℤ)+182159*((u2S D).card:ℤ)+332575*((uo7 D).card:ℤ)+106598*((uiU.Bmr D).card:ℤ)/\ 173678445486200<=600000000*((D.Mg:ℤ)-5242874)+1536915000*(D.n0:ℤ)+768406200*(D.n1:ℤ)-720930600*(D.n3:ℤ)-620941824*((urW D).card:ℤ)-666589224*((u2S D).card:ℤ)+199549800*((uo7 D).card:ℤ))))) \/
 ((((urW D).card:ℤ)+(D.n1:ℤ)<=80000/\ 0<=801762586-((D.Mg:ℤ)-5242874)-2820*((Px (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ)/\ 290994509660<=1000000*((D.Mg:ℤ)-5242874)+2349896*(D.n0:ℤ)+1174828*(D.n1:ℤ)-1187785*(D.n3:ℤ)-85475*((Px (D.gj 2)).natDegree:ℤ)+156100*((urW D).card:ℤ)) \/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=80000/\ 2702*((urW D).card:ℤ)+600*((D.Mg:ℤ)-5242874)<=270000000/\ 0<=801762586-((D.Mg:ℤ)-5242874)-2820*((Px (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ)/\ 291915297844<=1000000*((D.Mg:ℤ)-5242874)+2349900*(D.n0:ℤ)+1174830*(D.n1:ℤ)-1187820*(D.n3:ℤ)-85480*((Px (D.gj 2)).natDegree:ℤ)+155800*((urW D).card:ℤ)+137100*((uiU.Bmr D).card:ℤ)) \/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=80000/\ 744*((urW D).card:ℤ)+338*((D.Mg:ℤ)-5242874)<=150000000/\ 0<=229164944-((D.Mg:ℤ)-5242874)-764*((Px (D.gj 2)).natDegree:ℤ)+744*((urW D).card:ℤ)-702*(D.n0:ℤ)-702*(D.n1:ℤ)+2132*(D.n3:ℤ)+338*((uiU.Bmr D).card:ℤ)/\ 292412000000<=1000000*((D.Mg:ℤ)-5242874)+2369848*(D.n0:ℤ)+1184490*(D.n1:ℤ)-1106684*(D.n3:ℤ)-82920*((Px (D.gj 2)).natDegree:ℤ)+159540*((urW D).card:ℤ)+207140*((uiU.Bmr D).card:ℤ)/\ 263900000000<=1000000*((D.Mg:ℤ)-5242874)+2369848*(D.n0:ℤ)+1184490*(D.n1:ℤ)-1106684*(D.n3:ℤ)-82920*((Px (D.gj 2)).natDegree:ℤ)-296500*((urW D).card:ℤ)) \/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=80000/\ 2758*((urW D).card:ℤ)+0*((D.Mg:ℤ)-5242874)<=19000000/\ 0<=765354734-((D.Mg:ℤ)-5242874)-2850*((Px (D.gj 2)).natDegree:ℤ)+2758*((urW D).card:ℤ)-2758*(D.n0:ℤ)-2758*(D.n1:ℤ)+8230*(D.n3:ℤ)/\ 291215000000<=1000000*((D.Mg:ℤ)-5242874)+2285479*(D.n0:ℤ)+1142632*(D.n1:ℤ)-1063450*(D.n3:ℤ)-87573*((Px (D.gj 2)).natDegree:ℤ)+165863*((urW D).card:ℤ)) \/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=80000/\ 22*((urW D).card:ℤ)+250*((D.Mg:ℤ)-5242874)<=89600000/\ 0<=352656704-((D.Mg:ℤ)-5242874)-1266*((Px (D.gj 2)).natDegree:ℤ)+22*((urW D).card:ℤ)-1194*(D.n0:ℤ)-1194*(D.n1:ℤ)+3468*(D.n3:ℤ)+250*((uiU.Bmr D).card:ℤ)/\ 289542000000<=1000000*((D.Mg:ℤ)-5242874)+2290298*(D.n0:ℤ)+1144856*(D.n1:ℤ)-1078707*(D.n3:ℤ)-91150*((Px (D.gj 2)).natDegree:ℤ)+5786*((urW D).card:ℤ)+125969*((uiU.Bmr D).card:ℤ))) \/
 ((((ucu.sK D:ℤ)+3*(D.n3:ℤ)<=289412->0<=1787065694-((D.Mg:ℤ)-5242874)-3288*((Px (D.gj 2)).natDegree:ℤ)
     -2770*(D.n0:ℤ)-2770*(D.n1:ℤ)-66*(D.n3:ℤ)-2770*(ucu.sK D:ℤ))/\
   294334364934<=1000000*((D.Mg:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)
     -1153087*(D.n3:ℤ)-81240*((Px (D.gj 2)).natDegree:ℤ)) \/
  ((ucu.sK D:ℤ)+3*(D.n3:ℤ)<=289412 ->
   ut2.Ha6 ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 (ucu.sK D) (Px (D.gj 2)).natDegree))))
end
section
def uqd {D:Mt} (s:Ra D):Prop:=
 ∃ (p q r:K[X]) (R T:E) (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q),
  AaX A r/\ABB (udN D)≠0/\
  1000*((D.Mg:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ)/\
  1000*((D.Mg:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318958000+1197*(D.n3:ℤ)/\
  1000*((D.Mg:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322680000+1145*(D.n3:ℤ)/\
  (¬ ujH D)/\A.Akq B=0/\
  AMn (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ)/\
  (Ayu (SV A B r) ((Px (D.gj 2)).natDegree:ℚ)/\ (((AZj (SV A B r) ((Px (D.gj 2)).natDegree:ℚ) \/T60.u9Z A B r)/\ ¬T60.uoJ A B r) \/T60.uoJ A B r))
theorem uqd.uu3 {D:Mt} {s:Ra D} (h:uqd s):
  ((D.Mg:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=345784)/\D.n0+D.n1<=20272/\
  D.n3<=23200/\194350<=(Px (D.gj 2)).natDegree/\
  4*((D.Mg:ℤ)-5242874)+5*((D.n0:ℤ)+D.n1)<=1048577+((Px (D.gj 2)).natDegree:ℤ)/\
  (D.Mg:ℤ)-5242874+((D.n0:ℤ)+D.n1)<=110229+((Px (D.gj 2)).natDegree:ℤ)/\
  2*((D.Mg:ℤ)-5242874)+4*((D.n0:ℤ)+D.n1)<3*((Px (D.gj 2)).natDegree:ℤ)+37100/\
  (D.Mg:ℤ)-5242874+3*((D.n0:ℤ)+D.n1)<=348500:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,KG,zero,sg,h,_⟩:=h
 have K2:=sg.AP7
 simp only[SV] at K2
 have K5:1000*((D.Mg:ℤ)-5242874)+1266*(2*(D.n0:ℤ)+D.n1)<=318269000+1186*(D.n3:ℤ):=by
  exact_mod_cast K2
 obtain ⟨lo,hi,den,ar,siz,O1,wid,rg,_⟩:=h
 simp only[SV] at lo hi siz O1 wid rg
 have vl:D.n0+D.n1<=20272:=by exact_mod_cast lo
 have vh:D.n3<=23200:=by norm_cast at hi<;>omega
 have hd:194350<=(Px (D.gj 2)).natDegree:=by exact_mod_cast den
 refine ⟨by omega,vl,vh,by omega,?_,?_,?_,?_⟩
 .apply (Int.cast_le (R:=ℚ)).mp;push_cast at siz ⊢;exact siz
 .apply (Int.cast_le (R:=ℚ)).mp;push_cast at O1 ⊢;exact O1
 .apply (Int.cast_lt (R:=ℚ)).mp;push_cast at wid ⊢;exact wid
 .apply (Int.cast_le (R:=ℚ)).mp;push_cast at rg ⊢;exact rg
theorem uqd.area77x9 {D:Mt} {s:Ra D} (h:uqd s):D.n0+D.n1+D.n3<=24100:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,KG,zero,sg,SP,_⟩:=h
 have a:=SP.Ay6
 simp only[SV] at a
 exact_mod_cast a
theorem uqd.boundStrong {D:Mt} {s:Ra D} (h:uqd s):
  ((D.Mg:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=345784)/\D.n0+D.n1<=20272/\
  D.n3<=23200/\194350<=(Px (D.gj 2)).natDegree:=by
 have:=h.uu3
 omega
theorem uqd.bound {D:Mt} {s:Ra D} (h:uqd s):
  ((D.Mg:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=345784)/\D.n0+D.n1<=20272/\
  D.n3<=23200/\194350<=(Px (D.gj 2)).natDegree:=by
 have:=h.boundStrong
 omega
theorem uqd.nonzero {D:Mt} {s:Ra D} (h:uqd s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,_,_,input,_⟩:=h
 exact input.bn
end
end
section
open ucl
open uby (Px)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open ub2
def Jio (D:Mt):Prop:=
 1000*cost D+1278*(2*D.n0+D.n1)<=317876000+1210*D.n3/\
 1000000*((D.Mg:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((Px (D.gj 2)).natDegree:ℤ)+
   33295*(((AYU D).card:ℤ)-D.n3)<295936000000/\
 1000000*((D.Mg:ℤ)-5242874)+2475327*(D.n0:ℤ)+1237537*(D.n1:ℤ)-1099190*(D.n3:ℤ)-63112*((Px (D.gj 2)).natDegree:ℤ)+48622*(((AYU D).card:ℤ)-D.n3)<301950604977/\
 1000000*((D.Mg:ℤ)-5242874)+2449384*(D.n0:ℤ)+1224559*(D.n1:ℤ)-1102810*(D.n3:ℤ)-68473*((Px (D.gj 2)).natDegree:ℤ)+40456*(((AYU D).card:ℤ)-D.n3)<298882831443/\
 1000000*((D.Mg:ℤ)-5242874)+2297518*(D.n0:ℤ)+1148640*(D.n1:ℤ)-1098530*(D.n3:ℤ)-
     95867*((Px (D.gj 2)).natDegree:ℤ)<287460*1000000/\
 1000000*((D.Mg:ℤ)-5242874)+2254000*(D.n0:ℤ)+1127000*(D.n1:ℤ)-1068800*(D.n3:ℤ)-
     95867*((Px (D.gj 2)).natDegree:ℤ)<287931*1000000/\
 1000000*((D.Mg:ℤ)-5242874)+2457319*(D.n0:ℤ)+1228544*(D.n1:ℤ)-1085106*(D.n3:ℤ)-63156*((Px (D.gj 2)).natDegree:ℤ)+50796*(((AYU D).card:ℤ)-D.n3)<301808505032/\
 1000000*((D.Mg:ℤ)-5242874)+2703115*(D.n0:ℤ)+1351504*(D.n1:ℤ)+190079*(D.n3:ℤ)-13118*((Px (D.gj 2)).natDegree:ℤ)+514859*(((AYU D).card:ℤ)-D.n3)<443540660125/\
 1000000000*((D.Mg:ℤ)-5242874)+2487568921*(D.n0:ℤ)+1243657663*(D.n1:ℤ)-1161532218*(D.n3:ℤ)-54757657*((Px (D.gj 2)).natDegree:ℤ)+69573946*(((AYU D).card:ℤ)-D.n3)<308201234254855/\
 1000000000*((D.Mg:ℤ)-5242874)+2463076513*(D.n0:ℤ)+1231448193*(D.n1:ℤ)-1226500910*(D.n3:ℤ)-76273019*((Px (D.gj 2)).natDegree:ℤ)+94922*(((AYU D).card:ℤ)-D.n3)<296402771207657
def ui1 {D:Mt} (s:Ra D):Prop:=
 ∃f:Yx s,f.C0.derivative=0/\¬ ujH D/\
 2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1)/\
 1000*cost D+1300*(2*D.n0+D.n1)<=318958000+1197*D.n3/\D.gj 1≠0/\Jio D
theorem ui1.C2Y {D:Mt} {s:Ra D} (h:ui1 s):
  1000000*(cost D:ℤ)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-
  85519*((Px (D.gj 2)).natDegree:ℤ)<291180000000:=by
 obtain ⟨_,_,KG,_⟩:=h
 by_contra RA
 apply KG
 unfold ujH
 iterate 9 right
 left
 iterate 6 right
 left
 have lo:=D.ARc
 unfold cost at RA
 rw[show wY=1048575 from rfl] at RA lo
 have ex:=Int.natCast_nonneg (ucu.sK D)
 omega
theorem ui1.nonzero {D:Mt} {s:Ra D} (h:ui1 s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,mid,_⟩:=h
 exact mid
theorem ui1.high49 {D:Mt} {s:Ra D} (h:ui1 s):
  2097166+11*D.n3<=7*cost D+8*(D.n0+D.n1):=by
 obtain ⟨f,_⟩:=h
 have hh:=f.Kw.high
 have hs:=f.Kw.syz
 have hr:=f.Kw.raw
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[AXZ,Bjm]
 omega
private theorem K4 (t n m v d:ℤ)
  (nn:0<=n) (mn:0<=m) (vn:0<=v)
  (h:2097166+11*v<=7*t+8*(n+m))
  (even:t-d+2097166+11*v<=7*t+8*(n+m)) (deg:d<=t)
  (sh:1000*t+1278*(2*n+m)<=317876000+1210*v)
  (width:1000*t+1266*(n+m)<=318269000+1186*v)
  (X7:1000000*t+2416768*n+1208279*m-1140998*v-74453*d<295936000000)
  (low:1000000*t+2446384*n+1223102*m-1143624*v-74742*d<296003000000)
  (AB3:¬ 295767*1000000<=1000000*t+2434298*n+1217079*m-1122903*v-74742*d)
  (extra:1000000*t+2460846*n+1230349*m-1146553*v-75293*d<296483000000)
  (no:¬ 294264*1000000<=1000000*t+2378381*n+1189100*m-1098466*v-78933*d):
  t+n+m<=375730/\n+m+v<=112051/\v<=48449/\171537<=d/\
   t+n+m<=327281+v/\(100*t+200*(n+m)<=39640648/\250*t+493*(n+m)<=98485699)/\4*t+5*(n+m)<=1129744+d/\16*(t+n+m)+(n+m)<=3484043+7*d/\8*t+10*(n+m)<=2149729+2*d+4*v/\2*t+3*(n+m)<=679227+2*v/\t+n+m<=112051+d:=by
 push Not at no AB3
 refine ⟨?_,?_,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩<;>rw[←Int.lt_add_one_iff]<;>linarith
theorem ui1.Et7 {D:Mt} {s:Ra D} (h:ui1 s):
  (Px (D.gj 2)).natDegree<=cost D/\
  1000000*(cost D:ℤ)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((Px (D.gj 2)).natDegree:ℤ)<296003000000:=by
 have deg:=Yx.unP _ D.ucc
 have DRu:=(Aiy D).1
 have lo:=D.ARc
 obtain ⟨_,_,KG,_⟩:=h
 have IvN:1000000*((D.Mg:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((Px (D.gj 2)).natDegree:ℤ)<296003000000:=by
  by_contra RA
  apply KG
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.sK D)
  omega
 unfold cost at DRu ⊢
 unfold wY at lo DRu ⊢
 omega
theorem ui1.all60 {D:Mt} {s:Ra D} (h:ui1 s):
  ((D.Mg:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=375730)/\D.n0+D.n1+D.n3<=112051/\
  D.n3<=48449/\171537<=(Px (D.gj 2)).natDegree/\
   cost D+(D.n0+D.n1)<=327281+D.n3/\
   (100*cost D+200*(D.n0+D.n1)<=39640648/\250*cost D+493*(D.n0+D.n1)<=98485699)/\
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1129744+(Px (D.gj 2)).natDegree/\
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3484043+7*(Px (D.gj 2)).natDegree/\
    8*cost D+10*(D.n0+D.n1)<=2149729+2*(Px (D.gj 2)).natDegree+4*D.n3/\
    2*cost D+3*(D.n0+D.n1)<=679227+2*D.n3/\
    cost D+(D.n0+D.n1)<=112051+(Px (D.gj 2)).natDegree:=by
 have high:=h.high49
 obtain ⟨f,_,KG,_,sh,_,tail⟩:=h
 have width:=f.Dne
 rw[AXZ,Bjm] at width
 obtain ⟨shB,tail,_⟩:=tail
 have even:=f.HZq
 have deg:=Yx.unP _ D.ucc
 have DRu:=(Aiy D).1
 have K3:¬uwT D:=by
  intro RA
  apply KG
  unfold ujH
  iterate 10 right
  right;left
  unfold uwT at RA
  omega
 have IvN:1000000*((D.Mg:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((Px (D.gj 2)).natDegree:ℤ)<296003000000:=by
  by_contra RA
  apply KG
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.sK D)
  omega
 have extra:1000000*((D.Mg:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((Px (D.gj 2)).natDegree:ℤ)<296483000000:=by
  by_contra RA
  apply KG
  unfold ujH
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.sK D)
  omega
 have AB3:¬ 295767*1000000<=1000000*((D.Mg:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((Px (D.gj 2)).natDegree:ℤ):=by
  intro RA
  apply KG
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have lo:=D.ARc
 unfold cost at high sh shB even DRu width ⊢
 unfold wY at high sh shB lo even DRu width ⊢
 have b:=K4 ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 _
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) IvN AB3 extra K3
 omega
theorem ui1.narrow {D:Mt} {s:Ra D} (h:ui1 s):
  ((D.Mg:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=375730)/\D.n0+D.n1<=112051/\
  D.n3<=48449/\171537<=(Px (D.gj 2)).natDegree:=by
 have:=h.all60
 omega
theorem ui1.bound {D:Mt} {s:Ra D} (h:ui1 s):
  ((D.Mg:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=375730)/\D.n0+D.n1<=112051/\
  D.n3<=48449/\171537<=(Px (D.gj 2)).natDegree:=by
 have:=h.narrow
 omega
theorem ui1.uu3 {D:Mt} {s:Ra D} (h:ui1 s):
   (100*cost D+200*(D.n0+D.n1)<=39640648/\250*cost D+493*(D.n0+D.n1)<=98485699)/\
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1129744+(Px (D.gj 2)).natDegree/\
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3484043+7*(Px (D.gj 2)).natDegree:=
 by have pr:=h.all60;omega
