import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.AuxBill70
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.TFrame70
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.BlockCrossExtraMoments501
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ut2
noncomputable def zoi (t n₀ n₁ v:ℤ):Prop:=
 ((212000:ℤ)<=t/\65433<=2*n₀+n₁-v)\/
 ((224100:ℤ)<=t/\58394<=2*n₀+n₁-v)\/
 ((231900:ℤ)<=t/\53856<=2*n₀+n₁-v)\/
 ((237200:ℤ)<=t/\50773<=2*n₀+n₁-v)\/
 ((241000:ℤ)<=t/\48562<=2*n₀+n₁-v)\/
 ((243800:ℤ)<=t/\46933<=2*n₀+n₁-v)\/
 ((245900:ℤ)<=t/\45711<=2*n₀+n₁-v)
def qEj (t n₀ n₁ v e z:ℤ):Prop:=
 zoi t n₀ n₁ v/\
 0<=938341928-1*t-2532*n₀-2532*n₁-310*v-2532*e-3386*z/\
 0 < -0x236365f8445884c8b48+0x801c73a4ce7a18*t+85692643671863610*n₀+0x983526e2b35f82*n₁-0x90e1c0fc6686ec*v+71150248248*e-0xb303a9a6fe6a4*z/\
 0 < -0x2363feb4233cf2acd08+0x801c73279ca2d8*t+85693103486626106*n₀+0x98359286903cc2*n₁-0x90dfd925e567ec*v+535956375288*e-0xb306ac9aa8d24*z/\
 0 < -0x236485507a1627b1be8+0x801c42f861fc58*t+85693567956544058*n₀+0x9835feab20bdc2*n₁-0x90dfcbe8654e6c*v+0xe8ee0dc7f8*e-0xb300a60462de4*z/\
 0 < -0x46c6cbef740e92c6afe+72120159995913590*t+0x260e202ba8dd106*n₀+85685275098927296*n₁-81561231187534948*v+142300496496*e-6298505996424374*z/\
 0 < -0x46c7fd6731d76e8ee7e+72120155795076854*t+0x260e2d8d8bec106*n₀+85686199720250176*n₁-81557040691816036*v+0xf992fa8df0*e-6298919898030518*z/\
 0 < -0x46c90a9fdf89d898c3e+72119741893470710*t+0x260e3b121dfc306*n₀+85687128660086080*n₁-81556926959055716*v+2000852586480*e-6298091727938358*z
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
local notation "K" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing K[X]
section
def ujH (D:ubN):Prop:=
 (298123*1000000<=1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((denominator (D.gj 2)).natDegree:ℤ)\/
 300586*1000000<=1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((denominator (D.gj 2)).natDegree:ℤ)\/
 279312*1000000<=1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((denominator (D.gj 2)).natDegree:ℤ)+63*(ucu.nativeExceptional D:ℤ)\/
 282908*1000000<=1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)+128*(ucu.nativeExceptional D:ℤ)\/
 283911*1000000<=1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((denominator (D.gj 2)).natDegree:ℤ)+126*(ucu.nativeExceptional D:ℤ)\/
 284085*1000000<=1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)+117*(ucu.nativeExceptional D:ℤ)\/
 286085*1000000<=1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((denominator (D.gj 2)).natDegree:ℤ)+129*(ucu.nativeExceptional D:ℤ)\/
 295336*1000000<=1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)+144*(ucu.nativeExceptional D:ℤ)\/
 284151*1000000<=1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((denominator (D.gj 2)).natDegree:ℤ)+125*(ucu.nativeExceptional D:ℤ)\/
 (296831*1000000<=1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((denominator (D.gj 2)).natDegree:ℤ)+22780*(ucu.nativeExceptional D:ℤ)\/
 294648*1000000<=1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(ucu.nativeExceptional D:ℤ)\/
 278562*1000000<=1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((denominator (D.gj 2)).natDegree:ℤ)+104*(ucu.nativeExceptional D:ℤ)\/
 300679*1000000<=1000000*((D.W_F:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ)\/
 293082*1000000<=1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ)\/
 289755*1000000<=1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((denominator (D.gj 2)).natDegree:ℤ)+139*(ucu.nativeExceptional D:ℤ)\/
 290135*1000000<=1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ)\/
 294870*1000000<=1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ)\/
 288730*1000000<=1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((denominator (D.gj 2)).natDegree:ℤ)+135*(ucu.nativeExceptional D:ℤ)\/
 294169*1000000<=1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((denominator (D.gj 2)).natDegree:ℤ)+30003*(ucu.nativeExceptional D:ℤ)\/
 288268*1000000<=1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((denominator (D.gj 2)).natDegree:ℤ)+119*(ucu.nativeExceptional D:ℤ))\/
 (292608*1000000<=1000000*((D.W_F:ℤ)-5242874)+2387812*(D.n0:ℤ)+1193814*(D.n1:ℤ)-
   1107063*(D.n3:ℤ)-79247*((denominator (D.gj 2)).natDegree:ℤ)\/
 293160*1000000<=1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((denominator (D.gj 2)).natDegree:ℤ)\/
 291528*1000000<=1000000*((D.W_F:ℤ)-5242874)+2355321*(D.n0:ℤ)+1177491*(D.n1:ℤ)-
   1093916*(D.n3:ℤ)-82106*((denominator (D.gj 2)).natDegree:ℤ)+146691*((urW D).card:ℤ)\/
 296360*1000000<=1000000*((D.W_F:ℤ)-5242874)+2370798*(D.n0:ℤ)+1185232*(D.n1:ℤ)-
   1062815*(D.n3:ℤ)-72994*((denominator (D.gj 2)).natDegree:ℤ)+179412*((urW D).card:ℤ)\/
 ((((urW D).card:ℤ)+(D.n1:ℤ)<=51000/\7296*(((urW D).card:ℤ)+(D.n1:ℤ))+320*((D.W_F:ℤ)-5242874)<=450000000/\0<=-84230722-((D.W_F:ℤ)-5242874)+7296*(((urW D).card:ℤ)+((u2S D).card:ℤ))+320*((uiU.spots D).card:ℤ)-756*(D.n0:ℤ)-756*(D.n1:ℤ)+5504*(D.n3:ℤ)/\317603000000<=1000000*((D.W_F:ℤ)-5242874)+2561511*(D.n0:ℤ)+1280670*(D.n1:ℤ)-1201544*(D.n3:ℤ)+258500*((urW D).card:ℤ)+182000*((u2S D).card:ℤ)+330000*((uo7 D).card:ℤ)+60000*((uiU.spots D).card:ℤ))\/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=51000/\7296*(((urW D).card:ℤ)+(D.n1:ℤ))+600*((D.W_F:ℤ)-5242874)<=450000000/\0<=-84230722-((D.W_F:ℤ)-5242874)+7296*(((urW D).card:ℤ)+((u2S D).card:ℤ))+600*((uiU.spots D).card:ℤ)-756*(D.n0:ℤ)-756*(D.n1:ℤ)+5504*(D.n3:ℤ)/\318487000000<=1000000*((D.W_F:ℤ)-5242874)+2561511*(D.n0:ℤ)+1280670*(D.n1:ℤ)-1201552*(D.n3:ℤ)+257821*((urW D).card:ℤ)+181824*((u2S D).card:ℤ)+332584*((uo7 D).card:ℤ)+106288*((uiU.spots D).card:ℤ)))\/
 ((((urW D).card:ℤ)+(D.n1:ℤ)<=80000/\0<=811530378-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ)/\289939000000<=1000000*((D.W_F:ℤ)-5242874)+2349896*(D.n0:ℤ)+1174828*(D.n1:ℤ)-1187785*(D.n3:ℤ)-85475*((denominator (D.gj 2)).natDegree:ℤ)+156100*((urW D).card:ℤ))\/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=80000/\2702*((urW D).card:ℤ)+600*((D.W_F:ℤ)-5242874)<=270000000/\0<=811530378-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ)/\290970000000<=1000000*((D.W_F:ℤ)-5242874)+2349900*(D.n0:ℤ)+1174830*(D.n1:ℤ)-1187820*(D.n3:ℤ)-85480*((denominator (D.gj 2)).natDegree:ℤ)+155800*((urW D).card:ℤ)+137100*((uiU.spots D).card:ℤ)))\/
 ((((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)<=282503->0<=1788184254-((D.W_F:ℤ)-5242874)-3288*((denominator (D.gj 2)).natDegree:ℤ)
     -2770*(D.n0:ℤ)-2770*(D.n1:ℤ)-66*(D.n3:ℤ)-2770*(ucu.nativeExceptional D:ℤ))/\
   293214*1000000<=1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)
     -1153087*(D.n3:ℤ)-81240*((denominator (D.gj 2)).natDegree:ℤ))\/
  ((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)<=282503->
   ut2.qEj ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (ucu.nativeExceptional D) (denominator (D.gj 2)).natDegree))))
end
section
def uqd {D:ubN} (s:ubh D):Prop:=
 ∃ (p q r:K[X]) (R T:E) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
  NativeInputs A r/\rationalOdd (udN D)≠0/\
  1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<333107001+1053*(D.n3:ℤ)/\
  1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317720000+1197*(D.n3:ℤ)/\
  1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=321267000+1145*(D.n3:ℤ)/\
  (¬ ujH D)/\A.secondPhi B=0/\
  StableGuard63 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)/\
  (wdA (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)/\(((Fits60 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)\/T60.u9Z A B r)/\¬T60.uoJ A B r)\/T60.uoJ A B r))
theorem uqd.uu3 {D:ubN} {s:ubh D} (h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=342930)/\D.n0+D.n1<=19610/\
  D.n3<=21750/\195350<=(denominator (D.gj 2)).natDegree/\
  4*((D.W_F:ℤ)-5242874)+5*((D.n0:ℤ)+D.n1)<=1048577+((denominator (D.gj 2)).natDegree:ℤ)/\
  (D.W_F:ℤ)-5242874+((D.n0:ℤ)+D.n1)<=106850+((denominator (D.gj 2)).natDegree:ℤ)/\
  2*((D.W_F:ℤ)-5242874)+4*((D.n0:ℤ)+D.n1)<3*((denominator (D.gj 2)).natDegree:ℤ)+32500/\
  (D.W_F:ℤ)-5242874+3*((D.n0:ℤ)+D.n1)<=348200:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad,zero,sg,h,_⟩:=h
 have sg63:=sg.short63
 simp only[terminalCoordinates] at sg63
 have sgi:1000*((D.W_F:ℤ)-5242874)+1266*(2*(D.n0:ℤ)+D.n1)<=317135000+1186*(D.n3:ℤ):=by
  exact_mod_cast sg63
 obtain ⟨lo,hi,den,ar,siz,gap,wid,rg,_⟩:=h
 simp only[terminalCoordinates] at lo hi siz gap wid rg
 have vl:D.n0+D.n1<=19610:=by exact_mod_cast lo
 have vh:D.n3<=21750:=by norm_cast at hi<;>omega
 have hd:195350<=(denominator (D.gj 2)).natDegree:=by exact_mod_cast den
 refine ⟨by omega,vl,vh,by omega,?_,?_,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at siz ⊢;exact siz
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at gap ⊢;exact gap
 ·apply (Int.cast_lt (R:=ℚ)).mp;push_cast at wid ⊢;exact wid
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at rg ⊢;exact rg
theorem uqd.qxK {D:ubN} {s:ubh D} (h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=342930)/\D.n0+D.n1<=19610/\
  D.n3<=21750/\195350<=(denominator (D.gj 2)).natDegree:=by
 have:=h.uu3
 omega
theorem uqd.bound {D:ubN} {s:ubh D} (h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=342930)/\D.n0+D.n1<=19610/\
  D.n3<=21750/\195350<=(denominator (D.gj 2)).natDegree:=by
 have:=h.qxK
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
local notation "K" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing K[X]
open ub2
def uAZU (D:ubN):Prop:=
 1000*cost D+1278*(2*D.n0+D.n1)<=316745000+1210*D.n3/\
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(((tags47 D).card:ℤ)-D.n3)<294803000000/\
 1000000*((D.W_F:ℤ)-5242874)+2475327*(D.n0:ℤ)+1237537*(D.n1:ℤ)-1099190*(D.n3:ℤ)-63112*((denominator (D.gj 2)).natDegree:ℤ)+48622*(((tags47 D).card:ℤ)-D.n3)<300676355165/\
 1000000*((D.W_F:ℤ)-5242874)+2449384*(D.n0:ℤ)+1224559*(D.n1:ℤ)-1102810*(D.n3:ℤ)-68473*((denominator (D.gj 2)).natDegree:ℤ)+40456*(((tags47 D).card:ℤ)-D.n3)<297676541879/\
 1000000*((D.W_F:ℤ)-5242874)+2297518*(D.n0:ℤ)+1148640*(D.n1:ℤ)-1098530*(D.n3:ℤ)-
     95867*((denominator (D.gj 2)).natDegree:ℤ)<286468*1000000/\
 1000000*((D.W_F:ℤ)-5242874)+2254000*(D.n0:ℤ)+1127000*(D.n1:ℤ)-1068800*(D.n3:ℤ)-
     95867*((denominator (D.gj 2)).natDegree:ℤ)<286956*1000000/\
 1000000*((D.W_F:ℤ)-5242874)+2457319*(D.n0:ℤ)+1228544*(D.n1:ℤ)-1085106*(D.n3:ℤ)-63156*((denominator (D.gj 2)).natDegree:ℤ)+50796*(((tags47 D).card:ℤ)-D.n3)<300543345376/\
 1000000*((D.W_F:ℤ)-5242874)+2703115*(D.n0:ℤ)+1351504*(D.n1:ℤ)+190079*(D.n3:ℤ)-13118*((denominator (D.gj 2)).natDegree:ℤ)+514859*(((tags47 D).card:ℤ)-D.n3)<438950385813/\
 1000000*((D.W_F:ℤ)-5242874)+2389827*(D.n0:ℤ)+1194786*(D.n1:ℤ)-1092226*(D.n3:ℤ)-75685*((denominator (D.gj 2)).natDegree:ℤ)+33948*(((tags47 D).card:ℤ)-D.n3)<293991006716
def ui1 {D:ubN} (s:ubh D):Prop:=
 ∃f:Twin s,f.C0.derivative=0/\¬ ujH D/\
 2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1)/\
 1000*cost D+1300*(2*D.n0+D.n1)<=317720000+1197*D.n3/\D.gj 1≠0/\uAZU D
theorem ui1.qoO {D:ubN} {s:ubh D} (h:ui1 s):
  1000000*(cost D:ℤ)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-
  85519*((denominator (D.gj 2)).natDegree:ℤ)<290135000000:=by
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
private theorem uBS0 (t n m v d:ℤ)
  (nn:0<= n) (mn:0<= m) (vn:0<= v)
  (h:2097166+11*v<=7*t+8*(n+m))
  (even:t-d+2097166+11*v<=7*t+8*(n+m)) (deg:d<=t)
  (sh:1000*t+1278*(2*n+m)<=316745000+1210*v)
  (width:1000*t+1266*(n+m)<=317135000+1186*v)
  (price:1000000*t+2416768*n+1208279*m-1140998*v-74453*d<294803000000)
  (low:1000000*t+2446384*n+1223102*m-1143624*v-74742*d<294870000000)
  (bonus: ¬ 294648*1000000<=1000000*t+2434298*n+1217079*m-1122903*v-74742*d)
  (extra:1000000*t+2460846*n+1230349*m-1146553*v-75293*d<295336000000)
  (no: ¬ 293160*1000000<=1000000*t+2378381*n+1189100*m-1098466*v-78933*d):
  t+n+m<=371107/\n+m+v<=105441/\v<=45508/\179091<= d/\
   t+n+m<=325600+v/\(100*t+200*(n+m)<=39061900/\250*t+493*(n+m)<=97064200)/\4*t+5*(n+m)<=1115650+d/\16*(t+n+m)+(n+m)<=3436485+7*d/\8*t+10*(n+m)<=2128956+2*d+4*v/\2*t+3*(n+m)<=676306+2*v/\t+n+m<=105441+d:=by
 push Not at no bonus
 refine ⟨?_,?_,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩<;>linarith
theorem ui1.ql1 {D:ubN} {s:ubh D} (h:ui1 s):
  (denominator (D.gj 2)).natDegree<=cost D/\
  1000000*(cost D:ℤ)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<294870000000:=by
 have deg:=Twin.unP _ D.ucc
 have adeg:=(degABC D).1
 have lo:=D.hWF_lo
 obtain ⟨_,_,bad,_⟩:=h
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<294870000000:=by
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
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=371107)/\D.n0+D.n1+D.n3<=105441/\
  D.n3<=45508/\179091<=(denominator (D.gj 2)).natDegree/\
   cost D+(D.n0+D.n1)<=325600+D.n3/\
   (100*cost D+200*(D.n0+D.n1)<=39061900/\250*cost D+493*(D.n0+D.n1)<=97064200)/\
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1115650+(denominator (D.gj 2)).natDegree/\
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3436485+7*(denominator (D.gj 2)).natDegree/\
    8*cost D+10*(D.n0+D.n1)<=2128956+2*(denominator (D.gj 2)).natDegree+4*D.n3/\
    2*cost D+3*(D.n0+D.n1)<=676306+2*D.n3/\
    cost D+(D.n0+D.n1)<=105441+(denominator (D.gj 2)).natDegree:=by
 have high:=h.xmg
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
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<294870000000:=by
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
   1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)<295336000000:=by
  by_contra paid
  apply bad
  unfold ujH
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  omega
 have bonus: ¬ 294648*1000000<=1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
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
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=371107)/\D.n0+D.n1<=105441/\
  D.n3<=45508/\179091<=(denominator (D.gj 2)).natDegree:=by
 have:=h.zZU
 omega
theorem ui1.bound {D:ubN} {s:ubh D} (h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=371107)/\D.n0+D.n1<=105441/\
  D.n3<=45508/\179091<=(denominator (D.gj 2)).natDegree:=by
 have:=h.narrow
 omega
theorem ui1.uu3 {D:ubN} {s:ubh D} (h:ui1 s):
   (100*cost D+200*(D.n0+D.n1)<=39061900/\250*cost D+493*(D.n0+D.n1)<=97064200)/\
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1115650+(denominator (D.gj 2)).natDegree/\
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3436485+7*(denominator (D.gj 2)).natDegree:=
 by have pr:=h.zZU;omega
