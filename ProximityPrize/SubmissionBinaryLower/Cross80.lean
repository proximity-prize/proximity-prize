import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.RateCross80x6800000
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2940 14156 2941 = ![4326211,8479373560,0,8891254890990220,19607439848356182655,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 2940 14156 14157 = ![37306859,290414445792,0,304521274783350820,2909338607094835359295,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufc:affineMoments 1048575 2940 14156 17097 = ![41628659,355831372472,4237525880,373115820206103330,3949796096467476307260,69433104368156416405,66216640403760,6230224046480]:=udB_t ufcAux1 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 2939 14152 2940 = ![4323270,8470727020,0,8882188349632990,19580784216765926455,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 2939 14152 14152 = ![37280944,290110532990,0,304202599471561814,2905268399194611045305,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux2:affineMoments 1048575 2939 14152 14153 = ![37283883,290152125718,0,304246212562007023,2905885611650591643073,0,0,0]:=udB_s ufaAux1 (by decide+kernel)
private theorem ufaAux3:affineMoments 1048575 2939 14152 17091 = ![41602743,355505833579,4233201141,372774468320268738,3945039750138252949274,69342262996741515521,66130007226231,6221744678799]:=udB_t ufaAux2 (by decide+kernel)
private theorem ufa:affineMoments 1048575 2939 14152 17092 = ![41602744,355505850670,4233204080,372774486241461124,3945040056429352018400,69342315667125937975,66130057456680,6221753316520]:=udB_s ufaAux3 (by decide+kernel)
private def _cfg:UgZCore.Cfg :=
 ⟨4715,2940,1376,612,0,14156,25916,27647594645,252840000,732914821,733038301,5936200000000000000,true,196654029360,2,
  ⟨true,788,9996851073,177,161,427765,8097018895,18091772816,0,0⟩,⟨true,788,9996851073,177,161,427765,8097018895,32136137494,0,0⟩,
  41628659,355831372472,4237525880,373115820206103330,3949796096467476307260,69433104368156416405,66216640403760,6230224046480,
  41602744,355505850670,4233204080,372774486241461124,3945040056429352018400,69342315667125937975,66130057456680,6221753316520,
  49235927030,208613832263465,49223232860,208539707210745,49199833705,208409033238125,49235927030,208613832263465,49176440429,208278414692717,87013612806,446129032211625,86927122205,445538040870125,64663327988,299465527616297,64565313110,298860289933535⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 17926438200 2940 17921195325 2939 19694766733 (-2752) (-1528) (-2752)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-8719039202463304306834) 30490911999607178 68589260313299398 34290346851685368 (-33227568908356218) 50891635200 (-3167445860792920)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-8719962816313295825454) 30490910460305650 68589697233808272 34290785503731712 (-33226383196715572) 491274783968 (-3167602489343880)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-8720574141162252476024) 30490753831754690 68590137296771472 34291225566694912 (-33226138859430772) 931337747168 (-3167289072335360)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-17438078393030684497720) 60981823957611612 137178520533013934 68580693656584184 (-66455137771375842) 101783270400 (-6334891717264040)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-17439925620730667534960) 60981820879008556 137179394374031682 68581570960676872 (-66452766348094550) 982549567936 (-6335204974365960)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-17441148270428580836100) 60981507621906636 137180274499958082 68582451086603272 (-66452277673524950) 1862675494336 (-6334578140348920)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (short41b:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃)
  (row:2860071675947239<=10000000000*t+22495389151*n₀+11246434167*n₁-10897119515*n₃-1038770340*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross80x6800000
namespace ProximityPrize.SubmissionBinaryLower.RateCross80x6800001
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2850 12042 2851 = ![4065526,7724499400,0,8099713096105300,17315161671199105075,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 2850 12042 12043 = ![30267322,202836175612,0,212688901649093200,1734238842214988465575,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufc:affineMoments 1048575 2850 12042 14893 = ![34328572,255601967187,3860219075,268017783833473350,2455021016118078365075,54511774638784133200,51986536861475,5501778760325]:=udB_t ufcAux1 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 2849 12038 2850 = ![4062675,7716374050,0,8091193061291725,17290879571980416325,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 2849 12038 12038 = ![30243881,202596183208,0,212437251660557781,1731470841737397775333,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux2:affineMoments 1048575 2849 12038 12039 = ![30246730,202630479470,0,212473213859427455,1731903754687390910945,0,0,0]:=udB_s ufaAux1 (by decide+kernel)
private theorem ufaAux3:affineMoments 1048575 2849 12038 14887 = ![34305130,255341653646,3856154976,267744825612772255,2451699600907885358921,54436183933729745576,51914447867712,5494054266624]:=udB_t ufaAux2 (by decide+kernel)
private theorem ufa:affineMoments 1048575 2849 12038 14888 = ![34305131,255341668533,3856157825,267744841222905431,2451699833295937950033,54436228406999164000,51914490280775,5494062383425]:=udB_s ufaAux3 (by decide+kernel)
private def _cfg:UgZCore.Cfg :=
 ⟨3981,2850,1328,612,0,12042,23442,25063663157,245100000,756027527,756147227,5936200000000000000,true,153171191320,2,
  ⟨true,764,9663070011,166,164,427762,7849682264,17510655123,0,0⟩,⟨true,764,9663070011,166,164,427762,7849682264,31097565495,0,0⟩,
  34328572,255601967187,3860219075,268017783833473350,2455021016118078365075,54511774638784133200,51986536861475,5501778760325,
  34305131,255341668533,3856157825,267744841222905431,2451699833295937950033,54436228406999164000,51914490280775,5494062383425,
  32871778721,122659643648695,32863212404,122613716628205,32844584510,122523415446760,32871778721,122659643648695,32825962315,122433159629355,62647292345,287128232115815,62577785747,286703459829563,45344560571,186893377866763,45266160605,186464466818880⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 15615378900 2850 15610136025 2849 17325936673 (-2656) (-1432) (-2656)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-7320862369280709818779) 25935367874451980 56323866327300594 28157645810610360 (-27576143910226798) 42404899200 (-3070364032298425)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-7321785739342116130335) 25935366605162133 56324262953164744 28158043814938666 (-27575111491756794) 441787269936 (-3070506710137950)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-7322342074090355677760) 25935223927322608 56324662060324744 28158442922098666 (-27574896310486794) 840894429936 (-3070221204192650)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-14641724728878393649820) 51870735714598829 112647732580101010 56315291583976330 (-55152287783978260) 84809798400 (-6140728060535600)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-14643571469001206272932) 51870733176019135 112648525831829310 56316087592632942 (-55150222947038252) 883574539872 (-6141013416214650)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-14644684138497685367782) 51870447820340085 112649324046149310 56316885806952942 (-55149792584498252) 1681788859872 (-6140442404324050)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (short41b:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃)
  (row:2823319395623960<=10000000000*t+21717438114*n₀+10857219896*n₁-10632218325*n₃-1183803623*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross80x6800001
namespace ProximityPrize.SubmissionBinaryLower.RateCross80x6800003
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2854 11808 2855 = ![4076940,7757057840,0,8133853046049080,17412545908329568010,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 2854 11808 11809 = ![29636133,195144283558,0,204623376786721198,1637035912525251693623,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufc:affineMoments 1048575 2854 11808 14663 = ![33708791,247110721813,3876492591,259114077031046726,2334260648761858560698,53798547751611032451,51306350092993,5532725578465]:=udB_t ufcAux1 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 2853 11804 2854 = ![4074085,7748909670,0,8125309082765415,17388161437117988100,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 2853 11804 11804 = ![29612910,194910190920,0,204377913144733890,1634383281911494547925,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux2:affineMoments 1048575 2853 11804 11805 = ![29615763,194943867732,0,204413225803808412,1634800112539210205613,0,0,0]:=udB_s ufaAux1 (by decide+kernel)
private theorem ufaAux3:affineMoments 1048575 2853 11804 14657 = ![33685567,246856251228,3872417080,258847245587359404,2331062992658183504196,53723710593937389015,51234979738652,5524968526332]:=udB_t ufaAux2 (by decide+kernel)
private theorem ufa:affineMoments 1048575 2853 11804 14658 = ![33685568,246856265885,3872419933,258847260956320326,2331063217921043737950,53723754441582899481,51235021555073,5524976665941]:=udB_s ufaAux3 (by decide+kernel)
private def _cfg:UgZCore.Cfg :=
 ⟨3901,2854,1327,147,0,11808,23224,24754089689,245444000,754971689,755091557,5936200000000000000,true,149819130702,2,
  ⟨true,765,9901598311,160,163,427763,7860657536,17760158695,0,0⟩,⟨true,765,9901598311,160,163,427763,7860657536,31591084413,0,0⟩,
  33708791,247110721813,3876492591,259114077031046726,2334260648761858560698,53798547751611032451,51306350092993,5532725578465,
  33685568,246856265885,3872419933,258847260956320326,2331063217921043737950,53723754441582899481,51235021555073,5524976665941,
  31431797609,115749285036340,31423638130,115705827094082,31405446354,115618997295551,31431797609,115749285036340,31387260285,115532212011620,60609210109,274706513970707,60541198155,274295511520507,34168818539,129008307090667,34102834954,128679849731666⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 15374206650 2854 15368963775 2853 17085502209 (-2654) (-2360) (-2654)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-7164079408563496174299) 25431403176876195 54928180552269754 27459802652141696 (-27227811570521372) 41909797028 (-3074689526613765)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-7165015820393773949881) 25431401930510179 54928578058795176 27460201504858542 (-27227245892952222) 442108282980 (-3074832806151286)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-7165574250410058612484) 25431258650972658 54928977985665460 27460601431728826 (-27226890268455662) 842035153264 (-3074546096387898)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-14328158807638079181412) 50862806320066822 109856361031783818 54919605267911254 (-54455623104977784) 83819594056 (-6149379049154872)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-14330031631298634732576) 50862803827334790 109857156044834662 54920402973344946 (-54454491749839484) 884216565960 (-6149665608229914)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-14331148491331204057782) 50862517268259748 109857955898575230 54921202827085514 (-54453780500846364) 1684070306528 (-6149092188703138)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (short41b:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃)
  (row:2817624699193052<=10000000000*t+21599000954*n₀+10797971822*n₁-10706072649*n₃-1208963402*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross80x6800003
namespace ProximityPrize.SubmissionBinaryLower.RateCross80x6800004
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2957 14830 2958 = ![4376361,8627266318,0,9046331465763691,20064763191063866638,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 2957 14830 14830 = ![39487801,320890860926,0,336478078278359627,3364507887483763097678,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufcAux2:affineMoments 1048575 2957 14830 14831 = ![39490758,320934713236,0,336524060709947431,3365189806944210230998,0,0,0]:=udB_s ufcAux1 (by decide+kernel)
private theorem ufcAux3:affineMoments 1048575 2957 14830 17787 = ![43862682,390081790396,4311444240,409029948524474919,4514181892540618162559,73729769306965284521,70314263517756,6375545438556]:=udB_t ufcAux2 (by decide+kernel)
private theorem ufc:affineMoments 1048575 2957 14830 17788 = ![43862683,390081808183,4311447197,409029967175475487,4514182224285965265575,73729824457973964097,70314316113915,6375554182405]:=udB_s ufcAux3 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 2956 14826 2957 = ![4373403,8618519512,0,9037159788035644,20037642540022031659,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 2956 14826 14827 = ![39467058,320653755912,0,336229455936515484,3361332178542327375589,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufa:affineMoments 1048575 2956 14826 17783 = ![43836026,389735150752,4307075272,408666470921088386,4508918099802154044954,73634737098548824313,70223633642608,6366935659936]:=udB_t ufaAux1 (by decide+kernel)
private def _cfg:UgZCore.Cfg :=
 ⟨4950,2957,1386,1128,0,14830,26658,28522122869,254302000,728704820,728829014,5936200000000000000,true,210471365643,2,
  ⟨true,792,9974925861,183,161,427765,8143749907,18116578616,0,0⟩,⟨true,792,9974925861,183,161,427765,8143749907,32162385255,0,0⟩,
  43862683,390081808183,4311447197,409029967175475487,4514182224285965265575,73729824457973964097,70314316113915,6375554182405,
  43836026,389735150752,4307075272,408666470921088386,4508918099802154044954,73634737098548824313,70223633642608,6366935659936,
  55141698281,242343378604845,55127457535,242258200831685,55102558631,242113342448089,55141698281,242343378604845,55077665640,241968542591367,95346646988,504720473415753,95254678131,504071965320669,87001905437,445916212022749,86883870910,445107194506685⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 18651003525 2957 18645760650 2956 20430665243 (-2772) (-516) (-2772)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-9172543139332886500798) 31943133525350464 72566661339474808 36279048540398672 (-34879562906376960) 53287422804 (-3185773677455478)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-9173452452354707019362) 31943131903417502 72567106390271996 36279495433714756 (-34877808749407250) 502022820222 (-3185933039240542)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-9174074623093555060126) 31942972541632438 72567554792387696 36279943835830456 (-34877725280615150) 950424935922 (-3185614153909189)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-18345086266078836334629) 63886267006864902 145133322579365826 72558097031011362 (-69759125764888340) 106574845608 (-6371547350539031)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-18346904892122477371757) 63886263762998978 145134212680960202 72558990817643530 (-69755617450948920) 1004045640444 (-6371866074109159)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-18348149233600173453285) 63885945039428850 145135109485191602 72559887621874930 (-69755450513364720) 1900849871844 (-6371228303446453)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (short41b:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃)
  (row:2872016563688897<=10000000000*t+22717846530*n₀+11357723139*n₁-10918747538*n₃-997281687*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross80x6800004
namespace ProximityPrize.SubmissionBinaryLower.RateCross80x6800005
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 3009 16525 3010 = ![4531555,9090299330,0,9531856074805085,21513399160835076845,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 3009 16525 16526 = ![45207957,406397059244,0,426137730664148237,4740028873301309878469,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufcAux3:affineMoments 1048575 3009 16525 19534 = ![49734997,485749279884,4542884640,509344476340493997,6200906045231978900789,85885699629055338320,81907073772160,6835905096160]:=udB_t ufcAux1 (by decide+kernel)
private theorem ufc:affineMoments 1048575 3009 16525 19535 = ![49734997,485749279884,4542884640,509344476340493997,6200906045231978900789,85885699629055338320,81907073772160,6835905096160]:=udB_s ufcAux3 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 3008 16521 3009 = ![4528545,9081242240,0,9522359041186880,21484822586677898000,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 3008 16521 16521 = ![45179397,406016489972,0,425738675303048396,4734154755004950594008,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux2:affineMoments 1048575 3008 16521 16522 = ![45182405,406066185140,0,425790784409311468,4735015649549522806520,0,0,0]:=udB_s ufaAux1 (by decide+kernel)
private theorem ufa:affineMoments 1048575 3008 16521 19530 = ![49706437,485346075412,4538357600,508921686279081196,6194199978186303732968,85778698846315250160,81805029763520,6826823853920]:=udB_t ufaAux2 (by decide+kernel)
private def _cfg:UgZCore.Cfg :=
 ⟨5566,3009,1390,727,0,16525,28561,30502574249,258774000,716124317,716250695,5936200000000000000,true,243760337805,2,
  ⟨true,806,9664174750,202,161,427765,8286689174,17948766772,0,0⟩,⟨true,806,9664174750,202,161,427765,8286689174,31755295712,0,0⟩,
  49734997,485749279884,4542884640,509344476340493997,6200906045231978900789,85885699629055338320,81907073772160,6835905096160,
  49706437,485346075412,4538357600,508921686279081196,6194199978186303732968,85778698846315250160,81805029763520,6826823853920,
  72586871909,349404028489320,72568108545,349284517875022,72539143459,349098138038056,72586871909,349404028489320,72510184390,348911825170300,118678470574,678721666443760,118571831335,677910609708410,95243190784,503449127041917,95117992459,502563903241506⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 20482864050 3009 20477621175 3008 22266491691 (-2780) (-1326) (-2780)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-10321610283843218808032) 35595502702227369 82961104681071826 41476272815273922 (-39741191700759262) 58655520240 (-3241844080338080)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-10322451300220324415713) 35595500863089200 82961566406697346 41476736684315806 (-39739724559645652) 524667533230 (-3242011999569280)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-10323102298508706403553) 35595332943858000 82962032058031746 41477202335650206 (-39739502454009172) 990318867630 (-3241675993606400)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-20643220553273989794908) 71191005354748301 165922209246295342 82952545572629706 (-79482383346023152) 117311040480 (-6483688156149120)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-20644902586028201010270) 71191001676471963 165923132697546382 82953473310713474 (-79479449063795932) 1049335066460 (-6484023994611520)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-20646204582604964985950) 71190665838009563 165924064000215182 82954404613382274 (-79479004852522972) 1980637735260 (-6483351982685760)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (short41b:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃)
  (row:2900128035088287<=10000000000*t+23306997069*n₀+11652427132*n₁-11164245188*n₃-910702535*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross80x6800005
namespace ProximityPrize.SubmissionBinaryLower.RateCross80x6800006
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2972 15563 2973 = ![4420851,8759179448,0,9184652210096876,20474885939358460823,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 2972 15563 15563 = ![41844626,355584017408,0,372856451071628596,3909146391224530216553,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufcAux2:affineMoments 1048575 2972 15563 15564 = ![41847598,355630270644,0,372904951054152390,3909901196452548022575,0,0,0]:=udB_s ufcAux1 (by decide+kernel)
private theorem ufc:affineMoments 1048575 2972 15563 18536 = ![46263990,428739959382,4377380042,449565934172255562,5181232316157301547688,78256239437713859277,74631046128648,6505880535002]:=udB_t ufcAux2 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 2971 15559 2972 = ![4417878,8750343692,0,9175387261667054,20447350512625029839,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 2971 15559 15560 = ![41823120,355328616590,0,372588644209550150,3905574708821838007265,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux3:affineMoments 1048575 2971 15559 18530 = ![46236540,428369982020,4372963650,449177985223798520,5175384917219700622100,78156651557172226005,74536071621660,6497130191310]:=udB_t ufaAux1 (by decide+kernel)
private theorem ufa:affineMoments 1048575 2971 15559 18531 = ![46236540,428369982020,4372963650,449177985223798520,5175384917219700622100,78156651557172226005,74536071621660,6497130191310]:=udB_s ufaAux3 (by decide+kernel)
private def _cfg:UgZCore.Cfg :=
 ⟨5206,2972,1391,2501,0,15563,27451,29618674535,255592000,725028917,725153741,5936200000000000000,true,225093158446,2,
  ⟨true,796,10082928335,188,161,427765,8184984391,18265815574,0,0⟩,⟨true,796,10082928335,188,161,427765,8184984391,32440244022,0,0⟩,
  46263990,428739959382,4377380042,449565934172255562,5181232316157301547688,78256239437713859277,74631046128648,6505880535002,
  46236540,428369982020,4372963650,449177985223798520,5175384917219700622100,78156651557172226005,74536071621660,6497130191310,
  61953164823,282875371050673,61937114507,282776921303761,61910590155,282615878050965,61953164823,282875371050673,61884071746,282454896664799,104614456015,572222397243261,104516544200,571509468526465,146909601310,910448423820241,146744540496,909080238697299⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 19435337625 2972 19430094750 2971 21207605275 (-2782) 2220 (-2782)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-9669521479191240980336) 33522399967099000 76914482312295790 38452960201622630 (-39608337730175492) 55660876128 (-3201938803535118)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-9670407909835531215108) 33522398256347020 76914933330501448 38453413182630336 (-39605605280089060) 510604246100 (-3202100603190168)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-9671036913934724857798) 33522236456691970 76915387927395576 38453867779524464 (-39605968042527940) 965201140228 (-3201776840473564)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-19339042945046336359042) 67044799887961460 153828964518506058 76905920350208442 (-79216675405720410) 111321752256 (-6403877602653844)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-19340815806334916828586) 67044796466457500 153829866554917374 76906826312223854 (-79211210505547546) 1021208492200 (-6404201201963944)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-19342073814533304113966) 67044472867147400 153830775748705630 76907735506012110 (-79211936030425306) 1930402280456 (-6403553676530736)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (short41b:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃)
  (row:2884961725757882<=10000000000*t+22944587252*n₀+11471152239*n₁-11814834638*n₃-955120296*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross80x6800006
namespace ProximityPrize.SubmissionBinaryLower.RateCross80x6800008
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2963 15625 2964 = ![4394130,8679871460,0,9101491876233770,20228065694929553825,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 2963 15625 15626 = ![41917967,357445177622,0,374808017202867781,3944977872867892876613,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufcAux3:affineMoments 1048575 2963 15625 18588 = ![46307651,430371729528,4337739406,451276967696612603,5217614327292455564450,77809102959799844087,74204623034880,6427444816130]:=udB_t ufcAux1 (by decide+kernel)
private theorem ufc:affineMoments 1048575 2963 15625 18589 = ![46307651,430371729528,4337739406,451276967696612603,5217614327292455564450,77809102959799844087,74204623034880,6427444816130]:=udB_s ufcAux3 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 2962 15621 2963 = ![4391166,8671089128,0,9092282946848036,20200779637159623983,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 2962 15621 15621 = ![41890491,357096070530,0,374441952293323110,3939862470812669160030,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux2:affineMoments 1048575 2962 15621 15622 = ![41893453,357142339932,0,374490469227140019,3940620353835823095519,0,0,0]:=udB_s ufaAux1 (by decide+kernel)
private theorem ufa:affineMoments 1048575 2962 15621 18584 = ![46280175,430000674016,4333349722,450887888226956116,5211734350834666064993,77709914802715718237,74110029734364,6418773727002]:=udB_t ufaAux2 (by decide+kernel)
private def _cfg:UgZCore.Cfg :=
 ⟨5208,2963,1404,1123,0,15625,27477,29310771713,254818000,727227577,727352023,5936200000000000000,true,228481726122,2,
  ⟨true,794,9669470610,194,162,427764,8160264107,17827637565,0,0⟩,⟨true,794,9669470610,194,162,427764,8160264107,31576247557,0,0⟩,
  46307651,430371729528,4337739406,451276967696612603,5217614327292455564450,77809102959799844087,74204623034880,6427444816130,
  46280175,430000674016,4333349722,450887888226956116,5211734350834666064993,77709914802715718237,74110029734364,6418773727002,
  61861578808,282310886590565,61845493437,282212368033764,61819024240,282051689163761,61861578808,282310886590565,61792560968,281891071996708,104880654778,574338470064737,104782562906,573623491149220,95335540560,504575162050687,95210472077,503689515873124⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 19490912100 2963 19485669225 2962 21268037231 (-2808) (-562) (-2808)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-9716444037907773921702) 33655789342591259 76987315645925234 38489377216527478 (-36644795698454328) 56310463872 (-3192226336953446)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-9717347709959308842285) 33655787630224784 76987768151167404 38489831680490226 (-36642966226528668) 512732708748 (-3192386670893160)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-9717972677252408787613) 33655627296285070 76988224221776268 38490287751099090 (-36642874947439572) 968803317612 (-3192065840595424)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-19432888062455200560348) 67311578638902343 153974631185985530 76978754380128412 (-73289591346518466) 112620927744 (-6384452669517208)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-19434695406558270401514) 67311575214169393 153975536196469870 76979663308053908 (-73285932402667146) 1025465417496 (-6384773337396636)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-19435945341144470292170) 67311254546289965 153976448337687598 76980575449271636 (-73285749844488954) 1937606635224 (-6384131676801164)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (short41b:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃)
  (row:2887473346352449<=10000000000*t+22875290228*n₀+11436508793*n₁-10887592326*n₃-948449367*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross80x6800008
namespace ProximityPrize.SubmissionBinaryLower.RateCross80x6800010
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2982 15615 2983 = ![4450636,8847864368,0,9277644955743416,20751772354759085738,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 2982 15615 15615 = ![42125576,359168297116,0,376614836560559132,3961745935883508654158,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufcAux2:affineMoments 1048575 2982 15615 15616 = ![42128558,359214861046,0,376663662329014211,3962508350257934712743,0,0,0]:=udB_s ufcAux1 (by decide+kernel)
private theorem ufc:affineMoments 1048575 2982 15615 18598 = ![46574720,433063388288,4421707612,454099372942823808,5250979953309412205440,79312981816840635542,75638835281632,6593870920252]:=udB_t ufcAux2 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 2981 15611 2982 = ![4447653,8838969062,0,9268317564702119,20723958074673938084,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 2981 15611 15612 = ![42103998,358911183512,0,376345233714241154,3958138275493276087829,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux3:affineMoments 1048575 2981 15611 18592 = ![46547178,432690927942,4417261450,453708820399848684,5245073614203314657304,79212386961019418645,75542900447140,6585031951190]:=udB_t ufaAux1 (by decide+kernel)
private theorem ufa:affineMoments 1048575 2981 15611 18593 = ![46547178,432690927942,4417261450,453708820399848684,5245073614203314657304,79212386961019418645,75542900447140,6585031951190]:=udB_s ufaAux3 (by decide+kernel)
private def _cfg:UgZCore.Cfg :=
 ⟨5223,2982,1396,1101,0,15615,27543,29438634149,256452000,722602011,722727255,5936200000000000000,true,227431472390,2,
  ⟨true,799,9812836352,192,161,427765,8212470572,18023209772,0,0⟩,⟨true,799,9812836352,192,161,427765,8212470572,31941288983,0,0⟩,
  46574720,433063388288,4421707612,454099372942823808,5250979953309412205440,79312981816840635542,75638835281632,6593870920252,
  46547178,432690927942,4417261450,453708820399848684,5245073614203314657304,79212386961019418645,75542900447140,6585031951190,
  62566762252,286617494529534,62550607615,286518075901792,62523907537,286355433577843,62566762252,286617494529534,62497213422,286192853531466,105666998174,579910920277002,105568430692,579190818522958,95590439209,506201109037667,95465075272,505312956417766⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 19500349275 2982 19495106400 2981 21278777829 (-2792) (-590) (-2792)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-9701863761548018122020) 33634651552058304 77164907843550770 38578173228485576 (-36839877363478986) 56240400720 (-3212731758350702)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-9702759774343611902422) 33634649829812718 77165363547608996 38578630908349574 (-36838064945247006) 515895629228 (-3212895197024352)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-9703395181943047246703) 33634486391139068 77165822853928244 38579090214668822 (-36837967885530546) 975201948476 (-3212568155169058)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-19403727509670348168722) 67269303057569430 154329815580313154 77156346403582922 (-73679754675975242) 112480801440 (-6425463512255242)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-19405519535261535729526) 67269299613078258 154330726988429606 77157261763310918 (-73676129839511282) 1031791258456 (-6425790389602542)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-19406790350460406418088) 67268972735730958 154331645601068102 77158180375949414 (-73675935720078362) 1950403896952 (-6425136305891954)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (short41b:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃)
  (row:2884954171604474<=10000000000*t+22942470997*n₀+11470099399*n₁-10952439546*n₃-955141136*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross80x6800010
namespace ProximityPrize.SubmissionBinaryLower.RateCross80x6800011
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2980 15569 2981 = ![4444671,8830079720,0,9258996427359140,20696171764254517685,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 2980 15569 15569 = ![41963205,356795726450,0,374127018554031290,3924155136796261315925,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufcAux2:affineMoments 1048575 2980 15569 15570 = ![41966185,356842122070,0,374175667836834080,3924912557480217953435,0,0,0]:=udB_s ufcAux1 (by decide+kernel)
private theorem ufc:affineMoments 1048575 2980 15569 18550 = ![46406385,430384414140,4412818270,451290267922936500,5204445821250042154050,78936055029295623635,75279369517100,6576201871470]:=udB_t ufcAux2 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 2979 15565 2980 = ![4441690,8821196340,0,9249681541617330,20668413404743923885,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 2979 15565 15566 = ![41941677,356539828944,0,373858690877499417,3920574160033863055419,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux3:affineMoments 1048575 2979 15565 18544 = ![46378897,430013536314,4408378070,450901374770678247,5198579362689635692404,78835827858444148035,75183785334680,6567380675130]:=udB_t ufaAux1 (by decide+kernel)
private theorem ufa:affineMoments 1048575 2979 15565 18545 = ![46378897,430013536314,4408378070,450901374770678247,5198579362689635692404,78835827858444148035,75183785334680,6567380675130]:=udB_s ufaAux3 (by decide+kernel)
private def _cfg:UgZCore.Cfg :=
 ⟨5207,2980,1395,1082,0,15569,27489,29378379509,256280000,723086522,723211682,5936200000000000000,true,226326324270,2,
  ⟨true,799,9792738646,192,161,427765,8206972969,17997614463,0,0⟩,⟨true,799,9792738646,192,161,427765,8206972969,31892847051,0,0⟩,
  46406385,430384414140,4412818270,451290267922936500,5204445821250042154050,78936055029295623635,75279369517100,6576201871470,
  46378897,430013536314,4408378070,450901374770678247,5198579362689635692404,78835827858444148035,75183785334680,6567380675130,
  62108084248,283824721495427,62092044342,283726182086083,62065454539,283564643208695,62108084248,283824721495427,62038870695,283403166376415,105015515173,575087032963067,104917358160,574371454554305,94378862465,497557029065335,94254512719,496680039205775⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 19450017675 2980 19444774800 2979 21227335493 (-2790) (-626) (-2790)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-9670949995086771640838) 33535525126874332 76897704523470956 38444571470073824 (-36724030311934210) 56037708000 (-3210575237132530)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-9671846098581994287288) 33535523410855143 76898159298352178 38445028212600468 (-36722242094187890) 514747439100 (-3210738347121120)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-9672480241972935484758) 33535360300866553 76898617660198178 38445486574446468 (-36722139250275490) 973109285100 (-3210411962856540)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-19341899976799599180424) 67071050207369767 153795408940594618 76889142886979960 (-73448060573080066) 112075416000 (-6421150469824860)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-19343692183790044473324) 67071046775331389 153796318490357062 76890056372033248 (-73444484137587426) 1029494878200 (-6421476689802040)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-19344960470571926868264) 67070720555354209 153797235214049062 76890973095725248 (-73444278449762626) 1946218570200 (-6420823921272880)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (short41b:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃)
  (row:2884263104910374<=10000000000*t+22930607267*n₀+11464163865*n₁-10950274254*n₃-957321446*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross80x6800011
namespace ProximityPrize.SubmissionBinaryLower.RateCross80x6800012
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2976 15528 2977 = ![4432753,8794581952,0,9221774373027424,20585305844190467224,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 2976 15528 15529 = ![41793781,354477496660,0,371696181079097548,3888734740509312390496,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufc:affineMoments 1048575 2976 15528 18505 = ![46222069,427635029556,4395076832,448407332349796860,5158326029313412901000,78420531872681593768,74787727803872,6540974756576]:=udB_t ufcAux1 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 2975 15524 2976 = ![4429776,8785722400,0,9212484472718800,20557659100872002200,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 2975 15524 15524 = ![41766350,354130366750,0,371332189393198800,3883674637765040280250,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux2:affineMoments 1048575 2975 15524 15525 = ![41769325,354176550650,0,371380616671717475,3884426422836764190950,0,0,0]:=udB_s ufaAux1 (by decide+kernel)
private theorem ufaAux3:affineMoments 1048575 2975 15524 18499 = ![46194637,427265739707,4390645569,448020104310292450,5152498572334500320600,78320743396498217750,74692561993731,6532180180575]:=udB_t ufaAux2 (by decide+kernel)
private theorem ufa:affineMoments 1048575 2975 15524 18500 = ![46194638,427265758206,4390648544,448020123707878400,5152498931170442809650,78320801104316419000,74692617028256,6532189031200]:=udB_s ufaAux3 (by decide+kernel)
private def _cfg:UgZCore.Cfg :=
 ⟨5193,2976,1393,2346,0,15528,27432,29568179681,255936000,724056422,724181414,5936200000000000000,true,225035447406,2,
  ⟨true,797,9959750128,190,161,427765,8195978945,18153631921,0,0⟩,⟨true,797,9959750128,190,161,427765,8195978945,32210379342,0,0⟩,
  46222069,427635029556,4395076832,448407332349796860,5158326029313412901000,78420531872681593768,74787727803872,6540974756576,
  46194638,427265758206,4390648544,448020123707878400,5152498931170442809650,78320801104316419000,74692617028256,6532189031200,
  61672508045,281176959461432,61656563171,281079194960088,61630086428,280918739338032,61672508045,281176959461432,61603615636,280758345511160,104344825887,570160467573906,104247090020,569449506583040,140193124526,853567518729744,140032994216,852263135553640⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 19402831800 2976 19397588925 2975 21177604857 (-2786) 1906 (-2786)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-9644139969566528467238) 33447096855328478 76673419127051004 38332428644521968 (-38931793931730906) 55757889600 (-3206257211760928)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-9645033419021082235488) 33447095146126872 76673872032278714 38332883509028660 (-38929121308465174) 512581234900 (-3206419665757056)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-9645664985999685019664) 33446932692130744 76674328509062330 38333339985812276 (-38929433600191510) 969058018516 (-3206094593918144)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-19288279925814050990020) 66894193664462318 153346838148206938 76664857236102352 (-77863587809692262) 111515779200 (-6412514419093568)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-19290066824723158526520) 66894190246059106 153347743958662358 76665766965115736 (-77858242563160798) 1025162469800 (-6412839327085824)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-19291329958680364094872) 66893865338066850 153348656912229590 76666679918682968 (-77858867146613470) 1938116037032 (-6412189183408000)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (short41b:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃)
  (row:2883871317867769<=10000000000*t+22924173411*n₀+11460943321*n₁-11639164033*n₃-958561619*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross80x6800012
namespace ProximityPrize.SubmissionBinaryLower.RateCross80x6800014
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 3014 16732 3015 = ![4546620,9135675120,0,9579435971116440,21656709871701491730,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 3014 16732 16733 = ![45899531,417433645308,0,437710417752498176,4928803330889318963313,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufc:affineMoments 1048575 3014 16732 19747 = ![50441629,497997595555,4565566511,522187752756156784,6429595562747194859560,87317462576660067191,83272510689797,6881451827745]:=udB_t ufcAux1 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 3013 16728 3014 = ![4543605,9126587910,0,9569907354434295,21627990621021506700,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 3013 16728 16728 = ![45870744,417046116838,0,437304065151107062,4922753328573023762653,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux2:affineMoments 1048575 3013 16728 16729 = ![45873757,417096518302,0,437356914861683284,4923637398531542804269,0,0,0]:=udB_s ufaAux1 (by decide+kernel)
private theorem ufaAux3:affineMoments 1048575 3013 16728 19741 = ![50412841,497587336854,4561021400,521757565807339956,6422700497546988644300,87209009996501030815,83169082137852,6872316158652]:=udB_t ufaAux2 (by decide+kernel)
private theorem ufa:affineMoments 1048575 3013 16728 19742 = ![50412842,497587356595,4561024413,521757586507256018,6422700906184031624242,87209072365348125621,83169141617485,6872325236821]:=udB_s ufaAux3 (by decide+kernel)
private def _cfg:UgZCore.Cfg :=
 ⟨5643,3014,1389,81,0,16732,28788,30625500125,259204000,714937965,715064553,5936200000000000000,true,247578707027,2,
  ⟨true,808,9949400070,197,160,427766,8300413678,18247716596,0,0⟩,⟨true,808,9949400070,197,160,427766,8300413678,32346333342,0,0⟩,
  50441629,497997595555,4565566511,522187752756156784,6429595562747194859560,87317462576660067191,83272510689797,6881451827745,
  50412842,497587356595,4561024413,521757586507256018,6422700906184031624242,87209072365348125621,83169141617485,6872325236821,
  74932818774,364583982284082,74913437093,364459611471340,74883967323,364267720473987,74932818774,364583982284082,74854503580,364075897485302,121697944407,702280517237923,121589465689,701448222169211,77340562485,380359350674235,77230648340,379637634327622⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 20705161950 3014 20699919075 3013 22489678541 (-2778) (-2616) (-2778)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-10463869726063497904785) 36041556880338567 84266903014321242 42129172246438008 (-41848033514476230) 59204719332 (-3247237741542421)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-10464698443239759092465) 36041555015063413 84267365880674818 42129637293554564 (-41847439947179984) 526432152870 (-3247406499445702)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-10465352343661137481980) 36041386257160132 84267832744759846 42130104157639592 (-41847000308430368) 993296237898 (-3247068815581514)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-20927739437491674591976) 72083113710264292 168533805910775458 84258344433948530 (-83696066970418052) 118409438664 (-6494475478542744)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-20929396871844196967336) 72083109979713984 168534731643482610 84259274528181642 (-83694879835825560) 1052864305740 (-6494812994349306)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-20930704672686953746366) 72082772463907422 168535665371652666 84260208256351698 (-83694000558326328) 1986592475796 (-6494137626620930)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (short41b:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃)
  (row:2903704166385237<=10000000000*t+23380852263*n₀+11689368399*n₁-11610818743*n₃-900927837*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross80x6800014
namespace ProximityPrize.SubmissionBinaryLower.RateCross80x6800015
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2982 15646 2983 = ![4450636,8847864368,0,9277644955743416,20751772354759085738,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 2982 15646 15647 = ![42221016,360660072044,0,378179074313409548,3986195762742033899390,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufc:affineMoments 1048575 2982 15646 18629 = ![46667178,434646431799,4421709103,455759312654538120,5279472914023054945607,79456742195723408705,75775935993443,6593875367905]:=udB_t ufcAux1 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 2981 15642 2982 = ![4447653,8838969062,0,9268317564702119,20723958074673938084,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 2981 15642 15642 = ![42193443,360308895812,0,377810839755918239,3981040575452853213224,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux2:affineMoments 1048575 2981 15642 15643 = ![42196424,360355524614,0,377859733547533699,3981805372141302238544,0,0,0]:=udB_s ufaAux1 (by decide+kernel)
private theorem ufaAux3:affineMoments 1048575 2981 15642 18623 = ![46639604,434273006134,4417259960,455367747902287979,5273541677270923277639,79355944592554591335,75679807803820,6585027509500]:=udB_t ufaAux2 (by decide+kernel)
private theorem ufa:affineMoments 1048575 2981 15642 18624 = ![46639605,434273024757,4417262941,455367767429897223,5273542040933590228651,79356002804357747699,75679863318983,6585036395861]:=udB_s ufaAux3 (by decide+kernel)
private def _cfg:UgZCore.Cfg :=
 ⟨5234,2982,1396,638,0,15646,27574,29379670967,256452000,722602015,722727259,5936200000000000000,true,227985321430,2,
  ⟨true,799,9793175552,192,161,427765,8212470347,18003548747,0,0⟩,⟨true,799,9793175552,192,161,427765,8212470347,31901966933,0,0⟩,
  46667178,434646431799,4421709103,455759312654538120,5279472914023054945607,79456742195723408705,75775935993443,6593875367905,
  46639605,434273024757,4417262941,455367767429897223,5273542040933590228651,79356002804357747699,75679863318983,6585036395861,
  62860938904,288411275275247,62844702031,288311255195819,62817936360,288147927031462,62860938904,288411275275247,62791176652,287984661275863,106052773366,582790418517335,105953961750,582067613461327,81158124635,405894114441291,81045011706,405138184846674⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 19532855100 2982 19527612225 2981 21311260851 (-2792) (-1516) (-2792)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-9723162194709143010153) 33701438092220898 77354496137366842 38672967412966794 (-37226806014836646) 56315332416 (-3212731638302837)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-9724056427076359046073) 33701436366555513 77354951832130520 38673425088390126 (-37225495193957658) 515970974140 (-3212895077031654)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-9724691830866671810980) 33701272927826696 77355411138449768 38673884394709374 (-37225245799838754) 975277293388 (-3212568035066026)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-19446324375963126332130) 67402876137802191 154708992167682926 77345934772414172 (-74453611978155086) 112630664832 (-6425463272159512)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-19448112840697558403970) 67402872686471421 154709903557210282 77346850123260836 (-74450990336397110) 1031941948280 (-6425790149617146)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-19449383648278183933784) 67402545809013787 154710822169848778 77347768735899332 (-74450491548159302) 1950554586776 (-6425136065685890)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (short41b:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃)
  (row:2885556237515128<=10000000000*t+22953260936*n₀+11475496631*n₁-11045649783*n₃-953248277*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross80x6800015
namespace ProximityPrize.SubmissionBinaryLower.RateCross80x6800016
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2978 15633 2979 = ![4438710,8812318920,0,9240372905379540,20640682977391547475,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 2978 15633 15633 = ![42128649,359536049448,0,377000452532878872,3970182614214488080848,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufcAux2:affineMoments 1048575 2978 15633 15634 = ![42131627,359582604522,0,377049269015165669,3970945762282077578349,0,0,0]:=udB_s ufcAux1 (by decide+kernel)
private theorem ufc:affineMoments 1048575 2978 15633 18612 = ![46565869,433307050558,4403940850,454354871213915422,5258532423406632223303,79068181951499756305,75405375664260,6558568356210]:=udB_t ufcAux2 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 2977 15629 2978 = ![4435731,8803447458,0,9231070516548621,20612980463453070693,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 2977 15629 15630 = ![42107061,359278669276,0,376730570169999517,3966568109184836889853,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux3:affineMoments 1048575 2977 15629 18606 = ![46538325,432934400940,4399506608,453964120204996365,5252619072972295722405,78967810290493095160,75309653685184,6549764908752]:=udB_t ufaAux1 (by decide+kernel)
private theorem ufa:affineMoments 1048575 2977 15629 18607 = ![46538325,432934400940,4399506608,453964120204996365,5252619072972295722405,78967810290493095160,75309653685184,6549764908752]:=udB_s ufaAux3 (by decide+kernel)
private def _cfg:UgZCore.Cfg :=
 ⟨5230,2978,1394,517,0,15633,27545,29325452579,256108000,723571136,723696212,5936200000000000000,true,227183729821,2,
  ⟨true,798,9826266086,191,161,427765,8201475393,18025644327,0,0⟩,⟨true,798,9826266086,191,161,427765,8201475393,31951655467,0,0⟩,
  46565869,433307050558,4403940850,454354871213915422,5258532423406632223303,79068181951499756305,75405375664260,6558568356210,
  46538325,432934400940,4399506608,453964120204996365,5252619072972295722405,78967810290493095160,75309653685184,6549764908752,
  62689040804,287358940382136,62672824861,287259157075040,62646112964,287096297267437,62689040804,287358940382136,62619407022,286933499737224,105727935585,580425835244520,105629324725,579705225097376,77300619918,380203660430777,77190913944,379482954001032⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 19515029325 2978 19509786450 2977 21291060235 (-2788) (-1754) (-2788)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-9715589429444290681980) 33673355567232960 77302617254872512 38647027874172910 (-37382141980964324) 56101100648 (-3208415801227118)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-9716479348579256152562) 33673353845314935 77303071069132724 38647483665113500 (-37380982042058404) 513868280946 (-3208578582971614)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-9717112200535471708349) 33673191063570439 77303528487800476 38647941083781252 (-37380694268621088) 971286948698 (-3208252855415668)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-19431178845461907145140) 67346711087927595 154605234402909346 77294055694933936 (-74764283910264760) 112202201296 (-6416831598019994)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-19432958683731838086304) 67346707644091545 154606142031429770 77294967276815116 (-74761964032452920) 1027736561892 (-6417157161508986)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-19434224387644269197878) 67346382080602553 154607056868765274 77295882114150620 (-74761388485578288) 1942573897396 (-6416505706397094)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (short41b:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃)
  (row:2885711717201367<=10000000000*t+22956995178*n₀+11477362217*n₁-11101025204*n₃-952761753*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw;linarith only[short41b,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross80x6800016
