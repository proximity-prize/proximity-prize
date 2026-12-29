import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
import ProximityPrize.SubmissionBinaryLower.CrossFour73
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioCost6407
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.B71EF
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uAmE:affineMoments 1048575 2664 8133 2665 = ![3552445,6309142320,0,6615605753622840,13219634197176840030,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2664 8133 8133 = ![18121931,84962513858,0,89089545411167526,496519648324319396538,0,0,0]:=udB_m uAmE (by decide +kernel)
private theorem ulY:affineMoments 1048575 2664 8133 8134 = ![18124595,84984180170,0,89112264160725810,496704419914476920310,0,0,0]:=udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2664 8133 10798 = ![21673043,116996503358,3152795604,122679579645538818,800998963660425682488,31291566907964568114,29841998146872,4200311499540]:=udB_t ulY (by decide +kernel)
private theorem uAa0:affineMoments 1048575 2663 8129 2664 = ![3549780,6302042760,0,6608161336045620,13199802268751125950,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2663 8129 8130 = ![18108471,84868020108,0,88990461652466643,495784314117419448030,0,0,0]:=udB_m uAa0 (by decide +kernel)
private theorem ulT:affineMoments 1048575 2663 8129 10792 = ![21654255,116840945400,3149247156,122516465495577015,799558687844509650780,31241488486445988762,29794239587904,4194009456780]:=udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2663 8129 10793 = ![21654255,116840945400,3149247156,122516465495577015,799558687844509650780,31241488486445988762,29794239587904,4194009456780]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,791,10697208384,121,154,428011,8147861607,(if q=1 then 18842972839 else 33613102025),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 2679 18789 20224402305 217148206 q (695930985*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4B:rankKerD 2679 2664=12771524700/\localMoment 2679 2664=36260591009890:=
 ubt.ubs' (by decide +kernel)
theorem uA4A:rankKerD 2679 2663=12767934720/\localMoment 2679 2663=36244618205330:=
 ubt.ubs' (by decide +kernel)
theorem uA4C:rankKerD 2680 2664=12782256640/\localMoment 2680 2664=36298855287550:=
 ubt.ubs' (by decide +kernel)
theorem uA39:rankKerD 2678 2663=12757210803/\localMoment 2678 2663=36206396831840:=
 ubt.ubs' (by decide +kernel)
theorem uA58:rankKerD 3854 2664=29057098725/\localMoment 3854 2664=103796311732940:=
 ubt.ubs' (by decide +kernel)
theorem uA4T:rankKerD 3852 2663=29015000538/\localMoment 3852 2663=103596818661762:=
 ubt.ubs' (by decide +kernel)
theorem uA4E:rankKerD 2716 2664=13172155594/\localMoment 2716 2664=37695475347010:=
 ubt.ubs' (by decide +kernel)
theorem uA4D:rankKerD 2713 2663=13135717463/\localMoment 2713 2663=37561197163690:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B71EF
namespace ProximityPrize.SubmissionBinaryLower.B71EF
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def _cfg : UgZCore.Cfg :=
  ⟨2679,2664,1177,37,1,8133,18789,20229490439,219366207,721026826,721138714,5936200000000000000,true,83293511103,3,⟨true,791,10699842823,121,154,428011,8230899791,18928645462,0,0⟩,⟨true,791,10699842823,121,154,428011,8230899791,33742928189,0,0⟩,21673043,116996503358,3152795604,122679579645538818,800998963660425682488,31291566907964568114,29841998146872,4200311499540,21654255,116840945400,3149247156,122516465495577015,799558687844509650780,31241488486445988762,29794239587904,4194009456780,12771524700,36260591009890,12767934720,36244618205330,12757210803,36206396831840,12782256640,36298855287550,12757210803,36206396831840,29091091084,103954707636950,29048961495,103754990874280,13172155594,37695475347010,13135717463,37561197163690⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uA4B, uA4A, uA39, uA4C, uA39, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 11321464275 2664 11316221400 2663 12849068727 (-2354) (-2280) (-2352) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4268458216567010718246) 15613181824482210 30921119254655044 15456732109598476 (-15444995238423138) 182122380502 (-2558494189891308) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4269282733701567188964) 15613181023274775 30921426916239268 15457040564752558 (-15444655503411706) 490050475874 (-2558610712036080) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4269727730244607126224) 15613064501130003 30921735978963172 15457349627476462 (-15444356156338426) 798850614626 (-2558377536453960) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-8536916427214182416216) 31226363627310165 61842238466425074 30913464197759772 (-30889990455425300) 364244760788 (-5116988376234168) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-8538565461483295357652) 31226362024895295 61842853789593522 30914081108067936 (-30889310985402436) 980100951532 (-5117221420523712) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-8539455454569375232172) 31226128980605751 61843471915041330 30914699233515744 (-30888712291255876) 1597701229036 (-5116755069359472) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:273665*1000000<=1000000*t+1978040*n₀+988800*n₁-987960*n₃-163660*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem cross_pass_tight76 (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:273474712387<=1000000*t+1980449*n₀+989979*n₁-989228*n₃+11*E-163876*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.B71EF
end
namespace ProximityPrize.SubmissionBinaryLower.B76Eighth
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K76" => BinaryIRSProfile.Field
local notation "I76" => BinaryIRSProfile.Index
private theorem uAmE:affineMoments 1048575 2484 7267 2485 = ![3088855,5115143880,0,5363609436399060,9993745282370548545,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2484 7267 7267 = ![14969734,63040370640,0,66102539333183964,329866690317779652375,0,0,0]:=
udB_m uAmE (by decide +kernel)
private theorem ulY:affineMoments 1048575 2484 7267 7268 = ![14972218,63058421868,0,66121467396500178,330004240553898579513,0,0,0]:=
udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2484 7267 9752 = ![18057346,88034075178,2556028134,92310307957061046,543124922678016768768,22806377770522361499,21749882013288,3175225563510]:=
udB_t ulY (by decide +kernel)
private theorem uAa0:affineMoments 1048575 2483 7263 2484 = ![3086370,5108971140,0,5357136858639930,9977667399216869625,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2483 7263 7264 = ![14957500,62962924390,0,66021331152717970,329325592632569540755,0,0,0]:=
udB_m uAa0 (by decide +kernel)
private theorem ulT:affineMoments 1048575 2483 7263 9746 = ![18040144,87905110768,2552943006,92175079131225952,542047068371925175408,22766804171452161387,21712141644948,3170116592370]:=
udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2483 7263 9747 = ![18040144,87905110768,2552943006,92175079131225952,542047068371925175408,22766804171452161387,21712141644948,3170116592370]:=
udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,782,10951017055,108,154,428011,8044193044,(if q=1 then 18993112947 else 33965213195),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 2368 17203 18479887955 214379332 q (697904087*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4B:rankKerD 2368 2484=9183229504/\localMoment 2368 2484=23585162956272:=
 ubt.ubs' (by decide +kernel)
theorem uA4A:rankKerD 2368 2483=9180424608/\localMoment 2368 2483=23573769468720:=
 ubt.ubs' (by decide +kernel)
theorem rankOne76:rankKerD 2367 2483=9171739968/\localMoment 2367 2483=23545910283792:=
 ubt.ubs' (by decide +kernel)
theorem uA4C:rankKerD 2390 2484=9375573260/\localMoment 2390 2484=24204225270120:=
 ubt.ubs' (by decide +kernel)
theorem uA39:rankKerD 2388 2483=9355137658/\localMoment 2388 2483=24135853435345:=
 ubt.ubs' (by decide +kernel)
theorem uA58:rankKerD 3475 2484=21839873770/\localMoment 3475 2484=71100156900135:=
 ubt.ubs' (by decide +kernel)
theorem uA4T:rankKerD 3473 2483=21804994773/\localMoment 3473 2483=70949725275795:=
 ubt.ubs' (by decide +kernel)
theorem uA4E:rankKerD 2403 2484=9490339314/\localMoment 2403 2484=24575379999507:=
 ubt.ubs' (by decide +kernel)
theorem uA4D:rankKerD 2400 2483=9460900400/\localMoment 2400 2483=24477609636200:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B76Eighth
namespace ProximityPrize.SubmissionBinaryLower.B76Eighth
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K76" => BinaryIRSProfile.Field
local notation "I76" => BinaryIRSProfile.Index
private def _cfg : UgZCore.Cfg :=
  ⟨2368, 2484, 1108, 35, 22, 7267, 17203, 18484725355, 216592455, 697799759, 697904087, 5936200000000000000, true, 65789870566, 3,
   ⟨true,782,10953813258,108,154,428011,8127048603,19078764709,0,0⟩, ⟨true,782,10953813258,108,154,428011,8127048603,34095088949,0,0⟩,
   18057346, 88034075178, 2556028134, 92310307957061046, 543124922678016768768, 22806377770522361499, 21749882013288, 3175225563510,
   18040144, 87905110768, 2552943006, 92175079131225952, 542047068371925175408, 22766804171452161387, 21712141644948, 3170116592370,
   9183229504, 23585162956272, 9180424608, 23573769468720, 9171739968, 23545910283792, 9375573260, 24204225270120, 9355137658, 24135853435345, 21854059644, 71160181034405, 21819166245, 71009656218015, 9490339314, 24575379999507, 9460900400, 24477609636200⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uA4B, uA4A, rankOne76, uA4C, uA39, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), uA4E, uA4D⟩
private theorem _aw : _cfg.checkAW 10224654825 2484 10219411950 2483 11641129471 (-2216) (-2146) (-2172) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3423765397728178757040) 12588320158253952 24224228215753002 12104004605596458 (-12105778682176668) (-7444438728692) (-2152776602315970) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3424463961721320810144) 12588319490768624 24224480066523388 12104257099030204 (-12105500862641930) (-7216402463222) (-2152871061207192) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3424823806382091786198) 12588225031877402 24224733022338364 12104510054845180 (-12105255897308474) (-6968469236630) (-2152682029275012) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-6847530790549944284122) 25176640298467760 48448456396790718 24208009193846910 (-24211557347004726) (-14888877446694) (-4305553201546812) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-6848927918536228390330) 25176638963497104 48448960098331490 24208514180714402 (-24211001707935250) (-14432804915754) (-4305742119329256) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-6849647607857770342438) 25176450045714660 48449466009961442 24209020092344354 (-24210511777268338) (-13936938462570) (-4305364055464896) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:272065664360<=1000000*t+1924341*n₀+961526*n₁-961668*n₃-592*E-171022*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I76->K76} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K76[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K76) (P:K76->K76[X]) (Az:K76->Finset I76)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.B76Eighth
namespace ProximityPrize.SubmissionBinaryLower.B76Ha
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K76" => BinaryIRSProfile.Field
local notation "I76" => BinaryIRSProfile.Index
private theorem uAmE:affineMoments 1048575 2324 7989 2325 = ![2703975,4189358600,0,4392854599315700,7657843780257094025,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2324 7989 7989 = ![15869943,72079674008,0,75580926782695268,411646891731607423433,0,0,0]:=
udB_m uAmE (by decide +kernel)
private theorem ulY:affineMoments 1048575 2324 7989 7990 = ![15872267,72098240444,0,75600395080624642,411802423963765192319,0,0,0]:=
udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2324 7989 10314 = ![18572755,95765766970,2093327894,100417567523668630,630153907735219624970,20087093123976012519,19156566552116,2432970006950]:=
udB_t ulY (by decide +kernel)
private theorem uAa0:affineMoments 1048575 2323 7985 2324 = ![2701650,4183955300,0,4387188836719850,7644676547984338625,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2323 7985 7986 = ![15857307,71994790722,0,75491920312336101,411006824385273873873,0,0,0]:=
udB_m uAa0 (by decide +kernel)
private theorem ulT:affineMoments 1048575 2323 7985 10308 = ![18555471,95630257668,2090627406,100275475886681403,628954830701883474030,20051315055462363687,19122445888560,2428786051650]:=
udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2323 7985 10309 = ![18555471,95630257668,2090627406,100275475886681403,628954830701883474030,20051315055462363687,19122445888560,2428786051650]:=
udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,691,10613386679,112,173,427992,7113301766,(if q=1 then 17724591293 else 31893615705),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 2640 17285 18573641095 189506206 q (789097608*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4B:rankKerD 2640 2324=11166593530/\localMoment 2640 2324=29734991242705:=
 ubt.ubs' (by decide +kernel)
theorem uA4A:rankKerD 2640 2323=11163057324/\localMoment 2640 2323=29720629334781:=
 ubt.ubs' (by decide +kernel)
theorem rankOne76:rankKerD 2639 2323=11153488570/\localMoment 2639 2323=29688251172335:=
 ubt.ubs' (by decide +kernel)
theorem uA4C:rankKerD 2641 2324=11176169889/\localMoment 2641 2324=29767407888115:=
 ubt.ubs' (by decide +kernel)
theorem uA39:rankKerD 2639 2323=11153488570/\localMoment 2639 2323=29688251172335:=
 ubt.ubs' (by decide +kernel)
theorem uA58:rankKerD 3757 2324=24761043147/\localMoment 3757 2324=83403731150563:=
 ubt.ubs' (by decide +kernel)
theorem uA4T:rankKerD 3755 2323=24723442024/\localMoment 3755 2323=83235158812511:=
 ubt.ubs' (by decide +kernel)
theorem uA4E:rankKerD 2862 2324=13406589847/\localMoment 2862 2324=37550596745403:=
 ubt.ubs' (by decide +kernel)
theorem uA4D:rankKerD 2859 2323=13370560680/\localMoment 2859 2323=37418792523615:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B76Ha
namespace ProximityPrize.SubmissionBinaryLower.B76Ha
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K76" => BinaryIRSProfile.Field
local notation "I76" => BinaryIRSProfile.Index
private def _cfg : UgZCore.Cfg :=
  ⟨2640, 2324, 1117, 222, 1, 7989, 17285, 18578466599, 191442007, 789000000, 789097608, 5936200000000000000, true, 66812843414, 3,
   ⟨true,691,10616232814,112,173,427992,7185778082,17799913744,0,0⟩, ⟨true,691,10616232814,112,173,427992,7185778082,32008022458,0,0⟩,
   18572755, 95765766970, 2093327894, 100417567523668630, 630153907735219624970, 20087093123976012519, 19156566552116, 2432970006950,
   18555471, 95630257668, 2090627406, 100275475886681403, 628954830701883474030, 20051315055462363687, 19122445888560, 2428786051650,
   11166593530, 29734991242705, 11163057324, 29720629334781, 11153488570, 29688251172335, 11176169889, 29767407888115, 11153488570, 29688251172335, 24761043147, 83403731150563, 24723442024, 83235158812511, 13406589847, 37550596745403, 13370560680, 37418792523615⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uA4B, uA4A, uA39, uA4C, uA39, uA58, uA4T, uA4E, uA4D⟩
private theorem _aw : _cfg.checkAW 10813953975 2324 10808711100 2323 12482224767 (-2234) (-1790) (-2232) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4041366711571430422438) 14640170914520448 30191545372492516 15092116393367440 (-15027291562209610) 622832266416 (-2130661367173962) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4041925202405981855680) 14640170227968021 30191767335442270 15092339064404990 (-15026928125230612) 845101885120 (-2130738720387984) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4042254166581609625110) 14640092874753999 30191990552379374 15092562281342094 (-15026749271910372) 1068118986112 (-2130583914041884) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-8082733418020826936264) 29280341810485425 60383090706719310 30184232767606666 (-30054583105373116) 1245664532068 (-4261322731647436) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-8083850399689929802748) 29280340437380571 60383534632618818 30184678109681766 (-30053856231415120) 1690203769476 (-4261477438075480) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-8084508328041185341608) 29280185730952527 60383981066493026 30185124543555974 (-30053498524774640) 2136237971460 (-4261167825383280) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:276108505677<=1000000*t+2062239*n₀+1030870*n₁-1026443*n₃+42*E-145541*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I76->K76} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K76[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K76) (P:K76->K76[X]) (Az:K76->Finset I76)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.B76Ha
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQh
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
theorem crossPassF76 (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:285941199581<=1000000*t+2282276*n₀+1140995*n₁-1098913*n₃-99221*tau+95*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check ugzAw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check ugzAw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check ugzRm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check ugzRm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check ugzRm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check ugzRm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check ugzRm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check ugzRm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
end ProximityPrize.SubmissionBinaryLower.uAQh
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAC3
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
theorem crossPassF76 (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (room0:16201532325+2796*tau<=affineWeight n₀ n₁ n₃ E)
  (room1:16196289450+2795*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874))
  (row:282982973654<=1000000*t+2228049*n₀+1113873*n₁-1112974*n₃-110522*tau+92*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check ugzAw; unfold affineWeight at room0; linarith only [room0,hv,he,ec,plane,ht,hz]
 . apply UgZCore.aw2_of_check ugzAw; unfold affineWeight at room1; linarith only [room1,hv,he,ec,plane,ht,hz]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check ugzRm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check ugzRm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check ugzRm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check ugzRm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check ugzRm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check ugzRm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
end ProximityPrize.SubmissionBinaryLower.uAC3
