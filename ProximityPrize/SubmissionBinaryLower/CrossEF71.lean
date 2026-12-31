import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossFour73
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioCost6407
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2664 8133 8133 = ![18121931,84962513858,0,89089545411167526,496519648324319396538,0,0,0]:=by
 apply udB 1048575 2664 8133 2665 2734 0 2664 0 2665 0 0 (by decide) _ _ uAmE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2664 8133 8134 = ![18124595,84984180170,0,89112264160725810,496704419914476920310,0,0,0]:=by
 rw[show (8134:ℕ)=8133+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2664 8133 10798 = ![21673043,116996503358,3152795604,122679579645538818,800998963660425682488,31291566907964568114,29841998146872,4200311499540]:=by
 apply udB 1048575 2664 8133 8134 1332 1 2664 2 2662 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAa0:affineMoments 1048575 2663 8129 2664 = ![3549780,6302042760,0,6608161336045620,13199802268751125950,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2663 8129 8130 = ![18108471,84868020108,0,88990461652466643,495784314117419448030,0,0,0]:=by
 apply udB 1048575 2663 8129 2664 2733 0 2663 0 2664 0 0 (by decide) _ _ uAa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2663 8129 10792 = ![21654255,116840945400,3149247156,122516465495577015,799558687844509650780,31241488486445988762,29794239587904,4194009456780]:=by
 apply udB 1048575 2663 8129 8130 1331 1 2662 2 2662 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2663 8129 10793 = ![21654255,116840945400,3149247156,122516465495577015,799558687844509650780,31241488486445988762,29794239587904,4194009456780]:=by
 rw[show (10793:ℕ)=10792+1 by decide,momentsNext,ulT]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,714,10980119153,118,168,427758,7338473157,(if q=1 then 18316495158 else 32964840926),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 2679 18789 20244669545 229104000 q (808838593*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem uA4B:rankKerD 2679 2664=12771524700/\localMoment 2679 2664=36260591009890:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4A:rankKerD 2679 2663=12767934720/\localMoment 2679 2663=36244618205330:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4C:rankKerD 2680 2664=12782256640/\localMoment 2680 2664=36298855287550:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA39:rankKerD 2678 2663=12757210803/\localMoment 2678 2663=36206396831840:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA58:rankKerD 3854 2664=29057098725/\localMoment 3854 2664=103796311732940:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4T:rankKerD 3852 2663=29015000538/\localMoment 3852 2663=103596818661762:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4E:rankKerD 2716 2664=13172155594/\localMoment 2716 2664=37695475347010:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4D:rankKerD 2713 2663=13135717463/\localMoment 2713 2663=37561197163690:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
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
private def _cfg:UgZCore.Cfg :=
 ⟨2679,2664,1186,37,0,8133,18789,20244669545,229104000,808726705,808838593,5936200000000000000,true,83771101509,3,
  ⟨true,714,10980119153,118,168,427758,7338473157,18316495158,0,0⟩,⟨true,714,10980119153,118,168,427758,7338473157,32964840926,0,0⟩,
  21673043,116996503358,3152795604,122679579645538818,800998963660425682488,31291566907964568114,29841998146872,4200311499540,
  21654255,116840945400,3149247156,122516465495577015,799558687844509650780,31241488486445988762,29794239587904,4194009456780,
  12771524700,36260591009890,12767934720,36244618205330,12757210803,36206396831840,12771524700,36260591009890,12746492213,36168203989762,29244320485,104669524749770,29202049488,104468799556690,13172155594,37695475347010,13135717463,37561197163690⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uA4B,uA4A,uA39,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 11321464275 2664 11316221400 2663 12885536901 (-2372) (-2298) (-2372)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-4807084947761635154844) 17512257367817355 34682129940868702 17336770349200048 (-17323612094184690) 26874741024 (-2869692650129100)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-4807915449168906758784) 17512256566609920 34682439966743602 17337081168644806 (-17323269994882582) 338487361442 (-2869809172273872)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-4808365233712453172268) 17512140044465148 34682751392733874 17337392594635078 (-17322968284542934) 649913351714 (-2869575996691752)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-9614169889579372090556) 35024514713980455 69364259838852390 34673540676962916 (-34647224166948404) 53749482048 (-5739385296709752)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-9615830892393915298436) 35024513111565585 69364879890602190 34674162315852432 (-34646539968344188) 676974722884 (-5739618340999296)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-9616730461481008125404) 35024280067276041 69365502742582734 34674785167832976 (-34645936547664892) 1299826703428 (-5739151989835056)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:274770*1000000<=1000000*t+1978040*n₀+988800*n₁-987960*n₃-163660*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem cross_pass_tight76(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:274573251557<=1000000*t+1980449*n₀+989979*n₁-989228*n₃+11*E-163876*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2484 7267 7267 = ![14969734,63040370640,0,66102539333183964,329866690317779652375,0,0,0]:=
by
 apply udB 1048575 2484 7267 2485 2391 0 2484 0 2485 0 0 (by decide) _ _ uAmE
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide+kernel
private theorem ulY:affineMoments 1048575 2484 7267 7268 = ![14972218,63058421868,0,66121467396500178,330004240553898579513,0,0,0]:=
by
 rw[show (7268:ℕ)=7267+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2484 7267 9752 = ![18057346,88034075178,2556028134,92310307957061046,543124922678016768768,22806377770522361499,21749882013288,3175225563510]:=
by
 apply udB 1048575 2484 7267 7268 1242 1 2484 2 2482 2 (-2) (by decide) _ _ ulY
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide+kernel
private theorem uAa0:affineMoments 1048575 2483 7263 2484 = ![3086370,5108971140,0,5357136858639930,9977667399216869625,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2483 7263 7264 = ![14957500,62962924390,0,66021331152717970,329325592632569540755,0,0,0]:=
by
 apply udB 1048575 2483 7263 2484 2390 0 2483 0 2484 0 0 (by decide) _ _ uAa0
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide+kernel
private theorem ulT:affineMoments 1048575 2483 7263 9746 = ![18040144,87905110768,2552943006,92175079131225952,542047068371925175408,22766804171452161387,21712141644948,3170116592370]:=
by
 apply udB 1048575 2483 7263 7264 1241 1 2482 2 2482 2 (-2) (by decide) _ _ ulS
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide+kernel
theorem ufa:affineMoments 1048575 2483 7263 9747 = ![18040144,87905110768,2552943006,92175079131225952,542047068371925175408,22766804171452161387,21712141644948,3170116592370]:=
by
 rw[show (9747:ℕ)=9746+1 by decide,momentsNext,ulT]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,706,11383986334,104,168,427758,7260339103,(if q=1 then 18642228285 else 33655370878),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
 uhe.allowance 2368 17203 18499157703 226659616 q (817548953*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem uA4B:rankKerD 2368 2484=9183229504/\localMoment 2368 2484=23585162956272:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4A:rankKerD 2368 2483=9180424608/\localMoment 2368 2483=23573769468720:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem rankOne76:rankKerD 2367 2483=9171739968/\localMoment 2367 2483=23545910283792:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4C:rankKerD 2390 2484=9375573260/\localMoment 2390 2484=24204225270120:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA39:rankKerD 2388 2483=9355137658/\localMoment 2388 2483=24135853435345:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA58:rankKerD 3475 2484=21839873770/\localMoment 3475 2484=71100156900135:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4T:rankKerD 3473 2483=21804994773/\localMoment 3473 2483=70949725275795:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4E:rankKerD 2403 2484=9490339314/\localMoment 2403 2484=24575379999507:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4D:rankKerD 2400 2483=9460900400/\localMoment 2400 2483=24477609636200:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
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
private def _cfg:UgZCore.Cfg :=
 ⟨2368,2484,1116,35,22,7267,17203,18499157703,226659616,817444625,817548953,5936200000000000000,true,66142831506,3,
  ⟨true,706,11383986334,104,168,427758,7260339103,18642228285,0,0⟩,⟨true,706,11383986334,104,168,427758,7260339103,33655370878,0,0⟩,
  18057346,88034075178,2556028134,92310307957061046,543124922678016768768,22806377770522361499,21749882013288,3175225563510,
  18040144,87905110768,2552943006,92175079131225952,542047068371925175408,22766804171452161387,21712141644948,3170116592370,
  9183229504,23585162956272,9180424608,23573769468720,9171739968,23545910283792,9375573260,24204225270120,9355137658,24135853435345,21967725520,71641618544925,21932716833,71490346976007,9490339314,24575379999507,9460900400,24477609636200⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uA4B,uA4A,rankOne76,uA4C,uA39,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),uA4E,uA4D⟩
private theorem _aw:_cfg.checkAW 10224654825 2484 10219411950 2483 11673551999 (-2232) (-2162) (-2188)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-4026709214537185496124) 14746730769754656 28377734068300182 14179365280027158 (-14181450689987424) (-8723331420728) (-2521896328468818)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-4027412366021727448364) 14746730102269328 28377987746292480 14179619600682816 (-14181171043230774) (-8493467933346) (-2521990787360040)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-4027775911705510077026) 14746635643378106 28378242528503232 14179874382893568 (-14180924251501542) (-8243708310978) (-2521801755427860)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-8053418424148486749682) 29493461521469168 56755468101885078 28358730542708310 (-28362901362626238) (-17446662830766) (-5043792653852508)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-8054824727117570654162) 29493460186498512 56755975457869674 28359239184019626 (-28362342069112938) (-16986935856002) (-5043981571634952)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-8055551818485135911486) 29493271268716068 56756485022291178 28359748748441130 (-28361848485654474) (-16487416611266) (-5043603507770592)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:273131852520<=1000000*t+1924341*n₀+961526*n₁-961668*n₃-592*E-171022*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I76->K76}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K76[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K76)(P:K76->K76[X])(Az:K76->Finset I76)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2324 7989 7989 = ![15869943,72079674008,0,75580926782695268,411646891731607423433,0,0,0]:=
by
 apply udB 1048575 2324 7989 2325 2832 0 2324 0 2325 0 0 (by decide) _ _ uAmE
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide+kernel
private theorem ulY:affineMoments 1048575 2324 7989 7990 = ![15872267,72098240444,0,75600395080624642,411802423963765192319,0,0,0]:=
by
 rw[show (7990:ℕ)=7989+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2324 7989 10314 = ![18572755,95765766970,2093327894,100417567523668630,630153907735219624970,20087093123976012519,19156566552116,2432970006950]:=
by
 apply udB 1048575 2324 7989 7990 1162 1 2324 2 2322 2 (-2) (by decide) _ _ ulY
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide+kernel
private theorem uAa0:affineMoments 1048575 2323 7985 2324 = ![2701650,4183955300,0,4387188836719850,7644676547984338625,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2323 7985 7986 = ![15857307,71994790722,0,75491920312336101,411006824385273873873,0,0,0]:=
by
 apply udB 1048575 2323 7985 2324 2831 0 2323 0 2324 0 0 (by decide) _ _ uAa0
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide+kernel
private theorem ulT:affineMoments 1048575 2323 7985 10308 = ![18555471,95630257668,2090627406,100275475886681403,628954830701883474030,20051315055462363687,19122445888560,2428786051650]:=
by
 apply udB 1048575 2323 7985 7986 1161 1 2322 2 2322 2 (-2) (by decide) _ _ ulS
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide+kernel
theorem ufa:affineMoments 1048575 2323 7985 10309 = ![18555471,95630257668,2090627406,100275475886681403,628954830701883474030,20051315055462363687,19122445888560,2428786051650]:=
by
 rw[show (10309:ℕ)=10308+1 by decide,momentsNext,ulT]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,625,10622674067,112,189,427737,6423151650,(if q=1 then 17043728565 else 30876965338),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
 uhe.allowance 2640 17285 18589708803 200456528 q (924112210*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem uA4B:rankKerD 2640 2324=11166593530/\localMoment 2640 2324=29734991242705:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4A:rankKerD 2640 2323=11163057324/\localMoment 2640 2323=29720629334781:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem rankOne76:rankKerD 2639 2323=11153488570/\localMoment 2639 2323=29688251172335:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4C:rankKerD 2641 2324=11176169889/\localMoment 2641 2324=29767407888115:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA39:rankKerD 2639 2323=11153488570/\localMoment 2639 2323=29688251172335:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA58:rankKerD 3757 2324=24761043147/\localMoment 3757 2324=83403731150563:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4T:rankKerD 3755 2323=24723442024/\localMoment 3755 2323=83235158812511:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4E:rankKerD 2862 2324=13406589847/\localMoment 2862 2324=37550596745403:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA4D:rankKerD 2859 2323=13370560680/\localMoment 2859 2323=37418792523615:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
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
private def _cfg:UgZCore.Cfg :=
 ⟨2640,2324,1047,206,1,7989,17285,18589708803,200456528,924014602,924112210,5936200000000000000,true,63629544239,3,
  ⟨true,625,10622674067,112,189,427737,6423151650,17043728565,0,0⟩,⟨true,625,10622674067,112,189,427737,6423151650,30876965338,0,0⟩,
  18572755,95765766970,2093327894,100417567523668630,630153907735219624970,20087093123976012519,19156566552116,2432970006950,
  18555471,95630257668,2090627406,100275475886681403,628954830701883474030,20051315055462363687,19122445888560,2428786051650,
  11166593530,29734991242705,11163057324,29720629334781,11153488570,29688251172335,11176169889,29767407888115,11153488570,29688251172335,23738745472,78895135047503,23702153399,78733344005371,13237487119,36944670771595,13201735168,36814399772255⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uA4B,uA4A,uA39,uA4C,uA39,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 10813953975 2324 10808711100 2323 12187361567 (-2094) (-1682) (-2092)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-4753067775511031508782) 17145430446507990 35357975665107320 17674703660090428 (-17597552782019098) 725049964504 (-2495266679699738)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-4753597781067356572264) 17145429759955563 35358183632098524 17674912335169428 (-17597212817588426) 933323624658 (-2495344032913760)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-4753897283085254402494) 17145352406741541 35358392860507788 17675121563578692 (-17597044755418234) 1142352197810 (-2495189226567660)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-9506135545878218083672) 34290860874460509 70715951291948918 35349407301052642 (-35195105544993436) 1450099928244 (-4990533356698988)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-9507195556990868210636) 34290859501355655 70716367225931326 35349824651210642 (-35194425616132092) 1866647248552 (-4990688063127032)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-9507794561026663871096) 34290704794927611 70716785682749854 35350243108029170 (-35194089491791708) 2284704394856 (-4990378450434832)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:277270316195<=1000000*t+2062239*n₀+1030870*n₁-1026443*n₃+42*E-145541*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I76->K76}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K76[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K76)(P:K76->K76[X])(Az:K76->Finset I76)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
theorem crossPassF76(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:287380571170<=1000000*t+2282276*n₀+1140995*n₁-1098913*n₃-99221*tau+95*E):
  F78.udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check F78.ugzAw;linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 ·apply UgZCore.aw2_of_check F78.ugzAw;linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check F78.ugzRm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check F78.ugzRm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check F78.ugzRm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check F78.ugzRm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check F78.ugzRm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check F78.ugzRm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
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
theorem crossPassF76(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (room0:16201532325+2796*tau<=affineWeight n₀ n₁ n₃ E)
  (room1:16196289450+2795*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874))
  (row:284308779306<=1000000*t+2228049*n₀+1113873*n₁-1112974*n₃-110522*tau+92*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check ugzAw;unfold affineWeight at room0 room1;linarith only[room0,room1,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check ugzAw;unfold affineWeight at room0 room1;linarith only[room0,room1,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check ugzRm10];unfold affineWeight at room0 room1;linarith only[room0,room1,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check ugzRm20];unfold affineWeight at room0 room1;linarith only[room0,room1,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check ugzRm11];unfold affineWeight at room0 room1;linarith only[room0,room1,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check ugzRm21];unfold affineWeight at room0 room1;linarith only[room0,room1,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check ugzRm12];unfold affineWeight at room0 room1;linarith only[room0,room1,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check ugzRm22];unfold affineWeight at room0 room1;linarith only[room0,room1,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
end ProximityPrize.SubmissionBinaryLower.uAC3
