import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQ4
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
private theorem uwF:affineMoments 1048575 2510 13719 2511 = ![3153816,5277385440,0,5533731799055280,10418633544671328420,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2510 13719 13719 = ![31291500,233600625060,0,244947737477836380,2262004442123222481600,0,0,0]:=udB_m uwF (by decide +kernel)
private theorem ulY:affineMoments 1048575 2510 13719 13720 = ![31294010,233635059750,0,244983844829754335,2262499798884184906245,0,0,0]:=udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2510 13719 16230 = ![34444060,279487712140,2637116440,293063784538514500,2963515497667451274100,41407005918785664220,39488840457600,3310240017240]:=udB_t ulY (by decide +kernel)
private theorem uvX:affineMoments 1048575 2509 13715 2510 = ![3151305,5271082830,0,5527123042925835,10402045566786421470,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2509 13715 13716 = ![31272762,233406405544,0,244744083786419542,2259622223758989599419,0,0,0]:=udB_m uvX (by decide +kernel)
private theorem ulT:affineMoments 1048575 2509 13715 16224 = ![34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410]:=udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2509 13715 16225 = ![34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1424,10886949401,149,96,428069,14657603626,(if q=1 then 25542455875 else 43757206857),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4593 23759 25346414065 391079986 q (386820022*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uqL:rankKerD 4593 2510=41133755091/\localMoment 4593 2510=163832390029918:=
 ubt.ubs' (by decide +kernel)
theorem uqK:rankKerD 4593 2509=41121034484/\localMoment 4593 2509=163765151234692:=
 ubt.ubs' (by decide +kernel)
theorem uqM:rankKerD 4924 2510=47999897945/\localMoment 4924 2510=201480698365725:=
 ubt.ubs' (by decide +kernel)
theorem uAHR:rankKerD 4592 2509=41101131012/\localMoment 4592 2509=163659292075833:=
 ubt.ubs' (by decide +kernel)
theorem uqJ:rankKerD 4922 2509=47941733187/\localMoment 4922 2509=201155176263573:=
 ubt.ubs' (by decide +kernel)
theorem uqQ:rankKerD 5712 2510=66559570143/\localMoment 5712 2510=313583537770277:=
 ubt.ubs' (by decide +kernel)
theorem uqP:rankKerD 5710 2509=66487091365/\localMoment 5710 2509=313129246744205:=
 ubt.ubs' (by decide +kernel)
theorem uqO:rankKerD 5447 2510=59970113268/\localMoment 5447 2510=272153336694772:=
 ubt.ubs' (by decide +kernel)
theorem uqN:rankKerD 5444 2509=59878407150/\localMoment 5444 2509=271596447913185:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQ4
namespace ProximityPrize.SubmissionBinaryLower.uAQ4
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
  ⟨4593, 2510, 1120, 854, 331, 13719, 23759, 25353075017, 395441227, 386714602, 386820022, 5936200000000000000, true, 137734786000, 2,
   ⟨true,1424,10889876968,149,96,428069,14820858935,25708638751,0,0⟩, ⟨true,1424,10889876968,149,96,428069,14820858935,44007944968,0,0⟩,
   34444060, 279487712140, 2637116440, 293063784538514500, 2963515497667451274100, 41407005918785664220, 39488840457600, 3310240017240,
   34420302, 279208883034, 2633966390, 292771411355711052, 2959662137796996558264, 41345116425173899195, 39429817973260, 3304968934410,
   41133755091, 163832390029918, 41121034484, 163765151234692, 41101131012, 163659292075833, 47999897945, 201480698365725, 47941733187, 201155176263573, 66585103811, 313747389487358, 66512606079, 313292918529390, 59970113268, 272153336694772, 59878407150, 271596447913185⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uAHR, uqM, uqJ, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), uqO, uqN⟩
private theorem _aw : _cfg.checkAW 17017323675 2510 17012080800 2509 18262954119 (-2240) (-532) (-1578) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3837336578444782042894) 13310554042085562 30783580809031056 15389866180780262 (-14613148874660724) 263508577586806 (-1218124482527760) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3837823047838483061232) 13310552768534388 30783839185281726 15390126029887860 (-14612103318582146) 262892404299772 (-1218221939284190) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3838172671060953300697) 13310455311777958 30784100261425726 15390387106031860 (-14612041312997946) 263076323119072 (-1218026909219480) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-7674673146967383851378) 26621108049750822 61567161538458262 30779732321763618 (-29226297711532940) 527017154491752 (-2436248961905470) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-7675646085754785888054) 26621105502648474 61567678290959602 30780252019978814 (-29224206599375784) 525784807917684 (-2436443875418330) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-7676345332199726366984) 26620910589135614 61568200443247602 30780774172266814 (-29224082588207384) 526152645556284 (-2436053815288910) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (width:0<=1242171020-1*t-2238*n₀-2238*n₁-530*n₃-1576*E-2510*tau)
  (row:1<=-288357729405868+1000000000*t+2312719386*n₀+1156215107*n₁-1097861693*n₃+19751674*E-91522917*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,width]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,width]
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
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.uAQ4
namespace ProximityPrize.SubmissionBinaryLower.Companion77x0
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
private theorem uwF:affineMoments 1048575 2974 8679 2975 = ![4426800,8776868800,0,9203200813525600,20530040214772232200,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2974 8679 8679 = ![21393348,107632462148,0,112860679383388748,672726289727377750148,0,0,0]:=udB_m uwF (by decide +kernel)
private theorem ulY:affineMoments 1048575 2974 8679 8680 = ![21396322,107658273494,0,112887744511099847,672961187970782378369,0,0,0]:=udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2974 8679 11654 = ![25818660,150425966740,4386221744,157732869688501660,1108929474384489133740,46757444999036420344,44591426251776,6523407735600]:=udB_t ulY (by decide +kernel)
private theorem uvX:affineMoments 1048575 2973 8675 2974 = ![4423825,8768021150,0,9193923393350675,20502449167172005250,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2973 8675 8676 = ![21378722,107521820152,0,112744662982656446,671802761807171158103,0,0,0]:=udB_m uvX (by decide +kernel)
private theorem ulT:affineMoments 1048575 2973 8675 11648 = ![25798086,150241602258,4381799406,157539549745275948,1107088031124575423640,46689626651680085687,44526749561500,6514639714450]:=udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2973 8675 11649 = ![25798086,150241602258,4381799406,157539549745275948,1107088031124575423640,46689626651680085687,44526749561500,6514639714450]:=udB_s ulT (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.Companion77x0
namespace ProximityPrize.SubmissionBinaryLower.Companion77x0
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
  ⟨2825,2974,1061,85,24,8679,20575,22102326205,257979931,613689863,613814771,5939999900000000000,true,94731192959,2,⟨true,938,10325090603,137,134,428031,9676086697,19999080148,0,0⟩,⟨true,938,10325090603,137,134,428031,9676086697,35161207680,0,0⟩,25818660,150425966740,4386221744,157732869688501660,1108929474384489133740,46757444999036420344,44591426251776,6523407735600,25798086,150241602258,4381799406,157539549745275948,1107088031124575423640,46689626651680085687,44526749561500,6514639714450,15632925675,47975495612475,15628933950,47956109134725,15616543500,47908629599850,15932106575,49125391401625,15902992768,49009082422872,32122498134,119641842049485,32077156930,119418801598565,16707655390,52135484724605,16664776728,51963719197707⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 12219044475 2974 12213801600 2973 12793737543 (-2122) (-1952) (-2074) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4303895757040045230184) 15831873518207616 30394583141667622 15186891073844272 (-15187740635534718) (-10145227000368) (-2713901238088786) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4304915788707291756802) 15831872563678434 30394928759387050 15187237608457000 (-15187309400219922) (-9836553159192) (-2714063364666808) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4305349913486607052963) 15831710437100412 30395275974832782 15187584823902732 (-15186990001280210) (-9497191785748) (-2713738947884258) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-8607791507067125063526) 31663747010617146 60789166233807390 30373782122941590 (-30375481246320996) (-20290453984170) (-5427802471755234) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-8609831570401618116762) 31663745101558782 60789857469246246 30374475192167046 (-30374618775691404) (-19673106301818) (-5428126724911278) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-8610699819960248709084) 31663420848402738 60790551900137710 30375169623058510 (-30373979977811980) (-18994383554930) (-5427477891346178) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (width:0<=574693067+(-1)*t+(-2122)*n₀+(-2122)*n₁+(-1952)*n₃+(-2074)*E+(-2973)*tau)
  (row:0<=-271944710791474+1000000000*t+1919898428*n₀+959314212*n₁+(-959276640)*n₃+(-599884)*E+(-171411608)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,width]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,width]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x0
namespace ProximityPrize.SubmissionBinaryLower.Companion77x1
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
private theorem uwF:affineMoments 1048575 2964 8457 2965 = ![4397095,8688659720,0,9110707021569140,20255379385703590505,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2964 8457 8457 = ![20678129,101661505750,0,106599684923053574,619876469057826834665,0,0,0]:=udB_m uwF (by decide +kernel)
private theorem ulY:affineMoments 1048575 2964 8457 8458 = ![20681093,101686572298,0,106625969074231508,620098754124338622503,0,0,0]:=udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2964 8457 11422 = ![25073741,143177328488,4342132054,150132130066287816,1033284260735780873098,45253903101622053839,43157535468268,6436124687590]:=udB_t ulY (by decide +kernel)
private theorem uvX:affineMoments 1048575 2963 8453 2964 = ![4394130,8679871460,0,9101491876233770,20228065694929553825,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2963 8453 8454 = ![20663745,101554970060,0,106487974291360865,619007760694409216915,0,0,0]:=udB_m uvX (by decide +kernel)
private theorem ulT:affineMoments 1048575 2963 8453 11416 = ![25053429,142998708318,4337739406,149944833464154087,1031536246001509827168,45187654719479504687,43094356015048,6427444816130]:=udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2963 8453 11417 = ![25053429,142998708318,4337739406,149944833464154087,1031536246001509827168,45187654719479504687,43094356015048,6427444816130]:=udB_s ulT (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.Companion77x1
namespace ProximityPrize.SubmissionBinaryLower.Companion77x1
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
  ⟨2749,2964,1045,81,25,8457,20313,21830890267,257730519,614284419,614408907,5939999900000000000,true,90925248315,2,⟨true,937,10198343023,137,134,428031,9666748540,19862994411,0,0⟩,⟨true,937,10198343023,137,134,428031,9666748540,34893704767,0,0⟩,25073741,143177328488,4342132054,150132130066287816,1033284260735780873098,45253903101622053839,43157535468268,6436124687590,25053429,142998708318,4337739406,149944833464154087,1031536246001509827168,45187654719479504687,43094356015048,6427444816130,14669694875,44277890435625,14665915000,44259762155125,14653989838,44214920494615,14969752300,45409771107000,14941772538,45299986967697,30352159345,111162871006055,30308429548,110951565401437,15654920420,48018968728590,15613758468,47857195031877⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 11975775075 2964 11970532200 2963 12502164199 (-2090) (-1928) (-2040) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4175558239361183125632) 15389787978300717 29266070754644544 14615278112065104 (-14638785140303960) (-24729413812060) (-2698293738187970) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4176570140931091287004) 15389787051323844 29266408986509886 14615617226392434 (-14638366878601824) (-24428872060580) (-2698454234545992) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4176992364256934504786) 15389626554965822 29266748669979726 14615956909862274 (-14638053524664096) (-24097314989540) (-2698133079301972) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-8351116471925100750124) 30779575931548005 58532141461646304 29230556200337748 (-29277570256777094) (-49458827583830) (-5396587471983292) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-8353140275064917072868) 30779574077594259 58532817925376988 29231234428992408 (-29276733733372822) (-48857744080870) (-5396908464699336) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-8353984721716603508432) 30779253084878215 58533497292316668 29231913795932088 (-29276107025497366) (-48194629938790) (-5396266154211296) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (width:0<=526389123+(-1)*t+(-2090)*n₀+(-2090)*n₁+(-1928)*n₃+(-2040)*E+(-2963)*tau)
  (row:0<=-271416096616672+1000000000*t+1901719224*n₀+949727848*n₁+(-951163660)*n₃+(-1565815)*E+(-175321543)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,width]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,width]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x1
