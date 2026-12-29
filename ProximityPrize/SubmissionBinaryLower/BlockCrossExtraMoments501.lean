import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uAYX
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem u8s:affineMoments 1048575 2800 14159 2801 = ![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 uel' (by decide +kernel)
private theorem uDbh:affineMoments 1048575 2800 14159 14159 = ![35732280,277041783920,0,290499040387966400,2772845672961814491500,0,0,0]:=udB_m u8s (by decide +kernel)
private theorem uDbi:affineMoments 1048575 2800 14159 14160 = ![35735080,277081429120,0,290540611349637800,2773434276208119844100,0,0,0]:=udB_s uDbh (by decide +kernel)
theorem ufc:affineMoments 1048575 2800 14159 16960 = ![39655080,336245335320,3660626200,352578396975969000,3711550539650346018000,59723256759002713100,56956597712000,5125791346200]:=udB_t uDbi (by decide +kernel)
private theorem u6V:affineMoments 1048575 2799 14155 2800 = ![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 uel' (by decide +kernel)
private theorem uBeS:affineMoments 1048575 2799 14155 14156 = ![35712522,276826571994,0,290273374586213472,2770096300251352541994,0,0,0]:=udB_m u6V (by decide +kernel)
private theorem uBec:affineMoments 1048575 2799 14155 16954 = ![39629722,335931244194,3656706200,352249048928833272,3707004017894650574094,59642047323514763100,56879150274800,5118474013800]:=udB_t uBeS (by decide +kernel)
theorem ufa:affineMoments 1048575 2799 14155 16955 = ![39629722,335931244194,3656706200,352249048928833272,3707004017894650574094,59642047323514763100,56879150274800,5118474013800]:=udB_s uBec (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,832,11214816073,156,152,428013,8561796425,(if q=1 then 19774515346 else 35269233195),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4800 25359 27336269603 228205006 q (662258333*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA41:rankKerD 4800 2800=49372908600/\localMoment 4800 2800=209053314765300:=
 ubt.ubs' (by decide +kernel)
theorem uA40:rankKerD 4800 2799=49359385200/\localMoment 4800 2799=208975918580900:=
 ubt.ubs' (by decide +kernel)
theorem uA44:rankKerD 4801 2800=49395877601/\localMoment 4801 2800=209182392611500:=
 ubt.ubs' (by decide +kernel)
theorem uA4y:rankKerD 4799 2799=49336428600/\localMoment 4799 2799=208846940577500:=
 ubt.ubs' (by decide +kernel)
theorem uA6B:rankKerD 6080 2800=83357984440/\localMoment 6080 2800=422201982071540:=
 ubt.ubs' (by decide +kernel)
theorem uA6A:rankKerD 6078 2799=83273876319/\localMoment 6078 2799=421634651734742:=
 ubt.ubs' (by decide +kernel)
theorem uA56:rankKerD 6000 2800=80965069200/\localMoment 6000 2800=405854754204900:=
 ubt.ubs' (by decide +kernel)
theorem uA54:rankKerD 5997 2799=80852935197/\localMoment 5997 2799=405102681206708:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4800, 2800, 1280, 1200, 1, 14159, 25359, 27343963603, 230535887, 662140733, 662258333, 5936200000000000000, false, 0, 3,
   ⟨true,832,11218042460,156,152,428013,8649060247,19865005555,0,0⟩, ⟨true,832,11218042460,156,152,428013,8649060247,35406581716,0,0⟩,
   39655080, 336245335320, 3660626200, 352578396975969000, 3711550539650346018000, 59723256759002713100, 56956597712000, 5125791346200,
   39629722, 335931244194, 3656706200, 352249048928833272, 3707004017894650574094, 59642047323514763100, 56879150274800, 5118474013800,
   49372908600, 209053314765300, 49359385200, 208975918580900, 49336428600, 208846940577500, 49395877601, 209182392611500, 49336428600, 208846940577500, 83357984440, 422201982071540, 83273876319, 421634651734742, 80965069200, 405854754204900, 80852935197, 405102681206708⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, uA41, uA40, uA4y, uA44, uA4y, uA6B, uA6A, uA56, uA54⟩
private theorem _aw : _cfg.checkAW 17782783425 2800 17777540550 2799 19545413119 (-2560) (-160) (-2558) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7518531303482480447438) 26240117083903144 60794459205445622 30393717442729622 (-29495623381017568) 2715033395730 (-2595532513373800) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7519217111744064215256) 26240115617603430 60794827398584588 30394087334656988 (-29494066591264780) 3084342555484 (-2595667811503200) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7519756580259516631456) 26239980319474030 60795198700984588 30394458637056988 (-29494043384864780) 3455354875484 (-2595397070204400) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-15037062595611688044150) 52480234128176566 121588918319076042 60787434839557242 (-58991246717488332) 5430066787948 (-5191065022827600) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-15038434212134855579786) 52480231195577138 121589654705353974 60788174623411974 (-58988133137982756) 6168685107456 (-5191335619086400) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-15039513149165760412186) 52479960599318338 121590397310153974 60788917228211974 (-58988086725182756) 6910709747456 (-5190794136488800) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:286577*1000000<=1000000*t+2316888*n₀+1158323*n₁-1124016*n₃-98910*tau+129*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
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
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAYX
namespace ProximityPrize.SubmissionBinaryLower.uAC1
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uDcZ:affineMoments 1048575 3140 20857 3141 = ![4934511,10329576360,0,10831330366898820,25510490846638445805,0,0,0]:=
 uel' (by decide +kernel)
private theorem uDb8:affineMoments 1048575 3140 20857 20857 = ![60571609,677891301142,0,710819778593847670,9950179750211925103645,0,0,0]:=udB_m uDcZ (by decide +kernel)
private theorem uDb9:affineMoments 1048575 3140 20857 20858 = ![60574749,677956792122,0,710888450793272940,9951612046275337960035,0,0,0]:=udB_s uDb8 (by decide +kernel)
theorem ufc:affineMoments 1048575 3140 20857 23998 = ![65504549,785939952432,5162321710,824116882795616000,12434617971525754095810,121400518977546933355,115776678953980,8106135048510]:=udB_t uDb9 (by decide +kernel)
private theorem uBfL:affineMoments 1048575 3139 20853 3140 = ![4931370,10319713620,0,10820988549234690,25478017539173077605,0,0,0]:=
 uel' (by decide +kernel)
private theorem uBeq:affineMoments 1048575 3139 20853 20854 = ![60544473,677482308188,0,710390918877511193,9942724135484437145583,0,0,0]:=udB_m uBfL (by decide +kernel)
private theorem uBez:affineMoments 1048575 3139 20853 23992 = ![65471133,785375341078,5157391910,823524845530285783,12423166158964337511808,121260250989591840955,115642908834120,8095815334890]:=udB_t uBeq (by decide +kernel)
theorem ufa:affineMoments 1048575 3139 20853 23993 = ![65471133,785375341078,5157391910,823524845530285783,12423166158964337511808,121260250989591840955,115642908834120,8095815334890]:=udB_s uBez (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,933,11110227338,208,144,428021,9596514942,(if q=1 then 20704645128 else 36612150231),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 7200 33417 36108417043 255847006 q (590818351*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA7V:rankKerD 7200 3140=132480124410/\localMoment 7200 3140=785540294457045:=
 ubt.ubs' (by decide +kernel)
theorem uA7U:rankKerD 7200 3139=132445956980/\localMoment 7200 3139=785286284925265:=
 ubt.ubs' (by decide +kernel)
theorem uA7X:rankKerD 7201 3140=132520422521/\localMoment 7201 3140=785865951651615:=
 ubt.ubs' (by decide +kernel)
theorem uA7T:rankKerD 7199 3139=132405676410/\localMoment 7199 3139=784960821845835:=
 ubt.ubs' (by decide +kernel)
theorem uA8F:rankKerD 8640 3140=197017022730/\localMoment 8640 3140=1354448012902965:=
 ubt.ubs' (by decide +kernel)
theorem uA8E:rankKerD 8638 3139=196865927479/\localMoment 8638 3139=1353075606610967:=
 ubt.ubs' (by decide +kernel)
theorem uA8J:rankKerD 9000 3140=215186291310/\localMoment 9000 3140=1530375271154445:=
 ubt.ubs' (by decide +kernel)
theorem uA8I:rankKerD 8997 3139=214973884607/\localMoment 8997 3139=1528358784735943:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAC1
end
