import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQP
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
private theorem uDcL:affineMoments 1048575 2640 19155 2641 = ![3488761,6140219360,0,6438477445302320,12749794961059919180,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2640 19155 19155 = ![47093978,481328075746,0,504708526407265070,6481757077992956463440,0,0,0]:=udB_m uDcL (by decide +kernel)
private theorem ulY:affineMoments 1048575 2640 19155 19156 = ![47096618,481378644946,0,504761552002671590,6482772783272968354040,0,0,0]:=udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2640 19155 21796 = ![50581418,551198354906,3068365960,577972748240730150,7951010552386333449820,65877305173353378980,62825559686560,4051009722760]:=udB_t ulY (by decide +kernel)
private theorem uBe6:affineMoments 1048575 2639 19151 2640 = ![3486120,6133247120,0,6431166532230440,12730494150550155980,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2639 19151 19152 = ![47069544,480996447440,0,504360789310340264,6476261247141276541580,0,0,0]:=udB_m uBe6 (by decide +kernel)
private theorem ulT:affineMoments 1048575 2639 19151 21790 = ![50551704,550748174760,3064881160,577500700658629104,7942751714563724583000,65788025191368466580,62740415570800,4044876475640]:=udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2639 19151 21791 = ![50551704,550748174760,3064881160,577500700658629104,7942751714563724583000,65788025191368466580,62740415570800,4044876475640]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,785,11222498616,184,163,428002,8075027696,(if q=1 then 19295429160 else 34554454588),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 6697 29715 32264717951 215197006 q (702166315*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA6y:rankKerD 6697 2640=98163682013/\localMoment 6697 2640=530778033454612:=
 ubt.ubs' (by decide +kernel)
theorem uA6x:rankKerD 6697 2639=98133022107/\localMoment 6697 2639=530574713191668:=
 ubt.ubs' (by decide +kernel)
theorem uA6z:rankKerD 6698 2640=98195568031/\localMoment 6698 2640=531014924148918:=
 ubt.ubs' (by decide +kernel)
theorem uA6w:rankKerD 6696 2639=98101152124/\localMoment 6696 2639=530337982919940:=
 ubt.ubs' (by decide +kernel)
theorem uA7r:rankKerD 7763 2640=135151910446/\localMoment 7763 2640=825587540249948:=
 ubt.ubs' (by decide +kernel)
theorem uA7q:rankKerD 7761 2639=135033659839/\localMoment 7761 2639=824636457307780:=
 ubt.ubs' (by decide +kernel)
theorem uA7z:rankKerD 8239 2640=153606335960/\localMoment 8239 2640=986557268479860:=
 ubt.ubs' (by decide +kernel)
theorem uA7y:rankKerD 8236 2639=153436699314/\localMoment 8236 2639=985106682860880:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQP
namespace ProximityPrize.SubmissionBinaryLower.uAQP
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
  ⟨6697,2640,1066,1542,1,19155,29715,32272566739,217395087,727489504,727600384,5936200000000000000,false,0,3,⟨true,785,11225234032,184,163,428002,8157321851,19380458731,0,0⟩,⟨true,785,11225234032,184,163,428002,8157321851,34683366667,0,0⟩,50581418,551198354906,3068365960,577972748240730150,7951010552386333449820,65877305173353378980,62825559686560,4051009722760,50551704,550748174760,3064881160,577500700658629104,7942751714563724583000,65788025191368466580,62740415570800,4044876475640,98163682013,530778033454612,98133022107,530574713191668,98101152124,530337982919940,98195568031,531014924148918,98101152124,530337982919940,135151910446,825587540249948,135033659839,824636457307780,153606335960,986557268479860,153436699314,985106682860880⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, uA6y, uA6x, uA6w, uA6z, uA6w, uA7r, uA7q, uA7z, uA7y⟩
private theorem _aw : _cfg.checkAW 22853692125 2640 22848449250 2639 24250583623 (-2132) 952 (-2130) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-11062545457623391343402) 36775283118933240 92732132602349374 46362450067535830 (-42809108530790728) 4984023138970 (-2535085607314040) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-11062723440333439611474) 36775281248520192 92732403070252806 46362722893818004 (-42807162181160582) 5256330567776 (-2535199007916960) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-11063141438010308704234) 36775167847917272 92732677965216006 46362997788781204 (-42807284929755782) 5530967655776 (-2534972077773520) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-22125090900042488102918) 73550566187314776 185464265077229374 92724900071342252 (-85618217002735326) 9968046271704 (-5070171211143280) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-22125446865462584639062) 73550562446488680 185464806013036238 92725445723906600 (-85614324303475034) 10512661129316 (-5070398012349120) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-22126282860816322824582) 73550335645282840 185465355802962638 92725995513833000 (-85614569800665434) 11061935305316 (-5069944152062240) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295232*1000000)
  (row:301308*1000000<=1000000*t+2521551*n₀+1260696*n₁-1162101*n₃-67279*tau+146*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
