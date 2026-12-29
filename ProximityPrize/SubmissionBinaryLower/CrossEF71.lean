import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
import ProximityPrize.SubmissionBinaryLower.CrossFour73
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioCost6407
set_option Elab.async false
set_option linter.all false
section
/-! An independent interpolation plan for the companion projection, case EF.
At each regular site we keep the exact mixed-height width for every ordinate. -/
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2664 8133 8133 = ![18121931,84962513858,0,89089545411167526,496519648324319396538,0,0,0]:=by
 apply udB 1048575 2664 8133 2665 2734 0 2664 0 2665 0 0 (by decide) _ _ uAmE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2664 8133 8134 = ![18124595,84984180170,0,89112264160725810,496704419914476920310,0,0,0]:=by
 rw[show (8134:ℕ)=8133+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2664 8133 10798 = ![21673043,116996503358,3152795604,122679579645538818,800998963660425682488,31291566907964568114,29841998146872,4200311499540]:=by
 apply udB 1048575 2664 8133 8134 1332 1 2664 2 2662 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAa0:affineMoments 1048575 2663 8129 2664 = ![3549780,6302042760,0,6608161336045620,13199802268751125950,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2663 8129 8130 = ![18108471,84868020108,0,88990461652466643,495784314117419448030,0,0,0]:=by
 apply udB 1048575 2663 8129 2664 2733 0 2663 0 2664 0 0 (by decide) _ _ uAa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2663 8129 10792 = ![21654255,116840945400,3149247156,122516465495577015,799558687844509650780,31241488486445988762,29794239587904,4194009456780]:=by
 apply udB 1048575 2663 8129 8130 1331 1 2662 2 2662 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2663 8129 10793 = ![21654255,116840945400,3149247156,122516465495577015,799558687844509650780,31241488486445988762,29794239587904,4194009456780]:=by
 rw[show (10793:ℕ)=10792+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,830,10697208384,121,147,428098,8529023564,(if q=1 then 19224134796 else 34184844960),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 2679 18789 20224402305 217148206 q (695930985*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4B:rankKerD 2679 2664=12771524700∧localMoment 2679 2664=36260591009890:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4A:rankKerD 2679 2663=12767934720∧localMoment 2679 2663=36244618205330:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4C:rankKerD 2680 2664=12782256640∧localMoment 2680 2664=36298855287550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA39:rankKerD 2678 2663=12757210803∧localMoment 2678 2663=36206396831840:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA58:rankKerD 3854 2664=29057098725∧localMoment 3854 2664=103796311732940:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4T:rankKerD 3852 2663=29015000538∧localMoment 3852 2663=103596818661762:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4E:rankKerD 2716 2664=13172155594∧localMoment 2716 2664=37695475347010:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4D:rankKerD 2713 2663=13135717463∧localMoment 2713 2663=37561197163690:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
  ⟨2679, 2664, 1175, 37, 1, 8133, 18789, 20224402305, 217148206, 695819097, 695930985, 5936200000000000000, true, 83187034300, 3,
   ⟨true,830,10697208384,121,147,428098,8529023564,19224134796,0,0⟩, ⟨true,830,10697208384,121,147,428098,8529023564,34184844960,0,0⟩,
   21673043, 116996503358, 3152795604, 122679579645538818, 800998963660425682488, 31291566907964568114, 29841998146872, 4200311499540,
   21654255, 116840945400, 3149247156, 122516465495577015, 799558687844509650780, 31241488486445988762, 29794239587904, 4194009456780,
   12771524700, 36260591009890, 12767934720, 36244618205330, 12757210803, 36206396831840, 12782256640, 36298855287550, 12757210803, 36206396831840, 29057098725, 103796311732940, 29015000538, 103596818661762, 13172155594, 37695475347010, 13135717463, 37561197163690⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inr (by decide +kernel)), by decide +kernel, uA4B, uA4A, uA39, uA4C, uA39, uA58, uA4T, uA4E, uA4D⟩
private theorem _aw : _cfg.checkAW 11321464275 2664 11316221400 2663 12841108759 (-2350) (-2276) (-2348) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4113628838288509235858) 15067327232745315 29840085410686766 14916349452739184 (-14905021113394706) 176644615966 (-2469045874336716) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4114451910152488185392) 15067326431537880 29840392546872248 14916657382494524 (-14904681903782016) 484047312596 (-2469162396481488) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4114895861610824525084) 15067209909393108 29840701084425848 14916965920048124 (-14904383081879040) 792322281044 (-2468929220899368) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-8227257670665232739760) 30134654443836375 59680170778488518 29832698884041188 (-29810042205368436) 353289231716 (-4938091745124984) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-8228903814393190638828) 30134652841421505 59680785050859482 29833314743551868 (-29809363786143056) 968094624976 (-4938324789414528) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-8229791717309863318212) 30134419797131961 59681402125966682 29833931818659068 (-29808766142337104) 1584644561872 (-4937858438250288) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:273291*1000000≤1000000*t+1978040*n₀+988800*n₁-987960*n₃-163660*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem cross_pass_tight76 (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:273102710215≤1000000*t+1980449*n₀+989979*n₁-989228*n₃+11*E-163876*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

end ProximityPrize.SubmissionBinaryLower.B71EF
end
/-! An independent interpolation plan for the inactive eighth companion projection.
At each regular site we keep the exact mixed-height width for every ordinate. -/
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2484 7267 7267 = ![14969734,63040370640,0,66102539333183964,329866690317779652375,0,0,0]:=
by
 apply udB 1048575 2484 7267 2485 2391 0 2484 0 2485 0 0 (by decide) _ _ uAmE
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide +kernel
private theorem ulY:affineMoments 1048575 2484 7267 7268 = ![14972218,63058421868,0,66121467396500178,330004240553898579513,0,0,0]:=
by
 rw[show (7268:ℕ)=7267+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2484 7267 9752 = ![18057346,88034075178,2556028134,92310307957061046,543124922678016768768,22806377770522361499,21749882013288,3175225563510]:=
by
 apply udB 1048575 2484 7267 7268 1242 1 2484 2 2482 2 (-2) (by decide) _ _ ulY
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide +kernel
private theorem uAa0:affineMoments 1048575 2483 7263 2484 = ![3086370,5108971140,0,5357136858639930,9977667399216869625,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2483 7263 7264 = ![14957500,62962924390,0,66021331152717970,329325592632569540755,0,0,0]:=
by
 apply udB 1048575 2483 7263 2484 2390 0 2483 0 2484 0 0 (by decide) _ _ uAa0
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide +kernel
private theorem ulT:affineMoments 1048575 2483 7263 9746 = ![18040144,87905110768,2552943006,92175079131225952,542047068371925175408,22766804171452161387,21712141644948,3170116592370]:=
by
 apply udB 1048575 2483 7263 7264 1241 1 2482 2 2482 2 (-2) (by decide) _ _ ulS
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide +kernel
theorem ufa:affineMoments 1048575 2483 7263 9747 = ![18040144,87905110768,2552943006,92175079131225952,542047068371925175408,22766804171452161387,21712141644948,3170116592370]:=
by
 rw[show (9747:ℕ)=9746+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,820,10951017055,108,147,428098,8420504378,(if q=1 then 19369424281 else 34529680197),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
 uhe.allowance 2368 17203 18479887955 214379332 q (697904087*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4B:rankKerD 2368 2484=9183229504∧localMoment 2368 2484=23585162956272:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4A:rankKerD 2368 2483=9180424608∧localMoment 2368 2483=23573769468720:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem rankOne76:rankKerD 2367 2483=9171739968∧localMoment 2367 2483=23545910283792:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4C:rankKerD 2390 2484=9375573260∧localMoment 2390 2484=24204225270120:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA39:rankKerD 2388 2483=9355137658∧localMoment 2388 2483=24135853435345:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA58:rankKerD 3475 2484=21839873770∧localMoment 3475 2484=71100156900135:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4T:rankKerD 3473 2483=21804994773∧localMoment 3473 2483=70949725275795:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4E:rankKerD 2403 2484=9490339314∧localMoment 2403 2484=24575379999507:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4D:rankKerD 2400 2483=9460900400∧localMoment 2400 2483=24477609636200:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
  ⟨2368, 2484, 1107, 35, 22, 7267, 17203, 18479887955, 214379332, 697799759, 697904087, 5936200000000000000, true, 65745620766, 3,
   ⟨true,820,10951017055,108,147,428098,8420504378,19369424281,0,0⟩, ⟨true,820,10951017055,108,147,428098,8420504378,34529680197,0,0⟩,
   18057346, 88034075178, 2556028134, 92310307957061046, 543124922678016768768, 22806377770522361499, 21749882013288, 3175225563510,
   18040144, 87905110768, 2552943006, 92175079131225952, 542047068371925175408, 22766804171452161387, 21712141644948, 3170116592370,
   9183229504, 23585162956272, 9180424608, 23573769468720, 9171739968, 23545910283792, 9375573260, 24204225270120, 9355137658, 24135853435345, 21839873770, 71100156900135, 21804994773, 70949725275795, 9490339314, 24575379999507, 9460900400, 24477609636200⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inr (by decide +kernel)), by decide +kernel, uA4B, uA4A, rankOne76, uA4C, uA39, uA58, uA4T, uA4E, uA4D⟩
private theorem _aw : _cfg.checkAW 10224654825 2484 10219411950 2483 11637314047 (-2214) (-2144) (-2170) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3419217477661212945840) 12588320158253952 24224228201842602 12104004591686058 (-12105778696087068) (-7444452639092) (-2152776602315970) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3419915309761554675360) 12588319490768624 24224479824209916 12104256856716732 (-12105501104955402) (-7216644776694) (-2152871061207192) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3420274718892683323350) 12588225031877402 24224732551725420 12104509584232236 (-12105256367921418) (-6968939849574) (-2152682029275012) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-6838434950422530155482) 25176640298467760 48448456368969918 24208009166026110 (-24211557374825526) (-14888905267494) (-4305553201546812) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-6839830614623213614522) 25176638963497104 48448959613704546 24208513696087458 (-24211002192562194) (-14433289542698) (-4305742119329256) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-6840549432885470910502) 25176450045714660 48449465068735554 24209019151118466 (-24210512718494226) (-13937879688458) (-4305364055464896) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:271704287956≤1000000*t+1924341*n₀+961526*n₁-961668*n₃-592*E-171022*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I76→K76} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K76[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K76) (P:K76→K76[X]) (Az:K76→Finset I76)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

end ProximityPrize.SubmissionBinaryLower.B76Eighth

/-! An independent interpolation plan for the root companion projection.
At each regular site we keep the exact mixed-height width for every ordinate. -/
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2324 7989 7989 = ![15869943,72079674008,0,75580926782695268,411646891731607423433,0,0,0]:=
by
 apply udB 1048575 2324 7989 2325 2832 0 2324 0 2325 0 0 (by decide) _ _ uAmE
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide +kernel
private theorem ulY:affineMoments 1048575 2324 7989 7990 = ![15872267,72098240444,0,75600395080624642,411802423963765192319,0,0,0]:=
by
 rw[show (7990:ℕ)=7989+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2324 7989 10314 = ![18572755,95765766970,2093327894,100417567523668630,630153907735219624970,20087093123976012519,19156566552116,2432970006950]:=
by
 apply udB 1048575 2324 7989 7990 1162 1 2324 2 2322 2 (-2) (by decide) _ _ ulY
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide +kernel
private theorem uAa0:affineMoments 1048575 2323 7985 2324 = ![2701650,4183955300,0,4387188836719850,7644676547984338625,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2323 7985 7986 = ![15857307,71994790722,0,75491920312336101,411006824385273873873,0,0,0]:=
by
 apply udB 1048575 2323 7985 2324 2831 0 2323 0 2324 0 0 (by decide) _ _ uAa0
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide +kernel
private theorem ulT:affineMoments 1048575 2323 7985 10308 = ![18555471,95630257668,2090627406,100275475886681403,628954830701883474030,20051315055462363687,19122445888560,2428786051650]:=
by
 apply udB 1048575 2323 7985 7986 1161 1 2322 2 2322 2 (-2) (by decide) _ _ ulS
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide +kernel
theorem ufa:affineMoments 1048575 2323 7985 10309 = ![18555471,95630257668,2090627406,100275475886681403,628954830701883474030,20051315055462363687,19122445888560,2428786051650]:=
by
 rw[show (10309:ℕ)=10308+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,725,10613386679,112,165,428080,7446036698,(if q=1 then 18057326225 else 32392718103),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
 uhe.allowance 2640 17285 18573641095 189506206 q (789097608*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4B:rankKerD 2640 2324=11166593530∧localMoment 2640 2324=29734991242705:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4A:rankKerD 2640 2323=11163057324∧localMoment 2640 2323=29720629334781:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem rankOne76:rankKerD 2639 2323=11153488570∧localMoment 2639 2323=29688251172335:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4C:rankKerD 2641 2324=11176169889∧localMoment 2641 2324=29767407888115:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA39:rankKerD 2639 2323=11153488570∧localMoment 2639 2323=29688251172335:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA58:rankKerD 3757 2324=24761043147∧localMoment 3757 2324=83403731150563:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4T:rankKerD 3755 2323=24723442024∧localMoment 3755 2323=83235158812511:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4E:rankKerD 2862 2324=13406589847∧localMoment 2862 2324=37550596745403:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4D:rankKerD 2859 2323=13370560680∧localMoment 2859 2323=37418792523615:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
  ⟨2640, 2324, 1117, 222, 1, 7989, 17285, 18573641095, 189506206, 789000000, 789097608, 5936200000000000000, true, 66812843414, 3,
   ⟨true,725,10613386679,112,165,428080,7446036698,18057326225,0,0⟩, ⟨true,725,10613386679,112,165,428080,7446036698,32392718103,0,0⟩,
   18572755, 95765766970, 2093327894, 100417567523668630, 630153907735219624970, 20087093123976012519, 19156566552116, 2432970006950,
   18555471, 95630257668, 2090627406, 100275475886681403, 628954830701883474030, 20051315055462363687, 19122445888560, 2428786051650,
   11166593530, 29734991242705, 11163057324, 29720629334781, 11153488570, 29688251172335, 11176169889, 29767407888115, 11153488570, 29688251172335, 24761043147, 83403731150563, 24723442024, 83235158812511, 13406589847, 37550596745403, 13370560680, 37418792523615⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inr (by decide +kernel)), by decide +kernel, uA4B, uA4A, uA39, uA4C, uA39, uA58, uA4T, uA4E, uA4D⟩
private theorem _aw : _cfg.checkAW 10813953975 2324 10808711100 2323 12482647167 (-2234) (-1790) (-2232) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4035606428711704073638) 14640170914520448 30191545372492516 15092116393367440 (-15027291562209610) 622832266416 (-2130661367173962) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4036164629546510342080) 14640170227968021 30191767335442270 15092339064404990 (-15026928125230612) 845101885120 (-2130738720387984) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4036493635927524965910) 14640092874753999 30191990552379374 15092562281342094 (-15026749271910372) 1068118986112 (-2130583914041884) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-8071212852308675000264) 29280341810485425 60383090706719310 30184232767606666 (-30054583105373116) 1245664532068 (-4261322731647436) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-8072329253978287537148) 29280340437380571 60383534632618818 30184678109681766 (-30053856231415120) 1690203769476 (-4261477438075480) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-8072987266740316784808) 29280185730952527 60383981066493026 30185124543555974 (-30053498524774640) 2136237971460 (-4261167825383280) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:275715029302≤1000000*t+2062239*n₀+1030870*n₁-1026443*n₃+42*E-145541*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I76→K76} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K76[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K76) (P:K76→K76[X]) (Az:K76→Finset I76)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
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
theorem crossPassF76 (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:285456547041≤1000000*t+2282276*n₀+1140995*n₁-1098913*n₃-99221*tau+95*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check ugzAw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check ugzAw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check ugzRm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check ugzRm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check ugzRm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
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
theorem crossPassF76 (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (room0:16201532325+2796*tau≤affineWeight n₀ n₁ n₃ E)
  (room1:16196289450+2795*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874))
  (row:282527535787≤1000000*t+2228049*n₀+1113873*n₁-1112974*n₃-110522*tau+92*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check ugzAw; unfold affineWeight at room0; linarith only [room0]
 · apply UgZCore.aw2_of_check ugzAw; unfold affineWeight at room1; linarith only [room1]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check ugzRm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check ugzRm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check ugzRm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
end ProximityPrize.SubmissionBinaryLower.uAC3
