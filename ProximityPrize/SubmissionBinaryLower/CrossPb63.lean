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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2640 19155 19155 = ![47093978,481328075746,0,504708526407265070,6481757077992956463440,0,0,0]:=by
 apply udB 1048575 2640 19155 2641 8257 0 2640 0 2641 0 0 (by decide) _ _ uDcL
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2640 19155 19156 = ![47096618,481378644946,0,504761552002671590,6482772783272968354040,0,0,0]:=by
 rw[show (19156:ℕ)=19155+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2640 19155 21796 = ![50581418,551198354906,3068365960,577972748240730150,7951010552386333449820,65877305173353378980,62825559686560,4051009722760]:=by
 apply udB 1048575 2640 19155 19156 1320 1 2640 2 2638 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBe6:affineMoments 1048575 2639 19151 2640 = ![3486120,6133247120,0,6431166532230440,12730494150550155980,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2639 19151 19152 = ![47069544,480996447440,0,504360789310340264,6476261247141276541580,0,0,0]:=by
 apply udB 1048575 2639 19151 2640 8256 0 2639 0 2640 0 0 (by decide) _ _ uBe6
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2639 19151 21790 = ![50551704,550748174760,3064881160,577500700658629104,7942751714563724583000,65788025191368466580,62740415570800,4044876475640]:=by
 apply udB 1048575 2639 19151 19152 1319 1 2638 2 2638 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2639 19151 21791 = ![50551704,550748174760,3064881160,577500700658629104,7942751714563724583000,65788025191368466580,62740415570800,4044876475640]:=by
 rw[show (21791:ℕ)=21790+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,679,10811202855,191,185,427820,6982430176,(if q=1 then 17791535879 else 32092966786),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 6697 29715 32264717951 217994568 q (702166315*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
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
  ⟨6686,2640,912,1572,1,19155,29715,32261623219,224985687,823580401,823691281,5936200000000000000,true,177700405784,3,⟨true,701,10810148789,191,180,427825,7205763718,18013815355,0,0⟩,⟨true,701,10810148789,191,180,427825,7205763718,32425858961,0,0⟩,50581418,551198354906,3068365960,577972748240730150,7951010552386333449820,65877305173353378980,62825559686560,4051009722760,50551704,550748174760,3064881160,577500700658629104,7942751714563724583000,65788025191368466580,62740415570800,4044876475640,97813284361,528176901918730,97782742639,527974566760830,97750930725,527738613568460,97845112288,528413015123092,97750930725,527738613568460,129034165681,774183097144218,128919756274,773278238565840,154367796091,993384177724238,154197595240,991926043525300⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 22853692125 2640 22848449250 2639 23570033007 (-1824) 1320 (-1822) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-12560649640838804517576) 41632841701171728 104789072180527846 52390206564012870 (-48311091076639916) 5207425736002 (-2869943165179640) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-12560754691321013125936) 41632839830758680 104789302908388804 52390439645955464 (-48309154469248520) 5439988825228 (-2870056565782560) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-12561084940434776657096) 41632726430155760 104789538090571204 52390674828137864 (-48309324666880520) 5674913132428 (-2869829635639120) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-25121299266427201703954) 83265683351791752 209578144233818594 104780413064412470 (-96622182094619488) 10414851465724 (-5739886326874480) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-25121509367391618920674) 83265679610965656 209578605689540510 104780879228297658 (-96618308879836696) 10879977644176 (-5740113128080320) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-25122169865619145982994) 83265452809759816 209579076053905310 104781349592662458 (-96618649275100696) 11349826258576 (-5739659267793440) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296314*1000000)
  (row:302298*1000000≤1000000*t+2521551*n₀+1260696*n₁-1162101*n₃-67279*tau+146*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
