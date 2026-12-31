import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQL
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
private theorem uDcV:affineMoments 1048575 2856 18769 2857 = ![4082653,7773371312,0,8150958936794744,17461391782348540334,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2856 18769 18769 = ![49535281,499229915540,0,523479939905678228,6595059575669020662566,0,0,0]:=by
 apply udB 1048575 2856 18769 2857 7956 0 2856 0 2857 0 0 (by decide) _ _ uDcV
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2856 18769 18770 = ![49538137,499283519804,0,523536147992725088,6596114545254803177906,0,0,0]:=by
 rw[show (18770:ℕ)=18769+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2856 18769 21626 = ![53616505,579715053840,3884645044,607874636029310640,8261333918544156038900,82270291330678635506,78459146604776,5548243773940]:=by
 apply udB 1048575 2856 18769 18770 1428 1 2856 2 2854 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfH:affineMoments 1048575 2855 18765 2856 = ![4079796,7765211720,0,8142402996693140,17436956017418359310,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2855 18765 18766 = ![49510801,498897095250,0,523130952927759015,6589593205282361154360,0,0,0]:=by
 apply udB 1048575 2855 18765 2856 7955 0 2855 0 2856 0 0 (by decide) _ _ uBfH
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2855 18765 21620 = ![53586313,579254644606,3880566676,607391862486668875,8252914780675815860390,82165607520511183130,78359312237360,5540478562220]:=by
 apply udB 1048575 2855 18765 18766 1427 1 2854 2 2854 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2855 18765 21621 = ![53586313,579254644606,3880566676,607391862486668875,8252914780675815860390,82165607520511183130,78359312237360,5540478562220]:=by
 rw[show (21621:ℕ)=21620+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,735,10800615318,193,173,427832,7550712061,(if q=1 then 18349230227 else 32924215122),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 6451 30193 32570825531 235783658 q (649309865*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end ProximityPrize.SubmissionBinaryLower.uAQL
namespace ProximityPrize.SubmissionBinaryLower.uAQL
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
  ⟨6445,2856,1073,1728,0,18769,30193,32579358799,242759999,763400744,763520696,5936200000000000000,true,216528810851,3,⟨true,756,10747795900,194,169,427836,7773578660,18519277408,0,0⟩,⟨true,756,10747795900,194,169,427836,7773578660,33152876201,0,0⟩,53616505,579715053840,3884645044,607874636029310640,8261333918544156038900,82270291330678635506,78459146604776,5548243773940,53586313,579254644606,3880566676,607391862486668875,8252914780675815860390,82165607520511183130,78359312237360,5540478562220,96260099195,512610494238610,96232884705,512428122259650,96200154250,512190931329330,96260099195,512610494238610,96167429506,511953814002378,134682480205,811989828066732,134565635826,811057236642690,161370063515,1042454305671442,161194742505,1040942403046700⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 22675434375 2856 22670191500 2855 23533604391 (-2146) 1310 (-2146) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-12111508166586296989704) 40907251743427014 99936193050594088 49963760297381328 (-46535772791484972) 46960214112 (-3113348738050124) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-12111859134130593961276) 40907249760733433 99936512341674360 49964082010515270 (-46533408488865964) 371094979110 (-3113492319017136) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-12112289821795508042312) 40907106179766421 99936836172250296 49964405841091206 (-46533606167362924) 694925555046 (-3113205006183496) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-24223016317308281993836) 81814503433267715 199872385970277778 99927520529313168 (-93071545522010854) 93920428224 (-6226697472021880) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-24223718252396875936980) 81814499467880553 199873024552438322 99928163955581052 (-93066816916772838) 742189958220 (-6226984633955904) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-24224579627726704099052) 81814212305946529 199873672213590194 99928811616732924 (-93067212273766758) 1389851110092 (-6226410008288624) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296314*1000000)
  (row:296526*1000000≤1000000*t+2446384*n₀+1223102*n₁-1143624*n₃-74742*tau+147*E):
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
