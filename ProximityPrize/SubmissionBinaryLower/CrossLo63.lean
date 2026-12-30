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
 ⟨true,759,10856868523,192,169,427916,7796954443,(if q=1 then 18651725814 else 33406085105),0,0⟩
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
  ⟨6445,2856,1073,1728,0,18769,30193, 32570589359, 237612602,692897570,693017522,5936200000000000000,true,216528810851,3,⟨true,765,11580659758,180,166,427919,7857251138,19435813744,0,0⟩, ⟨true,765,11580659758,180,166,427919,7857251138,34944112618,0,0⟩,53616505,579715053840,3884645044,607874636029310640,8261333918544156038900,82270291330678635506,78459146604776,5548243773940,53586313,579254644606,3880566676,607391862486668875,8252914780675815860390,82165607520511183130,78359312237360,5540478562220,96260099195,512610494238610,96232884705,512428122259650,96200154250,512190931329330,96260099195,512610494238610,96167429506,511953814002378,134682480205,811989828066732,134565635826,811057236642690,161370063515,1042454305671442,161194742505,1040942403046700⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 22675434375 2856 22670191500 2855 23534635591 (-2146) 1310 (-2146) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10971451350436503738576) 37129246593969552 90706594481990836 45349363656706416 (-42237963462333312) 46960214112 (-2825810849310092) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10971800273427179982948) 37129244611275971 90706913773071108 45349685369840358 (-42235599159714304) 371094979110 (-2825954430277104) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10972231116699778083184) 37129101030308959 90707237603647044 45350009200416294 (-42235796838211264) 694925555046 (-2825667117443464) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-21942902685039829481980) 74258493134352791 181413188833071274 90698727247963344 (-84475926863707534) 93920428224 (-5651621694541816) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-21943600531021181970724) 74258489168965629 181413827415231818 90699370674231228 (-84471198258469518) 742189958220 (-5651908856475840) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-21944462217566378171196) 74258202007031605 181414475076383690 90700018335383100 (-84471593615463438) 1389851110092 (-5651334230808560) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295738*1000000)
  (row:295948*1000000≤1000000*t+2446384*n₀+1223102*n₁-1143624*n₃-74742*tau+147*E):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
