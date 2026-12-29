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
 ⟨true,890,10856868523,192,147,428098,9140812904,(if q=1 then 19995584275 else 35421872797),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 6451 30193 32570825531 232757806 q (649309865*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA6g:rankKerD 6451 2856=96456662102∧localMoment 6451 2856=514035685068506:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6f:rankKerD 6451 2855=96429387366∧localMoment 6451 2855=513852814151930:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6h:rankKerD 6452 2856=96489442582∧localMoment 6452 2856=514273474788778:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6e:rankKerD 6450 2855=96396622645∧localMoment 6450 2855=513615181361540:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7l:rankKerD 7686 2856=141293832337∧localMoment 7686 2856=867459075677236:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7k:rankKerD 7684 2855=141172994430∧localMoment 7684 2855=866477894350490:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7x:rankKerD 8179 2856=161625858806∧localMoment 8179 2856=1044745710884954:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7w:rankKerD 8176 2855=161450354016∧localMoment 8176 2855=1043231325434830:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
  ⟨6451, 2856, 1235, 1728, 1, 18769, 30193, 32570825531, 232757806, 649189913, 649309865, 5936200000000000000, false, 0, 3,
   ⟨true,890,10856868523,192,147,428098,9140812904,19995584275,0,0⟩, ⟨true,890,10856868523,192,147,428098,9140812904,35421872797,0,0⟩,
   53616505, 579715053840, 3884645044, 607874636029310640, 8261333918544156038900, 82270291330678635506, 78459146604776, 5548243773940,
   53586313, 579254644606, 3880566676, 607391862486668875, 8252914780675815860390, 82165607520511183130, 78359312237360, 5540478562220,
   96456662102, 514035685068506, 96429387366, 513852814151930, 96396622645, 513615181361540, 96489442582, 514273474788778, 96396622645, 513615181361540, 141293832337, 867459075677236, 141172994430, 866477894350490, 161625858806, 1044745710884954, 161450354016, 1043231325434830⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uA6g, uA6f, uA6e, uA6h, uA6e, uA7l, uA7k, uA7x, uA7w⟩
private theorem _aw : _cfg.checkAW 22675434375 2856 22670191500 2855 24233897079 (-2470) 986 (-2468) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10243330985308212454140) 34787114405470911 85074280934531798 42533703711311800 (-39644501916507854) 4446045214530 (-2647554939646316) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10243773779173353437728) 34787112422777330 85074649149991384 42534074351360740 (-39642093063564432) 4816078524964 (-2647698520613328) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10244310140735974326572) 34786968841810318 85075021872042904 42534447073412260 (-39642241850585808) 5188498777252 (-2647411207779688) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-20486661954840438606676) 69574228757355509 170148561738016134 85067407357105580 (-79289003771946614) 8892090423044 (-5295109875214264) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-20487547542570720573852) 69574224791968347 170149298168935306 85068148637203460 (-79284186066059770) 9632157043912 (-5295397037148288) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-20488620265695962351540) 69573937630034323 170150043613038346 85068894081306500 (-79284483640102522) 10376997548488 (-5294822411481008) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:294870*1000000≤1000000*t+2446384*n₀+1223102*n₁-1143624*n₃-74742*tau+147*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
