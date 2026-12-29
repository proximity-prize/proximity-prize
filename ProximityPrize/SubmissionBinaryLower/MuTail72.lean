import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
/-! A separate interpolation bound for the flat fourth-order pencil (p=0, FourTight69).
Use the exact height of each regular test from the FourTight69 method. -/
namespace ProximityPrize.SubmissionBinaryLower.uAQ0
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
private theorem sourcePrefix3195:affineMoments 1048575 3194 16661 3195 = ![5105610,10871545560,0,11399625449804220,27310652671368460065,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix16661:affineMoments 1048575 3194 16661 16661 = ![48122747,437924176494,0,459196269243808082,5154423470028350302344,0,0,0]:=by
 apply udB 1048575 3194 16661 3195 6733 0 3194 0 3195 0 0 (by decide) _ _ sourcePrefix3195
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix16662:affineMoments 1048575 3194 16661 16662 = ![48125941,437977391728,0,459252069402700411,5155353156475655395813,0,0,0]:=by
 rw[show (16662:ℕ)=16661+1 by decide,momentsNext,sourcePrefix16661]
 decide +kernel
theorem ufc:affineMoments 1048575 3194 16661 19856 = ![53226759,528395341200,5433220774,554062059908960484,6839002191401534731845,104019783101080259779,99201102558884,8678211243270]:=by
 apply udB 1048575 3194 16661 16662 1597 1 3194 2 3192 2 (-2) (by decide) _ _ sourcePrefix16662
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix3194:affineMoments 1048575 3193 16657 3194 = ![5102415,10861340730,0,11388924925289385,27276475196068077075,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix16658:affineMoments 1048575 3193 16657 16658 = ![48099699,437630886438,0,458888732681639217,5150030519593848199803,0,0,0]:=by
 apply udB 1048575 3193 16657 3194 6732 0 3193 0 3194 0 0 (by decide) _ _ cofactorPrefix3194
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix19850:affineMoments 1048575 3193 16657 19850 = ![53197323,527970129362,5428119956,553616193479530229,6831802348265906592849,103896514161587806162,99083544009632,8667349902540]:=by
 apply udB 1048575 3193 16657 16658 1596 1 3192 2 3192 2 (-2) (by decide) _ _ cofactorPrefix16658
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3193 16657 19851 = ![53197323,527970129362,5428119956,553616193479530229,6831802348265906592849,103896514161587806162,99083544009632,8667349902540]:=by
 rw[show (19851:ℕ)=19850+1 by decide,momentsNext,cofactorPrefix19850]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,993,11062453755,182,133,428112,10195253905,(if q=1 then 21255610508 else 37414702642),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5584 29437 31458945911 259672200 q (582514881*q)
   (5939900000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_5584_3194:rankKerD 5584 3194=76564506485∧localMoment 5584 3194=375169102185190:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5584_3193:rankKerD 5584 3193=76546055920∧localMoment 5584 3193=375047582104670:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5583_3193:rankKerD 5583 3193=76515490133∧localMoment 5583 3193=374848459265785:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5582_3193:rankKerD 5582 3193=76484930733∧localMoment 5582 3193=374649407744142:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7048_3194:rankKerD 7048 3194=128175928409∧localMoment 7048 3194=749975493745062:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7046_3193:rankKerD 7046 3193=128063832825∧localMoment 7046 3193=749102272962702:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6716_3194:rankKerD 6716 3194=115271129079∧localMoment 6716 3194=649492666630150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6713_3193:rankKerD 6713 3193=115129000938∧localMoment 6713 3193=648421391426235:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQ0
namespace ProximityPrize.SubmissionBinaryLower.uAQ0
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
  ⟨5584, 3194, 1464, 1132, 0, 16661, 29437, 31458945911, 259672200, 582380733, 582514881, 5939900000000000000, true, 272573349892, 3,
   ⟨true,993,11062453755,182,133,428112,10195253905,21255610508,0,0⟩, ⟨true,993,11062453755,182,133,428112,10195253905,37414702642,0,0⟩,
   53226759, 528395341200, 5433220774, 554062059908960484, 6839002191401534731845, 104019783101080259779, 99201102558884, 8678211243270,
   53197323, 527970129362, 5428119956, 553616193479530229, 6831802348265906592849, 103896514161587806162, 99083544009632, 8667349902540,
   76564506485, 375169102185190, 76546055920, 375047582104670, 76515490133, 374848459265785, 76564506485, 375169102185190, 76484930733, 374649407744142, 128175928409, 749975493745062, 128063832825, 749102272962702, 115271129079, 649492666630150, 115129000938, 648421391426235⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inr (by decide +kernel)), by decide +kernel, local_5584_3194, local_5584_3193, local_5583_3193, local_5584_3194, local_5582_3193, local_7048_3194, local_7046_3193, local_6716_3194, local_6713_3193⟩
private theorem _aw : _cfg.checkAW 20819456625 3194 20814213750 3193 22633586815 (-2928) (-664) (-2928) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8871857454254341557406) 30980567779459105 71195533131648726 35594080746289050 (-34046528830342768) 67549727136 (-2970527712890940) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8872917488101052168550) 30980565811158154 71196081601859200 35594631478367762 (-34044379264710562) 620543201448 (-2970728553329312) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8873681161111797880533) 30980364970719782 71196634204078048 35595184080586610 (-34044253947813938) 1173145420296 (-2970326683722302) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17743714893275817068288) 61961135505720887 142391066141047078 71188161431459300 (-68093057602223862) 135099454272 (-5941055420681062) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17745834960969238290576) 61961131569118985 142392163081468026 71189262895616724 (-68088758470959450) 1241086402896 (-5941457101557806) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17747362306990729714542) 61960729888242241 142393268285905722 71190368100054420 (-68088507837166202) 2346290840592 (-5940653362343786) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (short41b:1000*t+1278*(2*n₀+n₁)≤316745000+1210*n₃)
  (small0:1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E<294803000000)
  (row:286468*1000000≤1000000*t+2297518*n₀+1148640*n₁-1098530*n₃-95867*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,short41b,small0]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,short41b,small0]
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
  FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ_zero _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.uAQ0

namespace ProximityPrize.SubmissionBinaryLower.MuAb75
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
private theorem sourcePrefix3195:affineMoments 1048575 3194 16665 3195 = ![5105610,10871545560,0,11399625449804220,27310652671368460065,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix16665:affineMoments 1048575 3194 16665 16665 = ![48135525,438137089920,0,459419524919072760,5158143467751668241450,0,0,0]:=by
 apply udB 1048575 3194 16665 3195 6735 0 3194 0 3195 0 0 (by decide) _ _ sourcePrefix3195
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix16666:affineMoments 1048575 3194 16665 16666 = ![48138719,438190317930,0,459475338474559289,5159073600653851247235,0,0,0]:=by
 rw[show (16666:ℕ)=16665+1 by decide,momentsNext,sourcePrefix16665]
 decide +kernel
theorem ufc:affineMoments 1048575 3194 16665 19860 = ![53239537,528628670674,5433220774,554306723341756762,6843481201124669782759,104042571658972647979,99222835441980,8678211243270]:=by
 apply udB 1048575 3194 16665 16666 1597 1 3194 2 3192 2 (-2) (by decide) _ _ sourcePrefix16666
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix3194:affineMoments 1048575 3193 16661 3194 = ![5102415,10861340730,0,11388924925289385,27276475196068077075,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix16662:affineMoments 1048575 3193 16661 16662 = ![48112473,437843694892,0,459111878285901769,5153748013822272038179,0,0,0]:=by
 apply udB 1048575 3193 16661 3194 6734 0 3193 0 3194 0 0 (by decide) _ _ cofactorPrefix3194
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix19854:affineMoments 1048575 3193 16661 19854 = ![53210097,528203328312,5428119956,553860720048135981,6836277747747975501273,103919281325119256962,99105256489456,8667349902540]:=by
 apply udB 1048575 3193 16661 16662 1596 1 3192 2 3192 2 (-2) (by decide) _ _ cofactorPrefix16662
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3193 16661 19855 = ![53210097,528203328312,5428119956,553860720048135981,6836277747747975501273,103919281325119256962,99105256489456,8667349902540]:=by
 rw[show (19855:ℕ)=19854+1 by decide,momentsNext,cofactorPrefix19854]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,993,10974972557,182,133,428112,10195252956,(if q=1 then 21168128361 else 37239738348),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5494 29441 31210068371 259672200 q (582515230*q)
   (5939900000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_5494_3194:rankKerD 5494 3194=73838455940∧localMoment 5494 3194=357526648647550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5494_3193:rankKerD 5494 3193=73820715025∧localMoment 5494 3193=357410651469710:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5493_3193:rankKerD 5493 3193=73790724068∧localMoment 5493 3193=357217896022735:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5492_3193:rankKerD 5492 3193=73760739498∧localMoment 5492 3193=357025210743342:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7048_3194:rankKerD 7048 3194=128175928409∧localMoment 7048 3194=749975493745062:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7046_3193:rankKerD 7046 3193=128063832825∧localMoment 7046 3193=749102272962702:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6716_3194:rankKerD 6716 3194=115271129079∧localMoment 6716 3194=649492666630150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6713_3193:rankKerD 6713 3193=115129000938∧localMoment 6713 3193=648421391426235:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.MuAb75
namespace ProximityPrize.SubmissionBinaryLower.MuAb75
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
  ⟨5494, 3194, 1554, 1222, 0, 16665, 29441, 31210068371, 259672200, 582381082, 582515230, 5939900000000000000, true, 292543180909, 3,
   ⟨true,993,10974972557,182,133,428112,10195252956,21168128361,0,0⟩, ⟨true,993,10974972557,182,133,428112,10195252956,37239738348,0,0⟩,
   53239537, 528628670674, 5433220774, 554306723341756762, 6843481201124669782759, 104042571658972647979, 99222835441980, 8678211243270,
   53210097, 528203328312, 5428119956, 553860720048135981, 6836277747747975501273, 103919281325119256962, 99105256489456, 8667349902540,
   73838455940, 357526648647550, 73820715025, 357410651469710, 73790724068, 357217896022735, 73838455940, 357526648647550, 73760739498, 357025210743342, 128175928409, 749975493745062, 128063832825, 749102272962702, 115271129079, 649492666630150, 115129000938, 648421391426235⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inr (by decide +kernel)), by decide +kernel, local_5494_3194, local_5494_3193, local_5493_3193, local_5494_3194, local_5492_3193, local_7048_3194, local_7046_3193, local_6716_3194, local_6713_3193⟩
private theorem _aw : _cfg.checkAW 20823650925 3194 20818408050 3193 22745246575 (-3108) (-664) (-3108) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8890121162916240203060) 30988025448016254 69856525889811260 34924579664881918 (-33120789764711744) 72635507784 (-2970529472673150) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8891354345681450653106) 30988023479242665 69857108446001856 34925164440403332 (-33118452339027194) 659629887378 (-2970730313111522) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8892138300677047977449) 30987822638804293 69857695019668584 34925751014070060 (-33118327022130570) 1246203554106 (-2970328443504512) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17780242310568241958052) 61976050842822411 139713051659671466 69849159269794696 (-66241579472551450) 145271015568 (-5941058940245482) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17782708676098662858144) 61976046905275233 139714216772052658 69850328820837524 (-66236904621182350) 1319259774756 (-5941460621122226) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17784276586089857506830) 61975645224398489 139715389919386114 69851501968170980 (-66236653987389102) 2492407108212 (-5940656881908206) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (short41b:1000*t+1278*(2*n₀+n₁)≤316745000+1210*n₃)
  (small0:1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E<294803000000)
  (row:286956*1000000≤1000000*t+2254000*n₀+1127000*n₁-1068800*n₃-95867*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,short41b,small0]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,short41b,small0]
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
  FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ_zero _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
