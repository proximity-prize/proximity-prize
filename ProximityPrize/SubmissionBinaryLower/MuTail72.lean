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
 ⟨true,846,11062453755,182,153,427932,8696295836,(if q=1 then 19756652439 else 35166265539),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5584 29437 31458945911 263047939 q (582514881*q)
   (5939900000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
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
  ⟨5583,3194,1366,1151,0,16661,29437,31476055361,265733421,675910142,676044290,5939900000000000000,true,257418131413,3,⟨true,855,10948136426,184,151,427934,8784867474,19730906748,0,0⟩,⟨true,855,10948136426,184,151,427934,8784867474,35070488371,0,0⟩,53226759,528395341200,5433220774,554062059908960484,6839002191401534731845,104019783101080259779,99201102558884,8678211243270,53197323,527970129362,5428119956,553616193479530229,6831802348265906592849,103896514161587806162,99083544009632,8667349902540,76533932724,374969916992167,76515490133,374848459265785,76484930733,374649407744142,76533932724,374969916992167,76454377720,374450427526967,124254123005,718994714521305,124144361643,718148890500117,115952731560,654693798866590,115810073895,653616257638317⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 20819456625 3194 20814213750 3193 22217804823 (-2732) (-430) (-2732) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10332061662892377925794) 35956081960031212 82612266845764936 41301848406413822 (-39502235918284316) 63900556584 (-3447604205847502) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10333048665027164247746) 35956079991730261 82612778304652152 41302362126696638 (-39500101229806286) 579881762362 (-3447805046285874) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10333733867391961789857) 35955879151291889 82613293915738864 41302877737783350 (-39500020075791906) 1095492849074 (-3447403176678864) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-20664123310499380697256) 71912163866865101 165224533569305046 82603696751721618 (-79004471778124982) 127801113168 (-6895208406594186) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-20666097314768953341160) 71912159930263199 165225556487079478 82604724192287250 (-79000202401168922) 1159763524724 (-6895610087470930) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-20667467719498548425382) 71911758249386455 165226587709252902 82605755414460674 (-79000040093140162) 2190985698148 (-6894806348256910) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (short41b:1000*t+1278*(2*n₀+n₁)≤317867000+1210*n₃)
  (small0:1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E<295752000000)
  (row:287414*1000000≤1000000*t+2297518*n₀+1148640*n₁-1098530*n₃-95867*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
 ⟨true,846,10974972557,182,153,427932,8696294887,(if q=1 then 19669170292 else 34991301245),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5494 29441 31210068371 263047939 q (582515230*q)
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
  ⟨5494,3194,1459,1222,0,16665,29441,31226907769,265733421,675909757,676043905,5939900000000000000,true,277788852414,3,⟨true,855,11102881929,180,151,427934,8784866524,19885651301,0,0⟩,⟨true,855,11102881929,180,151,427934,8784866524,35379977477,0,0⟩,53239537,528628670674,5433220774,554306723341756762,6843481201124669782759,104042571658972647979,99222835441980,8678211243270,53210097,528203328312,5428119956,553860720048135981,6836277747747975501273,103919281325119256962,99105256489456,8667349902540,73838455940,357526648647550,73820715025,357410651469710,73790724068,357217896022735,73838455940,357526648647550,73760739498,357025210743342,124411365879,720229508900477,124301510585,719382588100897,115271129079,649492666630150,115129000938,648421391426235⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, local_5494_3194, local_5494_3193, local_5493_3193, local_5494_3194, local_5492_3193, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), local_6716_3194, local_6713_3193⟩
private theorem _aw : _cfg.checkAW 20823650925 3194 20818408050 3193 22345029615 (-2918) (-474) (-2918) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10352741077355511424640) 35964695317047729 81075385480298830 40533410314985538 (-38439959678387274) 69080521904 (-3447602221629300) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10353902476949596559486) 35964693348274140 81075932157148016 40533959211165542 (-38437658132044134) 620195560088 (-3447803062067672) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10354610898891875372469) 35964492507835768 81076482872064204 40534509926081730 (-38437568673898050) 1170910476276 (-3447401192460662) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-20705482139395026526012) 71929390580885361 162150770840646606 81066820570001936 (-76879919299902510) 138161043808 (-6895204438157782) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-20707804938583196795704) 71929386643338183 162151864194344978 81067918362361944 (-76875316207216230) 1240391120176 (-6895606119034526) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-20709221782467754421670) 71928984962461439 162152965624177354 81069019792194320 (-76875137290924062) 2341820952552 (-6894802379820506) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (short41b:1000*t+1278*(2*n₀+n₁)≤317867000+1210*n₃)
  (small0:1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E<295752000000)
  (row:287919*1000000≤1000000*t+2254000*n₀+1127000*n₁-1068800*n₃-95867*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,short41b,small0]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ_zero _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
