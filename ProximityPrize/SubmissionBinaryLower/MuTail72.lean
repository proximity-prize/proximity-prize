import ProximityPrize.SubmissionBinaryLower.FourTight69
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
 ⟨true,820,10709396720,188,157,427848,8421663098,(if q=1 then 19128962666 else 34048202362),0,0⟩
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
  ⟨5610,3194,1400,1150,0,16661,29437,31563865233,271489999,683185581,683319729,5939900000000000000,true,261073446900,3,⟨true,846,10688240581,189,153,427852,8691350601,19377494030,0,0⟩,⟨true,846,10688240581,189,153,427852,8691350601,34410421539,0,0⟩,53226759,528395341200,5433220774,554062059908960484,6839002191401534731845,104019783101080259779,99201102558884,8678211243270,53197323,527970129362,5428119956,553616193479530229,6831802348265906592849,103896514161587806162,99083544009632,8667349902540,77361666810,380372999254990,77343008219,380249850115246,77312276370,380048868544395,77361666810,380372999254990,77281550908,379847958622910,126663184110,737980179047790,126551986808,737117536266910,116940922985,662255783834790,116797499308,661169154348767⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 20819456625 3194 20814213750 3193 22439253199 (-2800) (-500) (-2800) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10464991081640832173198) 36343115838481009 83972757873874222 41982047854332178 (-40247914891707514) 64704052000 (-3484714896056604) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10465978191190052759078) 36343113870180058 83973282145551008 41982574400165790 (-40245783160184014) 593523569800 (-3484915736494976) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10466705187565758049205) 36342913029741686 83973810590295808 41983102844910590 (-40245688795051014) 1121968314600 (-3484513866887966) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-20929982147964506756512) 72686231623764695 167945515624833822 83964095647213432 (-80495829724502278) 129408104000 (-6969429787012390) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-20931956367062947928272) 72686227687162793 167946564168187394 83965148738880656 (-80491566261455278) 1187047139600 (-6969831467889134) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-20933410359814358508526) 72685826006286049 167947621057676994 83966205628370256 (-80491377531189278) 2243936629200 (-6969027728675114) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (short41b:1000*t+1278*(2*n₀+n₁)≤318431000+1210*n₃)
  (small0:1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E<296332000000)
  (row:288003*1000000≤1000000*t+2297518*n₀+1155158*n₁-1107443*n₃-95867*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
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
 ⟨true,820,10624707476,188,157,427848,8421662149,(if q=1 then 19044272473 else 33878821976),0,0⟩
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
  ⟨5494,3194,1462,1222,0,16665,29441,31235355089,271489999,683186155,683320303,5939900000000000000,true,278261279435,3,⟨true,846,11044506178,181,152,427853,8691329040,19733738066,0,0⟩,⟨true,846,11044506178,181,152,427853,8691329040,35122919764,0,0⟩,53239537,528628670674,5433220774,554306723341756762,6843481201124669782759,104042571658972647979,99222835441980,8678211243270,53210097,528203328312,5428119956,553860720048135981,6836277747747975501273,103919281325119256962,99105256489456,8667349902540,73838455940,357526648647550,73820715025,357410651469710,73790724068,357217896022735,73838455940,357526648647550,73760739498,357025210743342,124529365119,721156537517190,124419439355,720308793573550,115271129079,649492666630150,115129000938,648421391426235⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, local_5494_3194, local_5494_3193, local_5493_3193, local_5494_3194, local_5492_3193, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), local_6716_3194, local_6713_3193⟩
private theorem _aw : _cfg.checkAW 20823650925 3194 20818408050 3193 22356733487 (-2924) (-480) (-2924) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10481866593375956882424) 36351873160438335 81948197203748122 40969769759369058 (-38853783147920598) 69194547704 (-3484717803522864) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10483032099762170544822) 36351871191664746 81948745013639354 40970319788591108 (-38851480468535412) 621442627934 (-3484918643961236) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10483742730579325147757) 36351670351226374 81949296860937138 40970871635888892 (-38851389878007732) 1173289925718 (-3484516774354226) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-20963733171410038503980) 72703746267666573 163896394287545190 81939539458768976 (-77707566238969158) 138389095408 (-6969435601944910) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-20966064184182465828776) 72703742330119395 163897489907327654 81940639517213076 (-77702960880198786) 1242885255868 (-6969837282821654) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-20967485445816775034646) 72703340649242651 163898593601923222 81941743211808644 (-77702779699143426) 2346579851436 (-6969033543607634) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (short41b:1000*t+1278*(2*n₀+n₁)≤318431000+1210*n₃)
  (small0:1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E<296332000000)
  (row:288398*1000000≤1000000*t+2254000*n₀+1127000*n₁-1068800*n₃-95867*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ_zero _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
