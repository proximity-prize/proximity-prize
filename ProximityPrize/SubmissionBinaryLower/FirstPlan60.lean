import ProximityPrize.SubmissionBinaryLower.TailPayer47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAYl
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
private theorem uDcH:affineMoments 1048575 2576 16679 2577 = ![3321753,5704557152,0,5981653163379824,11558049324940664924,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbp:affineMoments 1048575 2576 16679 16679 = ![39655556,355508249060,0,372777012616954348,4174259983413442345196,0,0,0]:=by
 apply udB 1048575 2576 16679 2577 7051 0 2576 0 2577 0 0 (by decide) _ _ uDcH
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbq:affineMoments 1048575 2576 16679 16680 = ![39658132,355551214164,0,372822064747564548,4175011407899889870996,0,0,0]:=by
 rw[show (16680:ℕ)=16679+1 by decide,momentsNext,uDbp]
 decide +kernel
theorem ufc:affineMoments 1048575 2576 16679 19256 = ![42976020,413740886460,2850618344,433838294677422660,5246406776695302299400,53705669795308978356,51217772026176,3672308666600]:=by
 apply udB 1048575 2576 16679 16680 1288 1 2576 2 2574 2 (-2) (by decide) _ _ uDbq
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBe2:affineMoments 1048575 2575 16675 2576 = ![3319176,5697918800,0,5974692356750600,11540118287063783900,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeX:affineMoments 1048575 2575 16675 16676 = ![39633726,355243623350,0,372499532759360600,4170391035605795150150,0,0,0]:=by
 apply udB 1048575 2575 16675 2576 7050 0 2575 0 2576 0 0 (by decide) _ _ uBe2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBem:affineMoments 1048575 2575 16675 19250 = ![42949038,413373751406,2847300456,433453326094395200,5240425264995345274850,53629725527848169700,51145345851600,3666610747800]:=by
 apply udB 1048575 2575 16675 16676 1287 1 2574 2 2574 2 (-2) (by decide) _ _ uBeX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2575 16675 19251 = ![42949038,413373751406,2847300456,433453326094395200,5240425264995345274850,53629725527848169700,51145345851600,3666610747800]:=by
 rw[show (19251:ℕ)=19250+1 by decide,momentsNext,uBem]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,685,11143020147,165,181,427904,7036202051,(if q=1 then 18177125046 else 32837252437),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5605 26983 28728292899 212723726 q (719535921*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5599,2576,1154,1453,0,16679,26983,28724607559,214317249,837187930,837296122,5936200000000000000,true,187201237799,3,⟨true,690,10213130240,180,182,427903,7088803375,17299836463,0,0⟩,⟨true,690,10213130240,180,182,427903,7088803375,31056374601,0,0⟩,42976020,413740886460,2850618344,433838294677422660,5246406776695302299400,53705669795308978356,51217772026176,3672308666600,42949038,413373751406,2847300456,433453326094395200,5240425264995345274850,53629725527848169700,51145345851600,3666610747800,65049504576,303340059931524,65029256600,303220185244900,65003732751,303058733094798,65049504576,303340059931524,64978214053,302897338615292,97948115665,530823387573652,97853653976,530145550089700,107591458582,604243988258408,107457560875,603239152201700⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 20190311625 2576 20185068750 2575 21375865495 (-2308) 598 (-2308) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10583989939438202750016) 35956002673163782 85463803469267252 42727609957873108 (-39184012229345984) 41041151424 (-2777637600337432) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10584437755916156560102) 35956001084049376 85464083321226716 42727891698597398 (-39182254105439034) 324670259366 (-2777742950454304) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10584804296225297013662) 35955895733932504 85464366655590364 42728175032961046 (-39182327517028922) 608004623014 (-2777532127458704) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-21167979866234651261514) 71912005303378526 170927606836449410 85455219864708820 (-78368024411887292) 82082302848 (-5555275197356976) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-21168875499190558881686) 71912002125149714 170928166540368338 85455783346157400 (-78364508164073392) 649340518732 (-5555485897590720) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-21169608579808839788806) 71911791424915970 170928733209095634 85456350014884696 (-78364654987253168) 1216009246028 (-5555064251599520) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295738*1000000)
  (row:294447*1000000≤1000000*t+2377302*n₀+1188543*n₁-1089606*n₃-77161*tau):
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
end
end ProximityPrize.SubmissionBinaryLower.uAYl
