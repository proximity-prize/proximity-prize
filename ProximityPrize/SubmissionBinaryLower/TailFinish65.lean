import ProximityPrize.SubmissionBinaryLower.MuTail72
import ProximityPrize.SubmissionBinaryLower.NewTail711
import ProximityPrize.SubmissionBinaryLower.NewTail713
import ProximityPrize.SubmissionBinaryLower.TwinPayment64
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
section UnitTailBridge47
namespace ProximityPrize.SubmissionBinaryLower.Slope78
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
private theorem uAmD:affineMoments 1048575 864 13095 865 = ![374545, 215737920, 0, 226217281595040, 146645352793984680, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAl9:affineMoments 1048575 864 13095 13095 = ![10947380, 74008842860, 0, 77603817729232500, 678389176055548408320, 0, 0, 0]:=by
 apply udB 1048575 864 13095 865 6115 0 864 0 865 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAmA:affineMoments 1048575 864 13095 13096 = ![10948244, 74020156940, 0, 77615681390295684, 678544530697170802800, 0, 0, 0]:=by
 rw[show (13096:ℕ)=13095+1 by decide,momentsNext,uAl9]
 decide +kernel
theorem ufc:affineMoments 1048575 864 13095 13960 = ![11321492, 79015521404, 107681904, 82853695468143492, 748663721253414915624, 1527396206827067064, 1456639989120, 46545456240]:=by
 apply udB 1048575 864 13095 13096 432 1 864 2 862 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAay:affineMoments 1048575 863 13091 864 = ![373680, 214990560, 0, 225433618956720, 145968268274476200, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAav:affineMoments 1048575 863 13091 13092 = ![10932558, 73889564862, 0, 77478745814158704, 677138974099115156394, 0, 0, 0]:=by
 apply udB 1048575 863 13091 864 6114 0 863 0 864 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAaw:affineMoments 1048575 863 13091 13954 = ![11304942, 78871752462, 107308656, 82702942962583776, 747050534556134475858, 1521595586986701912, 1451108081376, 46330465680]:=by
 apply udB 1048575 863 13091 13092 431 1 862 2 862 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 863 13091 13955 = ![11304942, 78871752462, 107308656, 82702942962583776, 747050534556134475858, 1521595586986701912, 1451108081376, 46330465680]:=by
 rw[show (13955:ℕ)=13954+1 by decide,momentsNext,uAaw]
 decide +kernel
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4462,864,431,1645,549,13095,16551,17489672195,393768226,455987503,456023791,5936200000000000000,true,28262281078,2,⟨true,375,1865542534,600,370,427715,13016207569,14879652951,0,0⟩,⟨true,375,1865542534,600,370,427715,13016207569,23252284052,0,0⟩,11321492,79015521404,107681904,82853695468143492,748663721253414915624,1527396206827067064,1456639989120,46545456240,11304942,78871752462,107308656,82702942962583776,747050534556134475858,1521595586986701912,1451108081376,46330465680,15655706857,51223942938838,15639275303,51164608004762,15631942245,51130231728032,19947016414,72543223334080,19909297335,72372530850200,18980691699,67539853067632,18944447030,67378984001152,30072626682,131293029736048,30009712020,130947941204080⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 14637058425 864 14631815550 863 14985458863 (-862) 2428 236 = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-1740576636979527442494) 5154833357167596 13373422083567762 6685925281237338 (-4189578338243768) 830944230493062 (-170191428528528) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-1740576717986689633460) 5154832938884742 13373432976194676 6685936716510544 (-4189254707344252) 830172661353136 (-170195398948800) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-1740589863286191444356) 5154828968464470 13373444880566388 6685948620882256 (-4189288238451580) 830169402151600 (-170187444298080) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-3481153270142250446966) 10309666703030250 26746844137806746 13371850547812014 (-8379156667299598) 1661888459163444 (-340382856683808) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-3481153432156574828898) 10309665866464542 26746865923060574 13371873418358426 (-8378509405500566) 1660345320883592 (-340390797524352) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-3481179722755578450690) 10309657925623998 26746889731803998 13371897227101850 (-8378576467715222) 1660338802480520 (-340374888222912) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hv:0≤ n₃) (he:0≤ E) (hz:0≤ tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤ t)
  (hi:2097166+11*n₃≤7*t+8*(n₀+n₁))
  (row:2097166+6*n₃≤6*t+8*(n₀+n₁)+E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hi,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hi,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[hi,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[hi,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[hi,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[hi,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[hi,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[hi,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.Slope78
namespace ProximityPrize.SubmissionBinaryLower.Slope77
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
private theorem uAmD:affineMoments 1048575 1056 14165 1057 = ![559153, 393643712, 0, 412764758488544, 327012879912548984, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAl9:affineMoments 1048575 1056 14165 14165 = ![14407755, 105788432510, 0, 110927098113750050, 1049316748161246779060, 0, 0, 0]:=by
 apply udB 1048575 1056 14165 1057 6554 0 1056 0 1057 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAmA:affineMoments 1048575 1056 14165 14166 = ![14408811, 105803390750, 0, 110942782949701010, 1049538923862492127460, 0, 0, 0]:=by
 rw[show (14166:ℕ)=14165+1 by decide,momentsNext,uAl9]
 decide +kernel
theorem ufc:affineMoments 1048575 1056 14165 15222 = ![14966379, 113897884014, 196542544, 119430465831471762, 1172795077640830327596, 3028125758055498056, 2887848664800, 103823529040]:=by
 apply udB 1048575 1056 14165 14166 528 1 1056 2 1054 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAay:affineMoments 1048575 1055 14161 1056 = ![558096, 392527520, 0, 411594348020240, 325776926458019960, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAav:affineMoments 1048575 1055 14161 14162 = ![14391479, 105643825352, 0, 110775466678556815, 1047657831715159149440, 0, 0, 0]:=by
 apply udB 1048575 1055 14161 1056 6553 0 1055 0 1056 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAaw:affineMoments 1048575 1055 14161 15216 = ![14947991, 113720576760, 195984976, 119244545894786975, 1170607073046833111480, 3018610550638666280, 2878774246656, 103431001520]:=by
 apply udB 1048575 1055 14161 14162 527 1 1054 2 1054 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1055 14161 15217 = ![14947991, 113720576760, 195984976, 119244545894786975, 1170607073046833111480, 3018610550638666280, 2878774246656, 103431001520]:=by
 rw[show (15217:ℕ)=15216+1 by decide,momentsNext,uAaw]
 decide +kernel
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4809,1056,495,1742,579,14165,18389, 19420403347, 427331549,389412440,389456792,5936200000000000000,true,40019213850,2,⟨true,1374,6905036072,180,103,427982,14115452662,21018391582,0,0⟩, ⟨true,1374,6905036072,180,103,427982,14115452662,34980142450,0,0⟩,14966379,113897884014,196542544,119430465831471762,1172795077640830327596,3028125758055498056,2887848664800,103823529040,14947991,113720576760,195984976,119244545894786975,1170607073046833111480,3018610550638666280,2878774246656,103431001520,21950587981,78387001725144,21931977955,78312657445240,21922383196,78263847038608,27865704670,110224123618772,27820169481,109997121933070,26963623756,105151301480304,26919252723,104932892561442,41887430452,198071712255256,41811059086,197612421173588⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15960360075 1056 15955117200 1055 16278696359 (-990) 2494 168 = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-1919072324513105790982) 5820819868039316 14943439939866648 7470900610634064 (-5095077489036458) 790720160357530 (-217115821410224) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-1919075863791435203012) 5820819314963649 14943459037267390 7470920418046972 (-5094602528015582) 789719167959404 (-217123072854336) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-1919097649283924182836) 5820812063519537 14943479460983230 7470940841762812 (-5094653979275486) 789715702116716 (-217108549336096) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-3838144644098630895128) 11641639721130641 29886879841358482 14941801202082832 (-10190154964988842) 1581440318683928 (-434231642262880) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-3838151722655289719188) 11641638614979307 29886918036159966 14941840816908648 (-10189205042947090) 1579438333887676 (-434246145151104) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-3838195293640267678836) 11641624112091083 29886958883591646 14941881664340328 (-10189307945466898) 1579431402202300 (-434217098114624) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hv:0≤ n₃) (he:0≤ E) (hz:0≤ tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤ t)
  (row:329695000000≤1000000*t+1283490*(n₀+n₁)-875310*n₃-37302*tau+135650*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.Slope77
namespace ProximityPrize.SubmissionBinaryLower.JetPrice77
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
private theorem uAmD:affineMoments 1048575 1844 13647 1845 = ![1702935, 2093474760, 0, 2195164249729620, 3036460948438496865, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAl9:affineMoments 1048575 1844 13647 13647 = ![23471724, 170703632910, 0, 178995540766483134, 1637393689310776258455, 0, 0, 0]:=by
 apply udB 1048575 1844 13647 1845 5901 0 1844 0 1845 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAmA:affineMoments 1048575 1844 13647 13648 = ![23473568, 170728797978, 0, 179021928225961988, 1637753798970284178993, 0, 0, 0]:=by
 rw[show (13648:ℕ)=13647+1 by decide,momentsNext,uAl9]
 decide +kernel
theorem ufc:affineMoments 1048575 1844 13647 15492 = ![25173736, 194976877048, 1045886374, 204447855646713736, 2000719384032409109728, 15977953551125825779, 15237779841648, 964568495670]:=by
 apply udB 1048575 1844 13647 13648 922 1 1844 2 1842 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAay:affineMoments 1048575 1843 13643 1844 = ![1701090, 2090072580, 0, 2191596810537210, 3029882590567692825, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAav:affineMoments 1048575 1843 13643 13644 = ![23454390, 170536754080, 0, 178820555824170610, 1635427893937566455125, 0, 0, 0]:=by
 apply udB 1048575 1843 13643 1844 5900 0 1843 0 1844 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAaw:affineMoments 1048575 1843 13643 15486 = ![25152714, 194751174618, 1044186206, 204211189753129872, 1997779365717352144578, 15947053086994477987, 15208310831548, 962478423090]:=by
 apply udB 1048575 1843 13643 13644 921 1 1842 2 1842 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1843 13643 15487 = ![25152714, 194751174618, 1044186206, 204211189753129872, 1997779365717352144578, 15947053086994477987, 15208310831548, 962478423090]:=by
 rw[show (15487:ℕ)=15486+1 by decide,momentsNext,uAaw]
 decide +kernel
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4557,1844,864,1339,446,13647,21023,22241277939,414911801,432982142,433059590,5936200000000000000,true,86902463664,2,⟨true,1334,7907940762,180,105,427980,13705761987,21611605597,0,0⟩,⟨true,1334,7907940762,180,105,427980,13705761987,36371421197,0,0⟩,25173736,194976877048,1045886374,204447855646713736,2000719384032409109728,15977953551125825779,15237779841648,964568495670,25152714,194751174618,1044186206,204211189753129872,1997779365717352144578,15947053086994477987,15208310831548,962478423090,31604920827,116854551475243,31590853883,116790411873667,31575751470,116713861816017,38711562654,154474917984327,38660563985,154205881093747,46038192459,196386478566955,45980524600,196062594776135,55146298934,252525663724305,55060596343,252003647488835⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16243475325 1844 16238232450 1843 17082157895 (-1728) 950 (-836) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3268064206393398792560) 10890481133047914 26152818902271268 13074821862988580 (-11505120250684678) 521569232051188 (-736118136020954) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3268226154556365533394) 10890480202397496 26152925545567814 13074929623863688 (-11504258086510768) 520686610928852 (-736156770910576) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3268359969117514710632) 10890441567507874 26153034247509062 13075038325804936 (-11504317847415968) 520739200525428 (-736079438225116) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-6536128405239537692626) 21780962240943114 52305637744140258 26149643695779708 (-23010240474797256) 1043138462897284 (-1472236270341740) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-6536452301565471174294) 21780960379642278 52305851030733350 26149859217529924 (-23008516146449436) 1041373220652612 (-1472313540120984) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-6536719930687769528770) 21780883109863034 52306068434615846 26150076621412420 (-23008635668259836) 1041478399845764 (-1472158874750064) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hv:0≤ n₃) (he:0≤ E) (hz:0≤ tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤ t)
  (row:300118000000≤1000000*t+1200595*(n₀+n₁)-1056418*n₃-67597*tau+47809*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.JetPrice77
namespace ProximityPrize.SubmissionBinaryLower.JetPrice78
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
private theorem uAmD:affineMoments 1048575 1444 13349 1445 = ![1044735, 1005731560, 0, 1054584467661220, 1142378624594016565, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAl9:affineMoments 1048575 1444 13349 13349 = ![18240063, 128190978088, 0, 134417841935029348, 1200482800762717982773, 0, 0, 0]:=by
 apply udB 1048575 1444 13349 1445 5952 0 1444 0 1445 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAmA:affineMoments 1048575 1444 13349 13350 = ![18241507, 128210254044, 0, 134438054219550202, 1200752614548786862819, 0, 0, 0]:=by
 rw[show (13350:ℕ)=13349+1 by decide,momentsNext,uAl9]
 decide +kernel
theorem ufc:affineMoments 1048575 1444 13349 14794 = ![19284075, 142629838050, 502343774, 149558068514995950, 1410001647007385734050, 7411961628693581179, 7068604699396, 362817660270]:=by
 apply udB 1048575 1444 13349 13350 722 1 1444 2 1442 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAay:affineMoments 1048575 1443 13345 1444 = ![1043290, 1003644980, 0, 1052396533081010, 1139219247060193325, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAav:affineMoments 1048575 1443 13345 13346 = ![18223827, 128045128802, 0, 134264908040270861, 1198843598253791729573, 0, 0, 0]:=by
 apply udB 1048575 1443 13345 1444 5951 0 1443 0 1444 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAaw:affineMoments 1048575 1443 13345 14788 = ![19264951, 142440229788, 501301206, 149359250055104523, 1407671805797085978350, 7394213355339029387, 7051678609360, 361814015290]:=by
 apply udB 1048575 1443 13345 13346 721 1 1442 2 1442 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1443 13345 14789 = ![19264951, 142440229788, 501301206, 149359250055104523, 1407671805797085978350, 7394213355339029387, 7051678609360, 361814015290]:=by
 rw[show (14789:ℕ)=14788+1 by decide,momentsNext,uAaw]
 decide +kernel
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4514,1444,800,1521,481,13349,19125, 20300229815, 402153653,389412440,389473088,5936200000000000000,true,66020662800,2,⟨true,1293,7217837944,180,108,427977,13284915442,20500656234,0,0⟩,⟨true,1293,7217837944,180,108,427977,13284915442,34359942042,0,0⟩,19284075,142629838050,502343774,149558068514995950,1410001647007385734050,7411961628693581179,7068604699396,362817660270,19264951,142440229788,501301206,149359250055104523,1407671805797085978350,7394213355339029387,7051678609360,361814015290,25232347025,88760569312195,25217442685,88698743250515,25205452613,88639929162735,31338115330,120200349435635,31292576693,119972752010735,35756107425,144694128808995,35705898628,144430590049017,46824744410,211856612889715,46746854908,211394278099017⟩
abbrev udx (q:ℕ) (G:ℤ) := _cfg.udx78 (2*G*JetTail78.rebate _cfg (_cfg.aux1*q)) q
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15511569975 1444 15506327100 1443 16686729679 (-1600) 1442 (-638) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-2316621200404819101614) 7501869058100848 18673860380837108 9335811718341884 (-7726099273693536) 537000822240388 (-405974530204482) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-2316688145738946330800) 7501868345297661 18673920473509690 9335872698279794 (-7725464010230602) 536158691184492 (-405993078349104) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-2316772396055860368382) 7501849797153039 18673982193535290 9335934418305394 (-7725519635403674) 536183302044700 (-405955943484844) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-4633242394861154576056) 15003738096936745 37347720713719702 18671623412709398 (-15452198527546470) 1074001643101268 (-811949059366396) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-4633376285529409034428) 15003736671330371 37347840899064866 18671745372585218 (-15450928000620602) 1072317380989476 (-811986155655640) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-4633544786163237109592) 15003699575041127 37347964339116066 18671868812636418 (-15451039250966746) 1072366602709892 (-811911885927120) = true := by decide +kernel
private theorem rebate1 (G:ℤ):2*G*JetTail78.rebate _cfg (_cfg.aux1*1)=179815088756160*G:=by
  change 2*G*(481*(481-1)*(389412440+1))=_; ring
private theorem rebate2 (G:ℤ):2*G*JetTail78.rebate _cfg (_cfg.aux1*2)=359630177050560*G:=by
  change 2*G*(481*(481-1)*(778824880+1))=_; ring
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau G:ℤ) (ng:0≤G)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hv:0≤ n₃) (he:0≤ E) (hz:0≤ tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤ t)
  (row:309000000000≤1000000*t+1244000*(n₀+n₁)-1030000*n₃-54200*tau+71000*E+23500*G):
  udx q G t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10,rebate1]; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20,rebate2]; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11,rebate1]; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21,rebate2]; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12,rebate1]; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22,rebate2]; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q (ubQ.ub2.free78 f).card ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 have same:ubQ.ub2.free78 f=(UgZCore.excTwo f).filter (JetTail78.discounted f):=by
  ext i
  simp only [ubQ.ub2.free78,UgZCore.excTwo,uc1.exceptions,Finset.mem_filter,JetTail78.discounted]
 rw[same] at pass
 exact JetTail78.apply78 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.JetPrice78
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
private theorem uB70 (t a b v e τ:ℤ)
  (an:0≤a) (bn:0≤b) (vn:0≤v) (d:τ≤t)
  (cash:1000000*t+1241726*(a+b)+71386*(e+v)≤308721632495+1098115*v+54409*τ)
  (up:2097163+11*v≤7*t+8*(a+b))
  (tg:¬ (962698*t+1283490*(a+b)+135650*(e+v)≤329695000000+1010960*v ∧
    932403*t+1200595*(a+b)+47809*(e+v)≤300118000000+1104227*v ∧
    945591*t+1241726*(a+b)+71386*(e+v)≤308721632495+1098115*v)):
  329695000000≤1000000*t+1283490*(a+b)-875310*v-37302*τ+135650*e ∨
  300118000000≤1000000*t+1200595*(a+b)-1056418*v-67597*τ+47809*e:=by
 by_contra! bad
 apply tg
 refine ⟨?_,?_,?_⟩ <;> linarith only[an,bn,vn,d,cash,bad.1,bad.2]
theorem uJet78 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤531379)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤322671000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (cap: ∀ i,f.k i≤3)
  (many:¬(945800*(f.WF-5242874)+1244000*(count f.k 0+count f.k 1)+71000*(exceptionalCount f+count f.k 3)+23500*(ubQ.ub2.free78 f).card≤309000000000+1101000*count f.k 3)):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have h:=window.height
 obtain ⟨den,_,red,_⟩:=uAmW f window.weightCap (by omega)
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 have row:309000000000≤1000000*((f.WF:ℤ)-5242874)+1244000*((count f.k 0:ℤ)+count f.k 1)-
   1030000*count f.k 3-54200*den.natDegree+71000*exceptionalCount f+
   23500*(ubQ.ub2.free78 f).card:=by omega
 have pass:=JetPrice78.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (ubQ.ub2.free78 f).card
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   JetPrice78.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
theorem uB72 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤531379)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤322671000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (cap: ∀ i,f.k i≤3)
  (up:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
  (many: ¬ ((962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(exceptionalCount f+count f.k 3)≤329695000000+1010960*count f.k 3 ∧
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(exceptionalCount f+count f.k 3)≤300118000000+1104227*count f.k 3 ∧
    945591*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)≤308721632495+1098115*count f.k 3))):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have h:=window.height
 obtain ⟨den,_,red,_⟩:=uAmW f window.weightCap (by omega)
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 by_cases cash:1000000*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)≤308721632495+1098115*count f.k 3+54409*den.natDegree
 case neg=>exact uBPl hq window plane tight42 native gap cap up den red cash
 have row:=uB70 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) den.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by exact_mod_cast cash) (by omega) (by omega)
 rcases row with row|row
 ·have pass:=Slope77.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Slope77.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=JetPrice77.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   JetPrice77.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailBridge47

section UnitTailFinish65
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
open ubQ.ub2 ucP ubY.ubh ucn
theorem uDhk {u₀ u₁:I→ K} {q:ℕ} {f:ucZ.Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i≤3):
  (tags47 d.D).card≤ exceptionalCount f+count f.k 3:=by
 have sub:tags47 d.D ⊆ uc1.exceptions f ∪ uc1.forced f:=by
  intro i hi
  obtain ⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact (d.slopeFibre i).mp ((uAB6 (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,upT (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.exceptional f)
 have e:B.filter (ueK.exceptional f)=uc1.exceptions f:=by
  unfold B uc1.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ ueK.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:exceptionalCount f=B.card-(regular f).card:=rfl
 change (tags47 d.D).card≤(uc1.exceptions f).card+count f.k 3 at this
 omega
def uAYD {D:ubN} (s:ubh D):Prop:=
 ∃f:Twin s,¬ ujH D ∧
 2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1) ∧
 1000*cost D+1300*(2*D.n0+D.n1)≤318949000+1197*D.n3∧D.gj 1≠0 ∧
 1000*cost D+1278*(2*D.n0+D.n1)≤317867000+1210*D.n3
theorem uCiC (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤531379)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤322671000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (s:ubh d.D) (ab:uAYD s):
  FamilyPayment u₀ u₁ q S P Az (uhT q)∨ui1 s:=by
 have ev:=uqZ window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 obtain ⟨t,ng,up,sh,mid,short41b⟩:=ab
 have tight:=uDhk d low.orderCap
 have wu:=up
 rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at wu
 norm_num[wY] at wu
 have wl:=window.lower
 by_cases sm:uAZU d.D
 ·by_cases flat:t.C0.derivative=0
  ·exact Or.inr ⟨t,flat,ng,up,sh,mid,sm⟩
  left
  have pay78:=t.pressure78 (algebraMap K (AlgebraicClosure K)) flat
  rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at pay78
  norm_num[wY] at pay78
  have pass:=Slope78.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
    Slope78.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 left
 have sm:=(not_and.mp sm) short41b
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at sm
 rcases uAFH hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid

 have ca:(f.WF:ℤ)-5242874+2*((count f.k 0:ℤ)+count f.k 1)≤531379:=by clear * - plane wl;omega
 have cb:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤289394:=by clear * - ev threeCount;omega
 have cc:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+count f.k 1)≤322671000+1145*(count f.k 3:ℤ):=by clear * - tight42 wl;omega
 have cd:(f.WF:ℤ)-5242874≤428621:=by clear * - upper;omega
 have ce:(den.natDegree:ℤ)≤(f.WF:ℤ)-5242874:=by clear * - w;omega
 have cf:(three f).card≤96465:=by clear * - cb threeCount;omega
 have cg:5939999900000000000*q+2097152*(42*q)≤uhT q:=by
  unfold uhT escapeReserve denominatorReserve
  clear * - hq;omega
 by_cases small0:1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ)<295752000000
 case neg=>
  have row:295752000000≤1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ):=le_of_not_gt small0
  have pass:=u51.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   u51.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases small1:1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ)<301744535034
 case neg=>
  have row:301744535034≤1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ):=le_of_not_gt small1
  have pass:=uAY0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   uAY0.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases hotRow75:1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(exceptionalCount f:ℤ)<301797038878
 case neg=>
  have row:301797038878≤1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(exceptionalCount f:ℤ):=le_of_not_gt hotRow75
  have pass:=HotPrice75.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   HotPrice75.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases direct76:1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(exceptionalCount f:ℤ)<295098694659
 case neg=>
  have row:295098694659≤1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(exceptionalCount f:ℤ):=le_of_not_gt direct76
  have pass:=Direct76.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Direct76.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases tagRow76:1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ)<443453499778
 case neg=>
  have row:443453499778≤1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ):=le_of_not_gt tagRow76
  have pass:=Tag76.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Tag76.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 -- Price the residual low-site case before keeping a flat pencil.
 by_cases uzP:1000000*((f.WF:ℤ)-5242874)+2297518*(count f.k 0:ℤ)+1148640*(count f.k 1:ℤ)-
   1098530*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<287414*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))≤317867000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at sh
   norm_num[wY] at sh
   clear * - sh wl;omega
  have pass:=uAQ0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uzP)
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   uAQ0.ugZ hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)≤uhT q:=by clear * - cg;omega
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg72⟩
 by_cases uz75:1000000*((f.WF:ℤ)-5242874)+2254000*(count f.k 0:ℤ)+1127000*(count f.k 1:ℤ)-
   1068800*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<287919*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))≤317867000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at sh
   norm_num[wY] at sh
   clear * - sh wl;omega
  have pass:=MuAb75.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uz75)
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   MuAb75.ugZ hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)≤uhT q:=by clear * - cg;omega
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg72⟩
 have small2:¬(1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ)<298642813751):=by
  intro fin
  apply sm
  have hit:(↑(tags47 d.D).card:ℤ)≤(↑(exceptionalCount f):ℤ)+count f.k 3:=by exact_mod_cast tight
  exact ⟨by linarith only [hit,small0],by linarith only [hit,small1],by linarith only [hit,fin],uzP,uz75,by linarith only [hit,hotRow75],by linarith only [hit,tagRow76],by linarith only [hit,direct76]⟩
 have row:298642813751≤1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ):=le_of_not_gt small2
 have pass:=uAY1.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce saved row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAY1.ugZ hq f window cap upper cf den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailFinish65
