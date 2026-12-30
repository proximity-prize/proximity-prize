import ProximityPrize.SubmissionBinaryLower.TailPayer47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAYV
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
private theorem uDcM:affineMoments 1048575 2708 17065 2709 = ![3670695,6626828040,0,6948722898628980,14114593387840115625,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDby:affineMoments 1048575 2708 17065 17065 = ![42553921,391045845478,0,410040841470510838,4699525706372468867305,0,0,0]:=by
 apply udB 1048575 2708 17065 2709 7178 0 2708 0 2709 0 0 (by decide) _ _ uDcM
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbz:affineMoments 1048575 2708 17065 17066 = ![42556629,391092057498,0,410089298235717060,4700352621070713045735,0,0,0]:=by
 rw[show (17066:ℕ)=17065+1 by decide,momentsNext,uDby]
 decide +kernel
theorem ufc:affineMoments 1048575 2708 17065 19774 = ![46223261,456974711928,3311579350,479172195985160888,5943211991846914585290,63959720681942614735,60996807483820,4484705876070]:=by
 apply udB 1048575 2708 17065 17066 1354 1 2708 2 2706 2 (-2) (by decide) _ _ uDbz
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBe8:affineMoments 1048575 2707 17061 2708 = ![3667986,6619492068,0,6941030585457066,14093762603770572513,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBef:affineMoments 1048575 2707 17061 17062 = ![42531441,390765316604,0,409746685956320993,4695316098817136422275,0,0,0]:=by
 apply udB 1048575 2707 17061 2708 7177 0 2707 0 2708 0 0 (by decide) _ _ uBe8
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBes:affineMoments 1048575 2707 17061 19768 = ![46195365,456583436686,3307912718,478761914609142631,5936658209677536087568,63873294814609699375,60914385265800,4478086384002]:=by
 apply udB 1048575 2707 17061 17062 1353 1 2706 2 2706 2 (-2) (by decide) _ _ uBef
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2707 17061 19769 = ![46195365,456583436686,3307912718,478761914609142631,5936658209677536087568,63873294814609699375,60914385265800,4478086384002]:=by
 rw[show (19769:ℕ)=19768+1 by decide,momentsNext,uBes]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,720,10728652616,178,175,427910,7394839185,(if q=1 then 18121394649 else 32546475194),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5777 27897 29839227947 223594837 q (684632456*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5768,2708,1170,1411,0,17065,27897,29825841235,225299344,796466776,796580512,5936200000000000000,true,201184118655,3,⟨true,725,10604691821,180,174,427911,7451068092,18053662761,0,0⟩,⟨true,725,10604691821,180,174,427911,7451068092,32382896940,0,0⟩,46223261,456974711928,3311579350,479172195985160888,5943211991846914585290,63959720681942614735,60996807483820,4484705876070,46195365,456583436686,3307912718,478761914609142631,5936658209677536087568,63873294814609699375,60914385265800,4478086384002,72279743718,348768245705145,72258422592,348636990445269,72230854150,348456861916751,72279743718,348768245705145,72203291123,348276795844843,108255984213,605296630112895,108155161688,604549492670053,116587502910,670346855156735,116446122368,669259971929173⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 20733473475 2708 20728230600 2707 21942085439 (-2340) 482 (-2340) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10791832803516288437452) 36792616659475094 87820090692495524 43905754931934112 (-40725699100760278) 44781600240 (-2920284688830634) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10792311247374033182848) 36792614950246589 87820404375695808 43906070655199104 (-40723831864502308) 362544529230 (-2920407081601200) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10792731961481889399606) 36792492557476023 87820721832694368 43906388112197664 (-40723897255217396) 680001527790 (-2920162160394684) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-21583665593483587026372) 73585233272754823 175640181274728110 87811509808742170 (-81451398150387174) 89563200480 (-5840569373994636) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-21584622481199076517164) 73585229854297813 175640808641128678 87812141255272154 (-81447663677871234) 725089058460 (-5840814159535768) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-21585463909414788950680) 73584985068756681 175641443555125798 87812776169269274 (-81447794459301410) 1360003055580 (-5840324317122736) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295738*1000000)
  (row:293410*1000000≤1000000*t+2387812*n₀+1193814*n₁-1107063*n₃-79247*tau):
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
end ProximityPrize.SubmissionBinaryLower.uAYV
