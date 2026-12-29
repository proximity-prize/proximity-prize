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
 uel' (by decide +kernel)
private theorem uDby:affineMoments 1048575 2708 17065 17065 = ![42553921,391045845478,0,410040841470510838,4699525706372468867305,0,0,0]:=udB_m uDcM (by decide +kernel)
private theorem uDbz:affineMoments 1048575 2708 17065 17066 = ![42556629,391092057498,0,410089298235717060,4700352621070713045735,0,0,0]:=udB_s uDby (by decide +kernel)
theorem ufc:affineMoments 1048575 2708 17065 19774 = ![46223261,456974711928,3311579350,479172195985160888,5943211991846914585290,63959720681942614735,60996807483820,4484705876070]:=udB_t uDbz (by decide +kernel)
private theorem uBe8:affineMoments 1048575 2707 17061 2708 = ![3667986,6619492068,0,6941030585457066,14093762603770572513,0,0,0]:=
 uel' (by decide +kernel)
private theorem uBef:affineMoments 1048575 2707 17061 17062 = ![42531441,390765316604,0,409746685956320993,4695316098817136422275,0,0,0]:=udB_m uBe8 (by decide +kernel)
private theorem uBes:affineMoments 1048575 2707 17061 19768 = ![46195365,456583436686,3307912718,478761914609142631,5936658209677536087568,63873294814609699375,60914385265800,4478086384002]:=udB_t uBef (by decide +kernel)
theorem ufa:affineMoments 1048575 2707 17061 19769 = ![46195365,456583436686,3307912718,478761914609142631,5936658209677536087568,63873294814609699375,60914385265800,4478086384002]:=udB_s uBes (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,805,10728652616,178,159,428006,8281919259,(if q=1 then 19008474723 else 33877095305),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5777 27897 29839227947 220725406 q (684632456*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA50:rankKerD 5777 2708=72528182913/\localMoment 5777 2708=350392814612307:=
 ubt.ubs' (by decide +kernel)
theorem uA5z:rankKerD 5777 2707=72506782245/\localMoment 5777 2707=350260959536331:=
 ubt.ubs' (by decide +kernel)
theorem uA5y:rankKerD 5776 2707=72479165068/\localMoment 5776 2707=350080268410973:=
 ubt.ubs' (by decide +kernel)
theorem uA51:rankKerD 5778 2708=72555814353/\localMoment 5778 2708=350573635064295:=
 ubt.ubs' (by decide +kernel)
theorem uA7L:rankKerD 7013 2708=110815059663/\localMoment 7013 2708=625065462059395:=
 ubt.ubs' (by decide +kernel)
theorem uA7K:rankKerD 7011 2707=110712581588/\localMoment 7011 2707=624299695627903:=
 ubt.ubs' (by decide +kernel)
theorem uA7W:rankKerD 7201 2708=117363727865/\localMoment 7201 2708=676507771640787:=
 ubt.ubs' (by decide +kernel)
theorem uA7S:rankKerD 7198 2707=117221733127/\localMoment 7198 2707=675413475527459:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5777,2708,1236,1424,1,17065,27897,29847091895,222979927,709317565,709431301,5936200000000000000,false,0,3,⟨true,805,10731480237,178,159,428006,8366325686,19095708771,0,0⟩,⟨true,805,10731480237,178,159,428006,8366325686,34009360203,0,0⟩,46223261,456974711928,3311579350,479172195985160888,5943211991846914585290,63959720681942614735,60996807483820,4484705876070,46195365,456583436686,3307912718,478761914609142631,5936658209677536087568,63873294814609699375,60914385265800,4478086384002,72528182913,350392814612307,72506782245,350260959536331,72479165068,350080268410973,72555814353,350573635064295,72479165068,350080268410973,110815059663,625065462059395,110712581588,624299695627903,117363727865,676507771640787,117221733127,675413475527459⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, uA50, uA5z, uA5y, uA51, uA5y, uA7L, uA7K, uA7W, uA7S⟩
private theorem _aw : _cfg.checkAW 20733473475 2708 20728230600 2707 22246413703 (-2472) 376 (-2470) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9594335996555240976056) 32766727047868079 78349457388609210 39171121508169332 (-36374780026988434) 4438841545830 (-2600740603003282) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9594843540650423582564) 32766725338639574 78349788985843528 39171455149074748 (-36372889453337144) 4771936893572 (-2600862995773848) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9595305541569077412698) 32766602945869008 78350124350672776 39171790513903996 (-36372940463521528) 5107030392052 (-2600618074567332) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-19188671979586307127132) 65533454049540793 156698914666760542 78342242961115140 (-72749560002694414) 8877683086060 (-5201481202339932) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-19189687067776672340148) 65533450631083783 156699577861229178 78342910242925972 (-72745778855391834) 9543873781544 (-5201725987881064) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-19190611069613980000416) 65533205845542651 156700248590887674 78343580972584468 (-72745880875760602) 10214060778504 (-5201236145468032) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295232*1000000)
  (row:293169*1000000<=1000000*t+2387812*n₀+1193814*n₁-1107063*n₃-79247*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAYV
