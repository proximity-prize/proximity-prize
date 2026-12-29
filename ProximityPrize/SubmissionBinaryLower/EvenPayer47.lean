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
 ⟨true,844,10728652616,178,152,428093,8669352400,(if q=1 then 19395907864 else 34458245017),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5777 27897 29839227947 220725406 q (684632456*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA50:rankKerD 5777 2708=72528182913∧localMoment 5777 2708=350392814612307:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5z:rankKerD 5777 2707=72506782245∧localMoment 5777 2707=350260959536331:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5y:rankKerD 5776 2707=72479165068∧localMoment 5776 2707=350080268410973:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA51:rankKerD 5778 2708=72555814353∧localMoment 5778 2708=350573635064295:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7L:rankKerD 7013 2708=110815059663∧localMoment 7013 2708=625065462059395:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7K:rankKerD 7011 2707=110712581588∧localMoment 7011 2707=624299695627903:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7W:rankKerD 7201 2708=117363727865∧localMoment 7201 2708=676507771640787:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7S:rankKerD 7198 2707=117221733127∧localMoment 7198 2707=675413475527459:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5777, 2708, 1236, 1424, 1, 17065, 27897, 29839227947, 220725406, 684518720, 684632456, 5936200000000000000, false, 0, 3,
   ⟨true,844,10728652616,178,152,428093,8669352400,19395907864,0,0⟩, ⟨true,844,10728652616,178,152,428093,8669352400,34458245017,0,0⟩,
   46223261, 456974711928, 3311579350, 479172195985160888, 5943211991846914585290, 63959720681942614735, 60996807483820, 4484705876070,
   46195365, 456583436686, 3307912718, 478761914609142631, 5936658209677536087568, 63873294814609699375, 60914385265800, 4478086384002,
   72528182913, 350392814612307, 72506782245, 350260959536331, 72479165068, 350080268410973, 72555814353, 350573635064295, 72479165068, 350080268410973, 110815059663, 625065462059395, 110712581588, 624299695627903, 117363727865, 676507771640787, 117221733127, 675413475527459⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uA50, uA5z, uA5y, uA51, uA5y, uA7L, uA7K, uA7W, uA7S⟩
private theorem _aw : _cfg.checkAW 20733473475 2708 20728230600 2707 22247338023 (-2472) 376 (-2470) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9241302030139036720276) 31621135351514654 75610229593058300 37801641896139552 (-35103034399022804) 4299968013830 (-2509812364363242) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9241807994360127585184) 31621133642286149 75610561190292618 37801975537044968 (-35101143825371514) 4633063361572 (-2509934757133808) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9242270120677009154198) 31621011249515583 75610896555121866 37802310901874216 (-35101194835555898) 4968156860052 (-2509689835927292) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-18482604046779683446292) 63242270656833943 151220459075658722 75603283737055580 (-70206068746763154) 8599936022060 (-5019624725059852) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-18483615975221865176108) 63242267238376933 151221122270127358 75603951018866412 (-70202287599460574) 9266126717544 (-5019869510600984) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-18484540227855628314136) 63242022452835801 151221792999785854 75604621748524908 (-70202389619829342) 9936313714504 (-5019379668187952) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:292608*1000000≤1000000*t+2387812*n₀+1193814*n₁-1107063*n₃-79247*tau):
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
end
end ProximityPrize.SubmissionBinaryLower.uAYV
