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
 uel' (by decide +kernel)
private theorem uDbp:affineMoments 1048575 2576 16679 16679 = ![39655556,355508249060,0,372777012616954348,4174259983413442345196,0,0,0]:=udB_m uDcH (by decide +kernel)
private theorem uDbq:affineMoments 1048575 2576 16679 16680 = ![39658132,355551214164,0,372822064747564548,4175011407899889870996,0,0,0]:=udB_s uDbp (by decide +kernel)
theorem ufc:affineMoments 1048575 2576 16679 19256 = ![42976020,413740886460,2850618344,433838294677422660,5246406776695302299400,53705669795308978356,51217772026176,3672308666600]:=udB_t uDbq (by decide +kernel)
private theorem uBe2:affineMoments 1048575 2575 16675 2576 = ![3319176,5697918800,0,5974692356750600,11540118287063783900,0,0,0]:=
 uel' (by decide +kernel)
private theorem uBeX:affineMoments 1048575 2575 16675 16676 = ![39633726,355243623350,0,372499532759360600,4170391035605795150150,0,0,0]:=udB_m uBe2 (by decide +kernel)
private theorem uBem:affineMoments 1048575 2575 16675 19250 = ![42949038,413373751406,2847300456,433453326094395200,5240425264995345274850,53629725527848169700,51145345851600,3666610747800]:=udB_t uBeX (by decide +kernel)
theorem ufa:affineMoments 1048575 2575 16675 19251 = ![42949038,413373751406,2847300456,433453326094395200,5240425264995345274850,53629725527848169700,51145345851600,3666610747800]:=udB_s uBem (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,766,11143020147,165,164,428001,7880229604,(if q=1 then 19021152599 else 34103293767),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5605 26983 28728292899 209993806 q (719535921*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5o:rankKerD 5605 2576=65202807615/\localMoment 5605 2576=304310361095900:=
 ubt.ubs' (by decide +kernel)
theorem uA5n:rankKerD 5605 2575=65182507865/\localMoment 5605 2575=304190109804940:=
 ubt.ubs' (by decide +kernel)
theorem uA5m:rankKerD 5604 2575=65156953110/\localMoment 5604 2575=304028311414920:=
 ubt.ubs' (by decide +kernel)
theorem uA5p:rankKerD 5606 2576=65228376157/\localMoment 5606 2576=304472280074466:=
 ubt.ubs' (by decide +kernel)
theorem uA63:rankKerD 6820 2576=100068949410/\localMoment 6820 2576=546724820074400:=
 ubt.ubs' (by decide +kernel)
theorem uA62:rankKerD 6818 2575=99973060621/\localMoment 6818 2575=546031443620138:=
 ubt.ubs' (by decide +kernel)
theorem uA7N:rankKerD 7065 2576=108021184645/\localMoment 7065 2576=607581586572900:=
 ubt.ubs' (by decide +kernel)
theorem uA7M:rankKerD 7062 2575=107886936003/\localMoment 7062 2575=606572619752022:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5605,2576,1215,1460,1,16679,26983,28735997803,212138767,745490905,745599097,5936200000000000000,false,0,3,⟨true,766,11146070550,165,164,428001,7960535183,19104508581,0,0⟩,⟨true,766,11146070550,165,164,428001,7960535183,34229852955,0,0⟩,42976020,413740886460,2850618344,433838294677422660,5246406776695302299400,53705669795308978356,51217772026176,3672308666600,42949038,413373751406,2847300456,433453326094395200,5240425264995345274850,53629725527848169700,51145345851600,3666610747800,65202807615,304310361095900,65182507865,304190109804940,65156953110,304028311414920,65228376157,304472280074466,65156953110,304028311414920,100068949410,546724820074400,99973060621,546031443620138,108021184645,607581586572900,107886936003,606572619752022⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, uA5o, uA5n, uA5m, uA5p, uA5m, uA63, uA62, uA7N, uA7M⟩
private theorem _aw : _cfg.checkAW 20190311625 2576 20185068750 2575 21650334759 (-2430) 490 (-2428) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9406293120152527840202) 32017703661951832 76195455513560984 38094104450772514 (-34964044520595104) 4741557357030 (-2473397141454232) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9406766560613235427088) 32017702072837426 76195750350191148 38094401178454548 (-34962269597581632) 5037791187188 (-2473502491571104) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9407166795278639474632) 32017596722720554 76196048661501228 38094699489764628 (-34962329750891072) 5335856973556 (-2473291668575504) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-18812586227689203566782) 64035407280954626 152390910924913250 76188208850445820 (-69928088994288582) 9483114708280 (-4946794279590576) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-18813533108610618740554) 64035404102725814 152391500598173578 76188802305809888 (-69924539148261638) 10075582368596 (-4947004979824320) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-18814333577941426835642) 64035193402492070 152392097220793738 76189398928430048 (-69924659454880518) 10671713941332 (-4946583333833120) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295232*1000000)
  (row:294072*1000000<=1000000*t+2377302*n₀+1188543*n₁-1089606*n₃-77161*tau):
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
end ProximityPrize.SubmissionBinaryLower.uAYl
