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
 ⟨true,803,11143020147,165,157,428088,8248866776,(if q=1 then 19389789771 else 34656249524),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5605 26983 28728292899 209993806 q (719535921*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5o:rankKerD 5605 2576=65202807615∧localMoment 5605 2576=304310361095900:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5n:rankKerD 5605 2575=65182507865∧localMoment 5605 2575=304190109804940:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5m:rankKerD 5604 2575=65156953110∧localMoment 5604 2575=304028311414920:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5p:rankKerD 5606 2576=65228376157∧localMoment 5606 2576=304472280074466:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA63:rankKerD 6820 2576=100068949410∧localMoment 6820 2576=546724820074400:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA62:rankKerD 6818 2575=99973060621∧localMoment 6818 2575=546031443620138:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7N:rankKerD 7065 2576=108021184645∧localMoment 7065 2576=607581586572900:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7M:rankKerD 7062 2575=107886936003∧localMoment 7062 2575=606572619752022:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5605, 2576, 1215, 1460, 1, 16679, 26983, 28728292899, 209993806, 719427729, 719535921, 5936200000000000000, false, 0, 3,
   ⟨true,803,11143020147,165,157,428088,8248866776,19389789771,0,0⟩, ⟨true,803,11143020147,165,157,428088,8248866776,34656249524,0,0⟩,
   42976020, 413740886460, 2850618344, 433838294677422660, 5246406776695302299400, 53705669795308978356, 51217772026176, 3672308666600,
   42949038, 413373751406, 2847300456, 433453326094395200, 5240425264995345274850, 53629725527848169700, 51145345851600, 3666610747800,
   65202807615, 304310361095900, 65182507865, 304190109804940, 65156953110, 304028311414920, 65228376157, 304472280074466, 65156953110, 304028311414920, 100068949410, 546724820074400, 99973060621, 546031443620138, 108021184645, 607581586572900, 107886936003, 606572619752022⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uA5o, uA5n, uA5m, uA5p, uA5m, uA63, uA62, uA7N, uA7M⟩
private theorem _aw : _cfg.checkAW 20190311625 2576 20185068750 2575 21651231559 (-2430) 490 (-2428) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9060075760795516443930) 30898315325527144 73531571707592616 36762296799207906 (-33741639187470928) 4590912199750 (-2386922442561944) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9060547776138424730016) 30898313736412738 73531866544222780 36762593526889940 (-33739864264457456) 4887146029908 (-2387027792678816) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9060948120896661238360) 30898208386295866 73532164855532860 36762891838200020 (-33739924417766896) 5185211816276 (-2386816969683216) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-18120151508999378231838) 61796630608105250 147063143312976514 73524593547316604 (-67483278328040230) 9181824393720 (-4773844881806000) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-18121095539685194804010) 61796627429876438 147063732986236842 73525187002680672 (-67479728482013286) 9774292054036 (-4774055582039744) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-18121896229201667820698) 61796416729642694 147064329608857002 73525783625300832 (-67479848788632166) 10370423626772 (-4773633936048544) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:293507*1000000≤1000000*t+2377302*n₀+1188543*n₁-1089606*n₃-77161*tau):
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
end ProximityPrize.SubmissionBinaryLower.uAYl
