import ProximityPrize.SubmissionBinaryLower.TailCapture49
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAY0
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
private theorem uAPf:affineMoments 1048575 1864 14759 1865 = ![1740045,2162295920,0,2267328363166040,3170291883796915430,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAPd:affineMoments 1048575 1864 14759 14759 = ![25780908,201977931968,0,211788986532121928,2093865388849387646738,0,0,0]:=udB_m uAPf (by decide +kernel)
private theorem uAPe:affineMoments 1048575 1864 14759 14760 = ![25782772,202005442744,0,211817833642329812,2094291143348945806694,0,0,0]:=udB_s uAPd (by decide +kernel)
theorem ufc:affineMoments 1048575 1864 14759 16624 = ![27520020,228725764380,1080278404,239836092742978020,2525586937050600865080,17774307635188156514,16950918289376,1007089324740]:=udB_t uAPe (by decide +kernel)
private theorem uAEG:affineMoments 1048575 1863 14755 1864 = ![1738180,2158819560,0,2263683140717220,3163497189152314950,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAEE:affineMoments 1048575 1863 14755 14756 = ![25762422,201788261682,0,211590103041216396,2091467491893371684148,0,0,0]:=udB_m uAEG (by decide +kernel)
private theorem uAEF:affineMoments 1048575 1863 14755 16618 = ![27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180]:=udB_t uAEE (by decide +kernel)
theorem ufa:affineMoments 1048575 1863 14755 16619 = ![27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180]:=udB_s uAEF (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1525,10859053056,140,90,428075,15694691438,(if q=1 then 26551647342 else 45257042849),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5037 22215 23754280101 418791038 q (361491875*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 5037 1864=39638506107/\localMoment 5037 1864=159361127170938:=
 ubt.ubs' (by decide +kernel)
theorem u0V:rankKerD 5037 1863=39620782353/\localMoment 5037 1863=159274843054762:=
 ubt.ubs' (by decide +kernel)
theorem u0U:rankKerD 5036 1863=39603745770/\localMoment 5036 1863=159180300999082:=
 ubt.ubs' (by decide +kernel)
theorem u0Y:rankKerD 5510 1864=48118717825/\localMoment 5510 1864=208446235468460:=
 ubt.ubs' (by decide +kernel)
theorem u0X:rankKerD 5508 1863=48059291358/\localMoment 5508 1863=208107399238290:=
 ubt.ubs' (by decide +kernel)
theorem u0a:rankKerD 5826 1864=54249009279/\localMoment 5826 1864=246312975717720:=
 ubt.ubs' (by decide +kernel)
theorem u0Z:rankKerD 5824 1863=54184233880/\localMoment 5824 1863=245927133037110:=
 ubt.ubs' (by decide +kernel)
theorem u0c:rankKerD 6119 1864=60265804420/\localMoment 6119 1864=285295062436730:=
 ubt.ubs' (by decide +kernel)
theorem u0b:rankKerD 6116 1863=60174829230/\localMoment 6116 1863=284722793514802:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5037,1864,790,1082,473,14759,22215,23760530063,423593343,374045500,374123788,5939999900000000000,false,0,2,⟨true,1525,10861929151,140,90,428075,15874454670,26734286669,0,0⟩,⟨true,1525,10861929151,140,90,428075,15874454670,45532439899,0,0⟩,27520020,228725764380,1080278404,239836092742978020,2525586937050600865080,17774307635188156514,16950918289376,1007089324740,27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180,39638506107,159361127170938,39620782353,159274843054762,39603745770,159180300999082,48118717825,208446235468460,48059291358,208107399238290,54268999982,246439569928258,54204207339,246053572503026,60265804420,285295062436730,60174829230,284722793514802⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, u0W, u0V, u0U, u0Y, u0X, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), u0c, u0b⟩
private theorem _aw : _cfg.checkAW 17430462225 1864 17425219350 1863 18190178919 (-1580) 584 (-634) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3096426595831970531092) 10285202011788018 25486855064365386 12742129871716410 (-11330592242496744) 496015698349266 (-649783078199612) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3096516993373089882666) 10285200994369196 25486954271080550 12742230339138716 (-11329812340919670) 494948826679616 (-649822984222384) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3096649549268551126118) 10285161088346424 25487055830598630 12742331898656796 (-11329849879374454) 494989579043200 (-649743107898664) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-6192853183387525583938) 20570403996078230 50973710060591894 25484259709367108 (-22661184454700590) 992031395372240 (-1299566154661976) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-6193033978469764287086) 20570401961240586 50973908474022222 25484460644211720 (-22659624651546442) 989897652032940 (-1299645966707520) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-6193299090260686773990) 20570322149195042 50974111593058382 25484663763247880 (-22659699728456010) 989979156760108 (-1299486214060080) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295232*1000000)
  (row:301328810065<=1000000*t+2475327*n₀+1237537*n₁-1099190*n₃-63112*tau+48622*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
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
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAY0
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.HotPrice75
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
private theorem uAPf:affineMoments 1048575 1864 14763 1865 = ![1740045,2162295920,0,2267328363166040,3170291883796915430,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAPd:affineMoments 1048575 1864 14763 14763 = ![25788366,202088015778,0,211904417656243686,2095569209982239685558,0,0,0]:=udB_m uAPf (by decide +kernel)
private theorem uAPe:affineMoments 1048575 1864 14763 14764 = ![25790230,202115534010,0,211933272584626770,2095995195289959154650,0,0,0]:=udB_s uAPd (by decide +kernel)
theorem ufc:affineMoments 1048575 1864 14763 16628 = ![27527478,228842804638,1080278404,239958818224561378,2527515164219211826268,17778838646898053714,16955239402992,1007089324740]:=udB_t uAPe (by decide +kernel)
private theorem uAEG:affineMoments 1048575 1863 14759 1864 = ![1738180,2158819560,0,2263683140717220,3163497189152314950,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAEE:affineMoments 1048575 1863 14759 14760 = ![25769876,201898264088,0,211705448807146308,2093169707059326801750,0,0,0]:=udB_m uAEG (by decide +kernel)
private theorem uAEF:affineMoments 1048575 1863 14759 16622 = ![27505260,228589337700,1078541156,239693039164502280,2523983711589416989260,17745158445873396762,16923119426584,1004930505180]:=udB_t uAEE (by decide +kernel)
theorem ufa:affineMoments 1048575 1863 14759 16623 = ![27505260,228589337700,1078541156,239693039164502280,2523983711589416989260,17745158445873396762,16923119426584,1004930505180]:=udB_s uAEF (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1525,10809080920,140,90,428075,15694691021,(if q=1 then 26501674789 else 45157097743),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5000 22219 23644995421 418791038 q (361491950*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 5000 1864=39010332280/\localMoment 5000 1864=155886149937590:=
 ubt.ubs' (by decide +kernel)
theorem u0V:rankKerD 5000 1863=38992910964/\localMoment 5000 1863=155801729614126:=
 ubt.ubs' (by decide +kernel)
theorem u0U:rankKerD 4999 1863=38976012280/\localMoment 4999 1863=155708571512810:=
 ubt.ubs' (by decide +kernel)
theorem u0Y:rankKerD 5473 1864=47425282769/\localMoment 5473 1864=204285362718322:=
 ubt.ubs' (by decide +kernel)
theorem u0X:rankKerD 5471 1863=47366469540/\localMoment 5471 1863=203951786689722:=
 ubt.ubs' (by decide +kernel)
theorem u0a:rankKerD 5826 1864=54249009279/\localMoment 5826 1864=246312975717720:=
 ubt.ubs' (by decide +kernel)
theorem u0Z:rankKerD 5824 1863=54184233880/\localMoment 5824 1863=245927133037110:=
 ubt.ubs' (by decide +kernel)
theorem u0c:rankKerD 6082 1864=59488343807/\localMoment 6082 1864=280160165429848:=
 ubt.ubs' (by decide +kernel)
theorem u0b:rankKerD 6079 1863=59398164820/\localMoment 6079 1863=279595696852730:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5000,1864,826,1082,473,14763,22219,23651251303,423593343,374045579,374123867,5939999900000000000,false,0,2,⟨true,1525,10811957014,140,90,428075,15874454253,26684314115,0,0⟩,⟨true,1525,10811957014,140,90,428075,15874454253,45432494791,0,0⟩,27527478,228842804638,1080278404,239958818224561378,2527515164219211826268,17778838646898053714,16955239402992,1007089324740,27505260,228589337700,1078541156,239693039164502280,2523983711589416989260,17745158445873396762,16923119426584,1004930505180,39010332280,155886149937590,38992910964,155801729614126,38976012280,155708571512810,47425282769,204285362718322,47366469540,203951786689722,54249009279,246312975717720,54184233880,245927133037110,59488343807,280160165429848,59398164820,279595696852730⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, u0W, u0V, u0U, u0Y, u0X, u0a, u0Z, u0c, u0b⟩
private theorem _aw : _cfg.checkAW 17434656525 1864 17429413650 1863 18231895103 (-1652) 512 (-706) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3098336617860697084864) 10287992202886800 25280554014671044 12638984383827076 (-11164292611093040) 523625248076368 (-649783208493212) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3098450991772605124516) 10287991185192180 25280657878778524 12639089498437172 (-11163496444613224) 522567773836992 (-649823114515984) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3098585959506329971552) 10287951279169408 25280764066325276 12639195685983924 (-11163529355039336) 522613154229248 (-649743238192264) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-6196673227439913317682) 20575984378268340 50561107961754806 25277968733864238 (-22328585192337772) 1047250494752656 (-1299566415249176) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-6196901975263729396986) 20575982342879100 50561315689969766 25278178963084430 (-22326992859378140) 1045135546273904 (-1299646227294720) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-6197171910731179091058) 20575902530833556 50561528065063270 25278391338177934 (-22327058680230364) 1045226307058416 (-1299486474647280) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295232*1000000)
  (row:301189647058<=1000000*t+2457319*n₀+1228544*n₁-1085106*n₃-63156*tau+50796*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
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
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.HotPrice75
namespace ProximityPrize.SubmissionBinaryLower.Tag76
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
private theorem uAPf:affineMoments 1048575 700 26701 701 = ![246051,114823800,0,120401308673100,63240787380545775,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAPd:affineMoments 1048575 700 26701 26701 = ![18459051,249642036800,0,261768392310148100,4660608534715621145775,0,0,0]:=udB_m uAPf (by decide +kernel)
private theorem uAPe:affineMoments 1048575 700 26701 26702 = ![18459751,249660727500,0,261787990910655950,4661131836947781248625,0,0,0]:=udB_s uAPd (by decide +kernel)
theorem ufc:affineMoments 1048575 700 26701 27402 = ![18704751,256259761550,57289050,268707572925301250,4847516615312964880950,1625018992139477025,1549740383100,20065459050]:=udB_t uAPe (by decide +kernel)
private theorem uAEG:affineMoments 1048575 699 26697 700 = ![245350,114333100,0,119886773165950,62880612525540775,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAEE:affineMoments 1048575 699 26697 26698 = ![18430951,249229794898,0,261336125776679401,4652386814380387189723,0,0,0]:=udB_m uAEG (by decide +kernel)
private theorem uAEF:affineMoments 1048575 699 26697 27396 = ![18675251,255808916048,57044050,268234827622696851,4838179257898873284398,1617800335358232025,1542856128800,19951125950]:=udB_t uAEE (by decide +kernel)
theorem ufa:affineMoments 1048575 699 26697 27397 = ![18675251,255808916048,57044050,268234827622696851,4838179257898873284398,1617800335358232025,1542856128800,19951125950]:=udB_s uAEF (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,2824,10840634591,184,62,428103,29112496373,(if q=1 then 39951033812 else 65346927460),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 9196 29501 31167047139 777292650 q (194843380*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 9196 700=57046144156/\localMoment 9196 700=363185407144355:=
 ubt.ubs' (by decide +kernel)
theorem u0V:rankKerD 9196 699=56967761094/\localMoment 9196 699=362666895283695:=
 ubt.ubs' (by decide +kernel)
theorem u0U:rankKerD 9195 699=56955140540/\localMoment 9195 699=362548599488265:=
 ubt.ubs' (by decide +kernel)
theorem u0Y:rankKerD 10471 700=74299551256/\localMoment 10471 700=536156427623705:=
 ubt.ubs' (by decide +kernel)
theorem u0X:rankKerD 10469 699=74168176835/\localMoment 10469 699=535084270466845:=
 ubt.ubs' (by decide +kernel)
theorem u0a:rankKerD 9517 700=61175426203/\localMoment 9517 700=402559764104357:=
 ubt.ubs' (by decide +kernel)
theorem u0Z:rankKerD 9515 699=61065122780/\localMoment 9515 699=401731671901705:=
 ubt.ubs' (by decide +kernel)
theorem u0c:rankKerD 13296 700=120641229806/\localMoment 13296 700=1097703717070255:=
 ubt.ubs' (by decide +kernel)
theorem u0b:rankKerD 13293 699=120418430279/\localMoment 13293 699=1095394846706237:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨9196,700,321,4100,1275,26701,29501,31176408479,786648199,201510731,201540131,5939999900000000000,false,0,2,⟨true,2824,10843917090,184,62,428103,29462676897,40304496835,0,0⟩,⟨true,2824,10843917090,184,62,428103,29462676897,65878763261,0,0⟩,18704751,256259761550,57289050,268707572925301250,4847516615312964880950,1625018992139477025,1549740383100,20065459050,18675251,255808916048,57044050,268234827622696851,4838179257898873284398,1617800335358232025,1542856128800,19951125950,57046144156,363185407144355,56967761094,362666895283695,56955140540,362548599488265,74299551256,536156427623705,74168176835,535084270466845,61175426203,402559764104357,61065122780,401731671901705,120641229806,1097703717070255,120418430279,1095394846706237⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, u0W, u0V, u0U, u0Y, u0X, u0a, u0Z, u0c, u0b⟩
private theorem _aw : _cfg.checkAW 28732003575 700 28726760700 699 28506573663 (-642) 7558 1908 = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-1660376499267319719742) 3763007597001429 10171815302239426 5085697870464770 714341185524132 1943285444231740 (-49363530305950) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-1660386826094179504452) 3763006906017142 10171819357418336 5085702859564676 715315962336752 1937662719449616 (-49365640935800) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-1660389213647791158502) 3763004795387292 10171825177148336 5085708679294676 715247449066752 1937645423429616 (-49361410611100) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-3320752990301864534824) 7526015175327607 20343630553999434 10171395715691230 1428682367501776 3886570878814280 (-98727060366900) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-3320773643955584104244) 7526013793359033 20343638664357254 10171405693891042 1430631921127016 3875325429250032 (-98731281626600) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-3320778419062807412344) 7526009572099333 20343650303817254 10171417333351042 1430494894587016 3875290837210032 (-98722820977200) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295232*1000000)
  (row:441274651848<=1000000*t+2703115*n₀+1351504*n₁+190079*n₃-13118*tau+514859*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved,row]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved,row]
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
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.Tag76
namespace ProximityPrize.SubmissionBinaryLower.Direct76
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
private theorem uAPf:affineMoments 1048575 2018 13337 2019 = ![2039190,2743390280,0,2876649091155860,4354527561737183075,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAPd:affineMoments 1048575 2018 13337 13337 = ![24884573,178138821092,0,186791889909567244,1672078734079895699204,0,0,0]:=udB_m uAPf (by decide +kernel)
private theorem uAPe:affineMoments 1048575 2018 13337 13338 = ![24886591,178165735158,0,186820111324288041,1672455123088026968793,0,0,0]:=udB_s uAPd (by decide +kernel)
theorem ufc:affineMoments 1048575 2018 13337 15356 = ![26922753,206692703802,1370676050,216732774730853394,2092019555658994842699,20619240717605760945,19664061027540,1383354548690]:=udB_t uAPe (by decide +kernel)
private theorem uAEG:affineMoments 1048575 2017 13333 2018 = ![2037171,2739315938,0,2872376840030381,4345906158965966453,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAEE:affineMoments 1048575 2017 13333 13334 = ![24867201,177971214032,0,186616141365567269,1670123959485628888229,0,0,0]:=udB_m uAEG (by decide +kernel)
private theorem uAEF:affineMoments 1048575 2017 13333 15350 = ![26901345,206461095872,1368639888,216489916480699637,2089013155543403788253,20582152447715037480,19628690859456,1380615232752]:=udB_t uAEE (by decide +kernel)
theorem ufa:affineMoments 1048575 2017 13333 15351 = ![26901345,206461095872,1368639888,216489916480699637,2089013155543403788253,20582152447715037480,19628690859456,1380615232752]:=udB_s uAEF (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1395,10649735856,137,96,428069,14365829747,(if q=1 then 25013468451 else 42845114086),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4488 21409 22797140059 383285728 q (394937123*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 4488 2018=32892811213/\localMoment 4488 2018=122344942051160:=
 ubt.ubs' (by decide +kernel)
theorem u0V:rankKerD 4488 2017=32879686212/\localMoment 4488 2017=122283300079704:=
 ubt.ubs' (by decide +kernel)
theorem u0U:rankKerD 4487 2017=32863612285/\localMoment 4487 2017=122202042602591:=
 ubt.ubs' (by decide +kernel)
theorem u0Y:rankKerD 4876 2018=39436850835/\localMoment 4876 2018=156701666513672:=
 ubt.ubs' (by decide +kernel)
theorem u0X:rankKerD 4874 2017=39385600219/\localMoment 4874 2017=156431210568032:=
 ubt.ubs' (by decide +kernel)
theorem u0a:rankKerD 5388 2018=49002409363/\localMoment 5388 2018=211185842449160:=
 ubt.ubs' (by decide +kernel)
theorem u0Z:rankKerD 5386 2017=48942804443/\localMoment 5386 2017=210845992636768:=
 ubt.ubs' (by decide +kernel)
theorem u0c:rankKerD 5658 2018=54472932958/\localMoment 5658 2018=244441555385960:=
 ubt.ubs' (by decide +kernel)
theorem u0b:rankKerD 5655 2017=54387924501/\localMoment 5655 2017=243932105852175:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4488, 2018, 900, 1170, 388, 13337, 21409, 22803220661, 387630883, 394852367, 394937123, 5939999900000000000, false, 0, 2,
   ⟨true,1395,10652552469,137,96,428069,14528482902,25178938219,0,0⟩, ⟨true,1395,10652552469,137,96,428069,14528482902,43094727057,0,0⟩,
   26922753, 206692703802, 1370676050, 216732774730853394, 2092019555658994842699, 20619240717605760945, 19664061027540, 1383354548690,
   26901345, 206461095872, 1368639888, 216489916480699637, 2089013155543403788253, 20582152447715037480, 19628690859456, 1380615232752,
   32892811213, 122344942051160, 32879686212, 122283300079704, 32863612285, 122202042602591, 39436850835, 156701666513672, 39385600219, 156431210568032, 49002409363, 211185842449160, 48942804443, 210845992636768, 54472932958, 244441555385960, 54387924501, 243932105852175⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, u0W, u0V, u0U, u0Y, u0X, u0a, u0Z, u0c, u0b⟩
private theorem _aw : _cfg.checkAW 16100869125 2018 16095626250 2017 17030091839 (-1800) 540 (-1024) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3128404279306059347288) 10621853180032363 25384004604694222 12690511002369446 (-11602228906334366) 361251057778908 (-803954860362972) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3128608405782141750366) 10621852184682598 25384138016891516 12690645604037338 (-11601357985320358) 360516001714616 (-804005500038828) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3128784650142320525409) 10621801545006742 25384273625280716 12690781212426538 (-11601398667837118) 360593147820472 (-803904145349122) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-6256808550690723185644) 21243706333163381 50768009145100806 25381021972599108 (-23204457783284178) 722502114642912 (-1607909718689782) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-6257216803642887991800) 21243704342463851 50768275969495394 25381291175934892 (-23202715941256162) 721032002514328 (-1608010998041494) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-6257569292363245541886) 21243603063112139 50768547186273794 25381562392713292 (-23202797306289682) 721186294726040 (-1607808288662082) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295232*1000000)
  (row:294562521895<=1000000*t+2389827*n₀+1194786*n₁-1092226*n₃-75685*tau+33948*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved,row]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved,row]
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
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.Direct76
