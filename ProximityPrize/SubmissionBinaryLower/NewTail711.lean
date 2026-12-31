import ProximityPrize.SubmissionBinaryLower.ThinTotal69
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAPd:affineMoments 1048575 1864 14759 14759 = ![25780908,201977931968,0,211788986532121928,2093865388849387646738,0,0,0]:=by
 apply udB 1048575 1864 14759 1865 6447 0 1864 0 1865 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
private theorem uAPe:affineMoments 1048575 1864 14759 14760 = ![25782772,202005442744,0,211817833642329812,2094291143348945806694,0,0,0]:=by
 rw[show (14760:ℕ)=14759+1 by decide,momentsNext,uAPd]
 decide+kernel
theorem ufc:affineMoments 1048575 1864 14759 16624 = ![27520020,228725764380,1080278404,239836092742978020,2525586937050600865080,17774307635188156514,16950918289376,1007089324740]:=by
 apply udB 1048575 1864 14759 14760 932 1 1864 2 1862 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
private theorem uAEG:affineMoments 1048575 1863 14755 1864 = ![1738180,2158819560,0,2263683140717220,3163497189152314950,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAEE:affineMoments 1048575 1863 14755 14756 = ![25762422,201788261682,0,211590103041216396,2091467491893371684148,0,0,0]:=by
 apply udB 1048575 1863 14755 1864 6446 0 1863 0 1864 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
private theorem uAEF:affineMoments 1048575 1863 14755 16618 = ![27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180]:=by
 apply udB 1048575 1863 14755 14756 931 1 1862 2 1862 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
theorem ufa:affineMoments 1048575 1863 14755 16619 = ![27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180]:=by
 rw[show (16619:ℕ)=16618+1 by decide,momentsNext,uAEF]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,1351,11182384550,136,98,427828,13894514164,(if q=1 then 25074801562 else 43203439941),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 5032 22215 23762681215 438792160 q (427441066*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem u0W:rankKerD 5037 1864=39638506107/\localMoment 5037 1864=159361127170938:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0V:rankKerD 5037 1863=39620782353/\localMoment 5037 1863=159274843054762:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0U:rankKerD 5036 1863=39603745770/\localMoment 5036 1863=159180300999082:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0Y:rankKerD 5510 1864=48118717825/\localMoment 5510 1864=208446235468460:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0X:rankKerD 5508 1863=48059291358/\localMoment 5508 1863=208107399238290:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0a:rankKerD 5826 1864=54249009279/\localMoment 5826 1864=246312975717720:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0Z:rankKerD 5824 1863=54184233880/\localMoment 5824 1863=245927133037110:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0c:rankKerD 6119 1864=60265804420/\localMoment 6119 1864=285295062436730:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0b:rankKerD 6116 1863=60174829230/\localMoment 6116 1863=284722793514802:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨5032,1864,798,1114,470,14759,22215,23762681215,438792160,427362778,427441066,5939999900000000000,true,88803675331,2,
  ⟨true,1351,11182384550,136,98,427828,13894514164,25074801562,0,0⟩,⟨true,1351,11182384550,136,98,427828,13894514164,43203439941,0,0⟩,
  27520020,228725764380,1080278404,239836092742978020,2525586937050600865080,17774307635188156514,16950918289376,1007089324740,
  27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180,
  39553319432,158888538730198,39535636708,158802508085262,39518618760,158708153646762,47968353357,207541833427908,47909059714,207204138817626,54328994465,246819613336300,54264150078,246433151447890,60836362399,289081557036440,60744804468,288503555514490⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 17430462225 1864 17425219350 1863 18206560655 (-1596) 632 (-656)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-3560009124459180383352) 11751310178680086 29087804094054144 14542317872795640 (-12903332635907942) 570594098859704 (-742408412770556)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-3560105946436186079902) 11751309161261264 29087904333741820 14542419371811468 (-12902535065499090) 569539385866466 (-742448318793328)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-3560239555319757116890) 11751269255238492 29088006921710716 14542521959780364 (-12902575689306322) 569581552349922 (-742368442469608)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-7120018240588885022714) 23502620329862366 58175608120043950 29084635711562838 (-25806665241622600) 1141188196383668 (-1484816823803864)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-7120211884542896415814) 23502618295024722 58175808599419302 29084838709594494 (-25805070100804896) 1139078770397192 (-1484896635849408)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-7120479102310038489790) 23502538482979178 58176013775357094 29085043885532286 (-25805151348419360) 1139163103364104 (-1484736883201968)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296892*1000000)
  (row:303030415110<=1000000*t+2475327*n₀+1237537*n₁-1099190*n₃-63112*tau+48622*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAPd:affineMoments 1048575 1864 14763 14763 = ![25788366,202088015778,0,211904417656243686,2095569209982239685558,0,0,0]:=by
 apply udB 1048575 1864 14763 1865 6449 0 1864 0 1865 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
private theorem uAPe:affineMoments 1048575 1864 14763 14764 = ![25790230,202115534010,0,211933272584626770,2095995195289959154650,0,0,0]:=by
 rw[show (14764:ℕ)=14763+1 by decide,momentsNext,uAPd]
 decide+kernel
theorem ufc:affineMoments 1048575 1864 14763 16628 = ![27527478,228842804638,1080278404,239958818224561378,2527515164219211826268,17778838646898053714,16955239402992,1007089324740]:=by
 apply udB 1048575 1864 14763 14764 932 1 1864 2 1862 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
private theorem uAEG:affineMoments 1048575 1863 14759 1864 = ![1738180,2158819560,0,2263683140717220,3163497189152314950,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAEE:affineMoments 1048575 1863 14759 14760 = ![25769876,201898264088,0,211705448807146308,2093169707059326801750,0,0,0]:=by
 apply udB 1048575 1863 14759 1864 6448 0 1863 0 1864 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
private theorem uAEF:affineMoments 1048575 1863 14759 16622 = ![27505260,228589337700,1078541156,239693039164502280,2523983711589416989260,17745158445873396762,16923119426584,1004930505180]:=by
 apply udB 1048575 1863 14759 14760 931 1 1862 2 1862 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
theorem ufa:affineMoments 1048575 1863 14759 16623 = ![27505260,228589337700,1078541156,239693039164502280,2523983711589416989260,17745158445873396762,16923119426584,1004930505180]:=by
 rw[show (16623:ℕ)=16622+1 by decide,momentsNext,uAEF]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,1372,10979472132,138,97,427829,14100636100,(if q=1 then 25078011080 else 43106797841),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 5000 22219 23674702959 445309968 q (421192487*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem u0W:rankKerD 5000 1864=39010332280/\localMoment 5000 1864=155886149937590:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0V:rankKerD 5000 1863=38992910964/\localMoment 5000 1863=155801729614126:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0U:rankKerD 4999 1863=38976012280/\localMoment 4999 1863=155708571512810:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0Y:rankKerD 5473 1864=47425282769/\localMoment 5473 1864=204285362718322:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0X:rankKerD 5471 1863=47366469540/\localMoment 5471 1863=203951786689722:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0a:rankKerD 5826 1864=54249009279/\localMoment 5826 1864=246312975717720:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0Z:rankKerD 5824 1863=54184233880/\localMoment 5824 1863=245927133037110:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0c:rankKerD 6082 1864=59488343807/\localMoment 6082 1864=280160165429848:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0b:rankKerD 6079 1863=59398164820/\localMoment 6079 1863=279595696852730:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨5000,1864,823,1098,481,14763,22219,23674702959,445309968,421114199,421192487,5939999900000000000,true,92180840886,2,
  ⟨true,1372,10979472132,138,97,427829,14100636100,25078011080,0,0⟩,⟨true,1372,10979472132,138,97,427829,14100636100,43106797841,0,0⟩,
  27527478,228842804638,1080278404,239958818224561378,2527515164219211826268,17778838646898053714,16955239402992,1007089324740,
  27505260,228589337700,1078541156,239693039164502280,2523983711589416989260,17745158445873396762,16923119426584,1004930505180,
  39010332280,155886149937590,38992910964,155801729614126,38976012280,155708571512810,47574782109,205180263058050,47515836520,204845553964330,54189059544,245933453758122,54124335865,245548075082122,59823916519,282373018892072,59733393564,281805185048666⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,u0W,u0V,u0U,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 17434656525 1864 17429413650 1863 18216922191 (-1646) 550 (-684)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-3510107822481062255304) 11582626833828000 28461609101295594 14229243999059466 (-12559694145341570) 589583791338990 (-731553074450972)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-3510223818717681851628) 11582625816133380 28461712579181460 14229348727447948 (-12558890605782584) 588497856563232 (-731592980473744)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-3510357824019933930152) 11582585910110608 28461818381059156 14229454529325644 (-12558925958779384) 588541822835616 (-731513104150024)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-7020215636627542638562) 23165253640150740 56923218135003906 28458487964329018 (-25119388260857872) 1179167581277308 (-1463106147164696)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-7020447629100781831210) 23165251604761500 56923425090775638 28458697421105982 (-25117781181739900) 1176995711725792 (-1463185959210240)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-7020715639705285988258) 23165171792715956 56923636694531030 28458909024861374 (-25117851887733500) 1177083644270560 (-1463026206562800)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296892*1000000)
  (row:303074550872<=1000000*t+2457319*n₀+1228544*n₁-1085106*n₃-63156*tau+50796*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAPd:affineMoments 1048575 700 26701 26701 = ![18459051,249642036800,0,261768392310148100,4660608534715621145775,0,0,0]:=by
 apply udB 1048575 700 26701 701 13000 0 700 0 701 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
private theorem uAPe:affineMoments 1048575 700 26701 26702 = ![18459751,249660727500,0,261787990910655950,4661131836947781248625,0,0,0]:=by
 rw[show (26702:ℕ)=26701+1 by decide,momentsNext,uAPd]
 decide+kernel
theorem ufc:affineMoments 1048575 700 26701 27402 = ![18704751,256259761550,57289050,268707572925301250,4847516615312964880950,1625018992139477025,1549740383100,20065459050]:=by
 apply udB 1048575 700 26701 26702 350 1 700 2 698 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
private theorem uAEG:affineMoments 1048575 699 26697 700 = ![245350,114333100,0,119886773165950,62880612525540775,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAEE:affineMoments 1048575 699 26697 26698 = ![18430951,249229794898,0,261336125776679401,4652386814380387189723,0,0,0]:=by
 apply udB 1048575 699 26697 700 12999 0 699 0 700 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
private theorem uAEF:affineMoments 1048575 699 26697 27396 = ![18675251,255808916048,57044050,268234827622696851,4838179257898873284398,1617800335358232025,1542856128800,19951125950]:=by
 apply udB 1048575 699 26697 26698 349 1 698 2 698 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
theorem ufa:affineMoments 1048575 699 26697 27397 = ![18675251,255808916048,57044050,268234827622696851,4838179257898873284398,1617800335358232025,1542856128800,19951125950]:=by
 rw[show (27397:ℕ)=27396+1 by decide,momentsNext,uAEF]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,2481,10907390691,183,67,427859,25550883310,(if q=1 then 36456176849 else 60138020106),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 9197 29501 31188471069 807377808 q (232404337*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem u0W:rankKerD 9196 700=57046144156/\localMoment 9196 700=363185407144355:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0V:rankKerD 9196 699=56967761094/\localMoment 9196 699=362666895283695:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0U:rankKerD 9195 699=56955140540/\localMoment 9195 699=362548599488265:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0Y:rankKerD 10471 700=74299551256/\localMoment 10471 700=536156427623705:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0X:rankKerD 10469 699=74168176835/\localMoment 10469 699=535084270466845:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0a:rankKerD 9517 700=61175426203/\localMoment 9517 700=402559764104357:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0Z:rankKerD 9515 699=61065122780/\localMoment 9515 699=401731671901705:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0c:rankKerD 13296 700=120641229806/\localMoment 13296 700=1097703717070255:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0b:rankKerD 13293 699=120418430279/\localMoment 13293 699=1095394846706237:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨9197,700,304,4004,1261,26701,29501,31188471069,807377808,232374937,232404337,5939999900000000000,true,66534974440,2,
  ⟨true,2481,10907390691,183,67,427859,25550883310,36456176849,0,0⟩,⟨true,2481,10907390691,183,67,427859,25550883310,60138020106,0,0⟩,
  18704751,256259761550,57289050,268707572925301250,4847516615312964880950,1625018992139477025,1549740383100,20065459050,
  18675251,255808916048,57044050,268234827622696851,4838179257898873284398,1617800335358232025,1542856128800,19951125950,
  57058783803,363303897822117,56980383047,362785216809533,56967761094,362666895283695,74112141761,534161995772293,73981066704,533093446973355,60966186851,400532880756325,60856221300,399708533348425,118901162401,1074342392997125,118681212399,1072077435720577⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 28732003575 700 28726760700 699 28433827809 (-608) 7400 1914=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-1944040963196878213796) 4339404390967135 11730982215108326 5865167892751704 841326472587262 2239802007156542 (-56925260775950)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-1944053587784467897964) 4339403699982848 11730985956574152 5865172568242052 842297754851336 2234296011627356 (-56927371405800)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-1944055315896913042014) 4339401589352998 11730991468094152 5865178079762052 842230673851336 2234278661217356 (-56923141081100)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-3888081918032472608364) 8678808763259019 23461964379731638 11730335760262300 1682652941552002 4479604004668956 (-113850521306900)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-3888107167207651976700) 8678807381290445 23461971862663290 11730345111242996 1684595506080150 4468592013610584 (-113854742566600)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-3888110623432542264800) 8678803160030745 23461982885703290 11730356134282996 1684461344080150 4468557312790584 (-113846281917200)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296892*1000000)
  (row:447994503029<=1000000*t+2703115*n₀+1351504*n₁+190079*n₃-13118*tau+514859*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAPd:affineMoments 1048575 2018 13337 13337 = ![24884573,178138821092,0,186791889909567244,1672078734079895699204,0,0,0]:=by
 apply udB 1048575 2018 13337 2019 5659 0 2018 0 2019 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
private theorem uAPe:affineMoments 1048575 2018 13337 13338 = ![24886591,178165735158,0,186820111324288041,1672455123088026968793,0,0,0]:=by
 rw[show (13338:ℕ)=13337+1 by decide,momentsNext,uAPd]
 decide+kernel
theorem ufc:affineMoments 1048575 2018 13337 15356 = ![26922753,206692703802,1370676050,216732774730853394,2092019555658994842699,20619240717605760945,19664061027540,1383354548690]:=by
 apply udB 1048575 2018 13337 13338 1009 1 2018 2 2016 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
private theorem uAEG:affineMoments 1048575 2017 13333 2018 = ![2037171,2739315938,0,2872376840030381,4345906158965966453,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAEE:affineMoments 1048575 2017 13333 13334 = ![24867201,177971214032,0,186616141365567269,1670123959485628888229,0,0,0]:=by
 apply udB 1048575 2017 13333 2018 5658 0 2017 0 2018 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
private theorem uAEF:affineMoments 1048575 2017 13333 15350 = ![26901345,206461095872,1368639888,216489916480699637,2089013155543403788253,20582152447715037480,19628690859456,1380615232752]:=by
 apply udB 1048575 2017 13333 13334 1008 1 2016 2 2016 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide+kernel
theorem ufa:affineMoments 1048575 2017 13333 15351 = ![26901345,206461095872,1368639888,216489916480699637,2089013155543403788253,20582152447715037480,19628690859456,1380615232752]:=by
 rw[show (15351:ℕ)=15350+1 by decide,momentsNext,uAEF]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,1240,10899931870,134,105,427821,12758085939,(if q=1 then 23655920657 else 40933890449),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 4488 21409 22821795503 402856336 q (465522010*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem u0W:rankKerD 4488 2018=32892811213/\localMoment 4488 2018=122344942051160:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0V:rankKerD 4488 2017=32879686212/\localMoment 4488 2017=122283300079704:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0U:rankKerD 4487 2017=32863612285/\localMoment 4487 2017=122202042602591:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0Y:rankKerD 4876 2018=39436850835/\localMoment 4876 2018=156701666513672:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0X:rankKerD 4874 2017=39385600219/\localMoment 4874 2017=156431210568032:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0a:rankKerD 5388 2018=49002409363/\localMoment 5388 2018=211185842449160:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0Z:rankKerD 5386 2017=48942804443/\localMoment 5386 2017=210845992636768:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0c:rankKerD 5658 2018=54472932958/\localMoment 5658 2018=244441555385960:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem u0b:rankKerD 5655 2017=54387924501/\localMoment 5655 2017=243932105852175:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨4488,2018,902,1172,387,13337,21409,22821795503,402856336,465437254,465522010,5939999900000000000,true,92117170783,2,
  ⟨true,1240,10899931870,134,105,427821,12758085939,23655920657,0,0⟩,⟨true,1240,10899931870,134,105,427821,12758085939,40933890449,0,0⟩,
  26922753,206692703802,1370676050,216732774730853394,2092019555658994842699,20619240717605760945,19664061027540,1383354548690,
  26901345,206461095872,1368639888,216489916480699637,2089013155543403788253,20582152447715037480,19628690859456,1380615232752,
  32892811213,122344942051160,32879686212,122283300079704,32863612285,122202042602591,39419203594,156605702968001,39367968782,156335373239809,49041849844,211420326149256,48982211262,211080186242904,54514553419,244700123505096,54429502150,244190271934001⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,u0W,u0V,u0U,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 16100869125 2018 16095626250 2017 17036335183 (-1804) 540 (-1030)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-3708524905822297442500) 12520681577005378 29921556421092372 14958910176885098 (-13676514453907170) 425629472802154 (-947677125046666)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-3708731800277598468986) 12520680581655613 29921690134980340 14959045080243664 (-13675642326549454) 424897766165674 (-947727764722522)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-3708908514998790055965) 12520629941979757 29921826044721516 14959180989984840 (-13675683009066214) 424975364299494 (-947626410032816)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-7417049803677273564356) 25041363127109411 59843112777897106 29917820321630412 (-27353028878429794) 851258944689440 (-1895354248057170)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-7417463592587875617328) 25041361136409881 59843380205673042 29918090128347544 (-27351284623714362) 849795531416480 (-1895455527408882)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-7417817022030258791286) 25041259857058169 59843652025155394 29918361947829896 (-27351365988747882) 849950727684120 (-1895252818029470)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296892*1000000)
  (row:296230208371<=1000000*t+2389827*n₀+1194786*n₁-1092226*n₃-75685*tau+33948*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.Direct76
