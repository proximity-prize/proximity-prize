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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAPd:affineMoments 1048575 1864 14759 14759 = ![25780908,201977931968,0,211788986532121928,2093865388849387646738,0,0,0]:=by
 apply udB 1048575 1864 14759 1865 6447 0 1864 0 1865 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
private theorem uAPe:affineMoments 1048575 1864 14759 14760 = ![25782772,202005442744,0,211817833642329812,2094291143348945806694,0,0,0]:=by
 rw[show (14760:ℕ)=14759+1 by decide,momentsNext,uAPd]
 decide +kernel
theorem ufc:affineMoments 1048575 1864 14759 16624 = ![27520020,228725764380,1080278404,239836092742978020,2525586937050600865080,17774307635188156514,16950918289376,1007089324740]:=by
 apply udB 1048575 1864 14759 14760 932 1 1864 2 1862 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
private theorem uAEG:affineMoments 1048575 1863 14755 1864 = ![1738180,2158819560,0,2263683140717220,3163497189152314950,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEE:affineMoments 1048575 1863 14755 14756 = ![25762422,201788261682,0,211590103041216396,2091467491893371684148,0,0,0]:=by
 apply udB 1048575 1863 14755 1864 6446 0 1863 0 1864 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
private theorem uAEF:affineMoments 1048575 1863 14755 16618 = ![27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180]:=by
 apply udB 1048575 1863 14755 14756 931 1 1862 2 1862 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
theorem ufa:affineMoments 1048575 1863 14755 16619 = ![27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180]:=by
 rw[show (16619:ℕ)=16618+1 by decide,momentsNext,uAEF]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1307,11016430637,138,101,427904,13431704998,(if q=1 then 24446038483 else 42177318350),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5037 22215 23754280101 424235322 q (361491875*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 5037 1864=39638506107∧localMoment 5037 1864=159361127170938:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0V:rankKerD 5037 1863=39620782353∧localMoment 5037 1863=159274843054762:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0U:rankKerD 5036 1863=39603745770∧localMoment 5036 1863=159180300999082:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Y:rankKerD 5510 1864=48118717825∧localMoment 5510 1864=208446235468460:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0X:rankKerD 5508 1863=48059291358∧localMoment 5508 1863=208107399238290:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0a:rankKerD 5826 1864=54249009279∧localMoment 5826 1864=246312975717720:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Z:rankKerD 5824 1863=54184233880∧localMoment 5824 1863=245927133037110:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0c:rankKerD 6119 1864=60265804420∧localMoment 6119 1864=285295062436730:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0b:rankKerD 6116 1863=60174829230∧localMoment 6116 1863=284722793514802:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5032,1864,797,1114,470,14759,22215,23756501783,433713359,432441642,432519930,5939999900000000000,true,88705718237,2,⟨true,1336,11179423865,136,99,427906,13731373479,24908700192,0,0⟩,⟨true,1336,11179423865,136,99,427906,13731373479,42952807532,0,0⟩,27520020,228725764380,1080278404,239836092742978020,2525586937050600865080,17774307635188156514,16950918289376,1007089324740,27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180,39553319432,158888538730198,39535636708,158802508085262,39518618760,158708153646762,47968353357,207541833427908,47909059714,207204138817626,54308992575,246692888730090,54244165438,246306581700962,60836362399,289081557036440,60744804468,288503555514490⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 17430462225 1864 17425219350 1863 18203161407 (-1594) 634 (-654) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3594675938693822299768) 11890967795652470 29433493591500384 14715143683339736 (-13056680237563110) 577378122153272 (-751231659096828) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3594771681778498629246) 11890966778233648 29433593702448040 14715245053615544 (-13055882795894278) 576323280420014 (-751271565119600) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3594905072164608454586) 11890926872210876 29433696161860584 14715347513028088 (-13055923548257862) 576365318347118 (-751191688795880) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-7189351869075830229530) 23781935563807134 58866987114936430 29430287332651030 (-26113360444932936) 1154756242970804 (-1502463316456408) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-7189543355245182888486) 23781933528969490 58867187336831742 29430490073202646 (-26111765561595272) 1152646559504288 (-1502543128501952) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-7189810136017402539166) 23781853716923946 58867392255656830 29430694992027734 (-26111847066322440) 1152730635358496 (-1502383375854512) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296314*1000000)
  (row:302386503977≤1000000*t+2475327*n₀+1237537*n₁-1099190*n₃-63112*tau+48622*E):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAPd:affineMoments 1048575 1864 14763 14763 = ![25788366,202088015778,0,211904417656243686,2095569209982239685558,0,0,0]:=by
 apply udB 1048575 1864 14763 1865 6449 0 1864 0 1865 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
private theorem uAPe:affineMoments 1048575 1864 14763 14764 = ![25790230,202115534010,0,211933272584626770,2095995195289959154650,0,0,0]:=by
 rw[show (14764:ℕ)=14763+1 by decide,momentsNext,uAPd]
 decide +kernel
theorem ufc:affineMoments 1048575 1864 14763 16628 = ![27527478,228842804638,1080278404,239958818224561378,2527515164219211826268,17778838646898053714,16955239402992,1007089324740]:=by
 apply udB 1048575 1864 14763 14764 932 1 1864 2 1862 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
private theorem uAEG:affineMoments 1048575 1863 14759 1864 = ![1738180,2158819560,0,2263683140717220,3163497189152314950,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEE:affineMoments 1048575 1863 14759 14760 = ![25769876,201898264088,0,211705448807146308,2093169707059326801750,0,0,0]:=by
 apply udB 1048575 1863 14759 1864 6448 0 1863 0 1864 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
private theorem uAEF:affineMoments 1048575 1863 14759 16622 = ![27505260,228589337700,1078541156,239693039164502280,2523983711589416989260,17745158445873396762,16923119426584,1004930505180]:=by
 apply udB 1048575 1863 14759 14760 931 1 1862 2 1862 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
theorem ufa:affineMoments 1048575 1863 14759 16623 = ![27505260,228589337700,1078541156,239693039164502280,2523983711589416989260,17745158445873396762,16923119426584,1004930505180]:=by
 rw[show (16623:ℕ)=16622+1 by decide,momentsNext,uAEF]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1307,10965734267,138,101,427904,13431704581,(if q=1 then 24395341696 else 42075924776),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5000 22219 23644995421 424235322 q (361491950*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 5000 1864=39010332280∧localMoment 5000 1864=155886149937590:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0V:rankKerD 5000 1863=38992910964∧localMoment 5000 1863=155801729614126:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0U:rankKerD 4999 1863=38976012280∧localMoment 4999 1863=155708571512810:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Y:rankKerD 5473 1864=47425282769∧localMoment 5473 1864=204285362718322:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0X:rankKerD 5471 1863=47366469540∧localMoment 5471 1863=203951786689722:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0a:rankKerD 5826 1864=54249009279∧localMoment 5826 1864=246312975717720:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Z:rankKerD 5824 1863=54184233880∧localMoment 5824 1863=245927133037110:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0c:rankKerD 6082 1864=59488343807∧localMoment 6082 1864=280160165429848:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0b:rankKerD 6079 1863=59398164820∧localMoment 6079 1863=279595696852730:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5000,1864,822,1098,481,14763,22219,23668443231,440155927,426118715,426197003,5939999900000000000,true,92082553499,2,⟨true,1356,10976675930,138,98,427907,13935078858,24909657636,0,0⟩,⟨true,1356,10976675930,138,98,427907,13935078858,42852869563,0,0⟩,27527478,228842804638,1080278404,239958818224561378,2527515164219211826268,17778838646898053714,16955239402992,1007089324740,27505260,228589337700,1078541156,239693039164502280,2523983711589416989260,17745158445873396762,16923119426584,1004930505180,39010332280,155886149937590,38992910964,155801729614126,38976012280,155708571512810,47574782109,205180263058050,47515836520,204845553964330,54169083757,245807033304068,54104377314,245421809219866,59823916519,282373018892072,59733393564,281805185048666⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, u0W, u0V, u0U, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 17434656525 1864 17429413650 1863 18213517887 (-1644) 552 (-682) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3544339094006594922848) 11720277347582160 28799850716888210 14398346145738194 (-12708955194824754) 596593458200846 (-740247159862940) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3544454016275677592900) 11720276329887540 28799954066033390 14398450745385990 (-12708151784006454) 595507394684402 (-740287065885712) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3544587802755478001920) 11720236423864768 28800059739354734 14398556418707334 (-12708187265559606) 595551232400434 (-740207189561992) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-7088678179696160193650) 23440554667659060 57599701366189138 28796692257686474 (-25417910359824240) 1193186915001020 (-1480494317988632) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-7088908024234325533754) 23440552632269820 57599908064479498 28796901456982066 (-25416303538187640) 1191014787968132 (-1480574130034176) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-7089175597193926351794) 23440472820224276 57600119411122186 28797112803624754 (-25416374501293944) 1191102463400196 (-1480414377386736) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296314*1000000)
  (row:302435567580≤1000000*t+2457319*n₀+1228544*n₁-1085106*n₃-63156*tau+50796*E):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAPd:affineMoments 1048575 700 26701 26701 = ![18459051,249642036800,0,261768392310148100,4660608534715621145775,0,0,0]:=by
 apply udB 1048575 700 26701 701 13000 0 700 0 701 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
private theorem uAPe:affineMoments 1048575 700 26701 26702 = ![18459751,249660727500,0,261787990910655950,4661131836947781248625,0,0,0]:=by
 rw[show (26702:ℕ)=26701+1 by decide,momentsNext,uAPd]
 decide +kernel
theorem ufc:affineMoments 1048575 700 26701 27402 = ![18704751,256259761550,57289050,268707572925301250,4847516615312964880950,1625018992139477025,1549740383100,20065459050]:=by
 apply udB 1048575 700 26701 26702 350 1 700 2 698 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
private theorem uAEG:affineMoments 1048575 699 26697 700 = ![245350,114333100,0,119886773165950,62880612525540775,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEE:affineMoments 1048575 699 26697 26698 = ![18430951,249229794898,0,261336125776679401,4652386814380387189723,0,0,0]:=by
 apply udB 1048575 699 26697 700 12999 0 699 0 700 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
private theorem uAEF:affineMoments 1048575 699 26697 27396 = ![18675251,255808916048,57044050,268234827622696851,4838179257898873284398,1617800335358232025,1542856128800,19951125950]:=by
 apply udB 1048575 699 26697 26698 349 1 698 2 698 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
theorem ufa:affineMoments 1048575 699 26697 27397 = ![18675251,255808916048,57044050,268234827622696851,4838179257898873284398,1617800335358232025,1542856128800,19951125950]:=by
 rw[show (27397:ℕ)=27396+1 by decide,momentsNext,uAEF]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,2425,10959762444,182,68,427937,24914420702,(if q=1 then 35872085994 else 59288069659),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 9196 29501 31167047139 787397455 q (194843380*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 9196 700=57046144156∧localMoment 9196 700=363185407144355:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0V:rankKerD 9196 699=56967761094∧localMoment 9196 699=362666895283695:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0U:rankKerD 9195 699=56955140540∧localMoment 9195 699=362548599488265:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Y:rankKerD 10471 700=74299551256∧localMoment 10471 700=536156427623705:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0X:rankKerD 10469 699=74168176835∧localMoment 10469 699=535084270466845:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0a:rankKerD 9517 700=61175426203∧localMoment 9517 700=402559764104357:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Z:rankKerD 9515 699=61065122780∧localMoment 9515 699=401731671901705:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0c:rankKerD 13296 700=120641229806∧localMoment 13296 700=1097703717070255:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0b:rankKerD 13293 699=120418430279∧localMoment 13293 699=1095394846706237:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨9197,700,304,4004,1261,26701,29501,31179383175,798052567,235132684,235162084,5939999900000000000,true,66534974440,2,⟨true,2457,10671027118,187,68,427937,25251351129,35920281095,0,0⟩,⟨true,2457,10671027118,187,68,427937,25251351129,59215994672,0,0⟩,18704751,256259761550,57289050,268707572925301250,4847516615312964880950,1625018992139477025,1549740383100,20065459050,18675251,255808916048,57044050,268234827622696851,4838179257898873284398,1617800335358232025,1542856128800,19951125950,57058783803,363303897822117,56980383047,362785216809533,56967761094,362666895283695,74112141761,534161995772293,73981066704,533093446973355,60966186851,400532880756325,60856221300,399708533348425,118901162401,1074342392997125,118681212399,1072077435720577⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 28732003575 700 28726760700 699 28435280935 (-608) 7400 1914 = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-1957020304181672144234) 4390906008386632 11870207111011784 5934776482615380 851316471765196 2266398072216158 (-57600908790950) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-1957031924682028797240) 4390905317402345 11870210852477610 5934781158105728 852287754029270 2260892076686972 (-57603019420800) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-1957033665967061131290) 4390903206772495 11870216363997610 5934786669625728 852220673029270 2260874726276972 (-57598789096100) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-3914040600044927686240) 8781811998098013 23740414171538554 11869552939989652 1702632939907870 4532796134788188 (-115201817336900) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-3914063841045640992252) 8781810616129439 23740421654470206 11869562290970348 1704575504436018 4521784143729816 (-115206038596600) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-3914067323615705660352) 8781806394869739 23740432677510206 11869573314010348 1704441342436018 4521749442909816 (-115197577947200) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296314*1000000)
  (row:445690818419≤1000000*t+2703115*n₀+1351504*n₁+190079*n₃-13118*tau+514859*E):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAPd:affineMoments 1048575 2018 13337 13337 = ![24884573,178138821092,0,186791889909567244,1672078734079895699204,0,0,0]:=by
 apply udB 1048575 2018 13337 2019 5659 0 2018 0 2019 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
private theorem uAPe:affineMoments 1048575 2018 13337 13338 = ![24886591,178165735158,0,186820111324288041,1672455123088026968793,0,0,0]:=by
 rw[show (13338:ℕ)=13337+1 by decide,momentsNext,uAPd]
 decide +kernel
theorem ufc:affineMoments 1048575 2018 13337 15356 = ![26922753,206692703802,1370676050,216732774730853394,2092019555658994842699,20619240717605760945,19664061027540,1383354548690]:=by
 apply udB 1048575 2018 13337 13338 1009 1 2018 2 2016 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
private theorem uAEG:affineMoments 1048575 2017 13333 2018 = ![2037171,2739315938,0,2872376840030381,4345906158965966453,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEE:affineMoments 1048575 2017 13333 13334 = ![24867201,177971214032,0,186616141365567269,1670123959485628888229,0,0,0]:=by
 apply udB 1048575 2017 13333 2018 5658 0 2017 0 2018 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
private theorem uAEF:affineMoments 1048575 2017 13333 15350 = ![26901345,206461095872,1368639888,216489916480699637,2089013155543403788253,20582152447715037480,19628690859456,1380615232752]:=by
 apply udB 1048575 2017 13333 13334 1008 1 2016 2 2016 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>lia
 ·decide +kernel
theorem ufa:affineMoments 1048575 2017 13333 15351 = ![26901345,206461095872,1368639888,216489916480699637,2089013155543403788253,20582152447715037480,19628690859456,1380615232752]:=by
 rw[show (15351:ℕ)=15350+1 by decide,momentsNext,uAEF]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1196,11053134942,132,108,427897,12294488887,(if q=1 then 23345526677 else 40544900968),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4488 21409 22797140059 388268443 q (394937123*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 4488 2018=32892811213∧localMoment 4488 2018=122344942051160:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0V:rankKerD 4488 2017=32879686212∧localMoment 4488 2017=122283300079704:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0U:rankKerD 4487 2017=32863612285∧localMoment 4487 2017=122202042602591:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Y:rankKerD 4876 2018=39436850835∧localMoment 4876 2018=156701666513672:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0X:rankKerD 4874 2017=39385600219∧localMoment 4874 2017=156431210568032:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0a:rankKerD 5388 2018=49002409363∧localMoment 5388 2018=211185842449160:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Z:rankKerD 5386 2017=48942804443∧localMoment 5386 2017=210845992636768:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0c:rankKerD 5658 2018=54472932958∧localMoment 5658 2018=244441555385960:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0b:rankKerD 5655 2017=54387924501∧localMoment 5655 2017=243932105852175:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4488,2018,900,1172,387,13337,21409,22815762141,398191255,470970588,471055344,5939999900000000000,true,91942137150,2,⟨true,1227,10897052199,134,106,427899,12608233340,23503188387,0,0⟩,⟨true,1227,10897052199,134,106,427899,12608233340,40703352197,0,0⟩,26922753,206692703802,1370676050,216732774730853394,2092019555658994842699,20619240717605760945,19664061027540,1383354548690,26901345,206461095872,1368639888,216489916480699637,2089013155543403788253,20582152447715037480,19628690859456,1380615232752,32892811213,122344942051160,32879686212,122283300079704,32863612285,122202042602591,39419203594,156605702968001,39367968782,156335373239809,49002409363,211185842449160,48942804443,210845992636768,54514553419,244700123505096,54429502150,244190271934001⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, u0W, u0V, u0U, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16100869125 2018 16095626250 2017 17028655679 (-1800) 544 (-1026) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3745461178861340552780) 12669535703939608 30277281357271920 15136750299499410 (-13839108998309078) 430691706066522 (-958943889470774) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3745666734818941458258) 12669534708589843 30277414769469214 15136884901167302 (-13838237172642036) 429959697739368 (-958994529146630) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3745842870981706770261) 12669484068913987 30277550377858414 15137020509556502 (-13838278156510772) 430036994521212 (-958893174456924) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-7490922349770540283348) 25339071380977871 60554562650256202 30273500566859036 (-27678217967233610) 861383411218176 (-1917887776905386) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-7491333461685742094304) 25339069390278341 60554829474650790 30273769770194820 (-27676474315899526) 859919394563868 (-1917989056257098) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-7491685734011272718310) 25338968110926629 60555100691429190 30274040986973220 (-27676556283636998) 860073988127556 (-1917786346877686) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296314*1000000)
  (row:295665168235≤1000000*t+2389827*n₀+1194786*n₁-1092226*n₃-75685*tau+33948*E):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.Direct76
