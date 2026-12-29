import ProximityPrize.SubmissionBinaryLower.TailCapture49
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
 ⟨true,1599,10859053056,140,86,428159,16429105016,(if q=1 then 27286060920 else 46358663215),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5037 22215 23754280101 418791038 q (361491875*q)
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
  ⟨5037, 1864, 789, 1082, 473, 14759, 22215, 23754280101, 418791038, 361413587, 361491875, 5939999900000000000, false, 0, 2,
   ⟨true,1599,10859053056,140,86,428159,16429105016,27286060920,0,0⟩, ⟨true,1599,10859053056,140,86,428159,16429105016,46358663215,0,0⟩,
   27520020, 228725764380, 1080278404, 239836092742978020, 2525586937050600865080, 17774307635188156514, 16950918289376, 1007089324740,
   27497806, 228472393758, 1078541156, 239570414677461168, 2522057624806866080970, 17740634720702785962, 16918805261960, 1004930505180,
   39638506107, 159361127170938, 39620782353, 159274843054762, 39603745770, 159180300999082, 48118717825, 208446235468460, 48059291358, 208107399238290, 54249009279, 246312975717720, 54184233880, 245927133037110, 60265804420, 285295062436730, 60174829230, 284722793514802⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, u0W, u0V, u0U, u0Y, u0X, u0a, u0Z, u0c, u0b⟩
private theorem _aw : _cfg.checkAW 17430462225 1864 17425219350 1863 18186790535 (-1578) 586 (-632) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-2985408997269521497534) 9937852118705140 24626130470902442 12311814546800024 (-10947935205092200) 479261878543340 (-627838312604188) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-2985498304864607832084) 9937851101286318 24626229548877364 12311914885482088 (-10947155432255368) 478194878133448 (-627878218626960) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-2985630642960925967952) 9937811195263546 24626330979839092 12312016316443816 (-10947193099266504) 478235501940680 (-627798342303240) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-5970817986280530223702) 19875704209912474 49252260873666006 24623629059534336 (-21895870379891502) 958523755760388 (-1255676623471128) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-5970996601470702892802) 19875702175074830 49252459029615850 24623829736898464 (-21894310834217838) 956389754940604 (-1255756435516672) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-5971261277663339164538) 19875622363029286 49252661891539306 24624032598821920 (-21894386168240110) 956471002555068 (-1255596682869232) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:300676355165≤1000000*t+2475327*n₀+1237537*n₁-1099190*n₃-63112*tau+48622*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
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
 ⟨true,1599,10809080920,140,86,428159,16429104599,(if q=1 then 27236088367 else 46258718109),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5000 22219 23644995421 418791038 q (361491950*q)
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
  ⟨5000, 1864, 826, 1082, 473, 14763, 22219, 23644995421, 418791038, 361413662, 361491950, 5939999900000000000, false, 0, 2,
   ⟨true,1599,10809080920,140,86,428159,16429104599,27236088367,0,0⟩, ⟨true,1599,10809080920,140,86,428159,16429104599,46258718109,0,0⟩,
   27527478, 228842804638, 1080278404, 239958818224561378, 2527515164219211826268, 17778838646898053714, 16955239402992, 1007089324740,
   27505260, 228589337700, 1078541156, 239693039164502280, 2523983711589416989260, 17745158445873396762, 16923119426584, 1004930505180,
   39010332280, 155886149937590, 38992910964, 155801729614126, 38976012280, 155708571512810, 47425282769, 204285362718322, 47366469540, 203951786689722, 54249009279, 246312975717720, 54184233880, 245927133037110, 59488343807, 280160165429848, 59398164820, 279595696852730⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, u0W, u0V, u0U, u0Y, u0X, u0a, u0Z, u0c, u0b⟩
private theorem _aw : _cfg.checkAW 17434656525 1864 17429413650 1863 18232695103 (-1652) 512 (-706) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-2987301820841445932682) 9940548041503380 24426797078191450 12212152994741938 (-10787251261846604) 505939553723008 (-627838435948796) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-2987415380597657972334) 9940547023808760 24426900942298930 12212258109352034 (-10786455095366788) 504882079483632 (-627878341971568) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-2987550399753923619370) 9940507117785988 24427007129845682 12212364296898786 (-10786488005792900) 504927459875888 (-627798465647848) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-5974603633419185413318) 19881096055501500 48853594088795618 24424305955693962 (-21574502493844900) 1011879106045936 (-1255676870160344) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-5974830752931609492622) 19881094020112260 48853801817010578 24424516184914154 (-21572910160885268) 1009764157567184 (-1255756682205888) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-5975100791244140786694) 19881014208066716 48854014192104082 24424728560007658 (-21572975981737492) 1009854918351696 (-1255596929558448) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:300543345376≤1000000*t+2457319*n₀+1228544*n₁-1085106*n₃-63156*tau+50796*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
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
 ⟨true,2961,10840634591,184,60,428185,30475005710,(if q=1 then 41313543149 else 67390691465),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 9196 29501 31167047139 777292650 q (194843380*q)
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
  ⟨9196, 700, 321, 4100, 1275, 26701, 29501, 31167047139, 777292650, 194813980, 194843380, 5939999900000000000, false, 0, 2,
   ⟨true,2961,10840634591,184,60,428185,30475005710,41313543149,0,0⟩, ⟨true,2961,10840634591,184,60,428185,30475005710,67390691465,0,0⟩,
   18704751, 256259761550, 57289050, 268707572925301250, 4847516615312964880950, 1625018992139477025, 1549740383100, 20065459050,
   18675251, 255808916048, 57044050, 268234827622696851, 4838179257898873284398, 1617800335358232025, 1542856128800, 19951125950,
   57046144156, 363185407144355, 56967761094, 362666895283695, 56955140540, 362548599488265, 74299551256, 536156427623705, 74168176835, 535084270466845, 61175426203, 402559764104357, 61065122780, 401731671901705, 120641229806, 1097703717070255, 120418430279, 1095394846706237⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, u0W, u0V, u0U, u0Y, u0X, u0a, u0Z, u0c, u0b⟩
private theorem _aw : _cfg.checkAW 28732003575 700 28726760700 699 28508045023 (-642) 7558 1908 = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-1596788257434731506002) 3637944091191928 9833767209268508 4916683192733960 690591238463644 1878667154482540 (-47722826310950) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-1596797567574950770392) 3637943400207641 9833771264447418 4916688181833866 691566015276264 1873044429700416 (-47724936940800) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-1596799968466440824442) 3637941289577791 9833777084177418 4916694001563866 691497502006264 1873027133680416 (-47720706616100) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-3193576506680093227344) 7275888163708605 19667534368057598 9833366360229610 1381182473380800 3757334299315880 (-95445652376900) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-3193595126960531756124) 7275886781740031 19667542478415418 9833376338429422 1383132027006040 3746088849751632 (-95449873636600) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-3193599928743511864224) 7275882560480331 19667554117875418 9833387977889422 1382995000466040 3746054257711632 (-95441412987200) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:438950385813≤1000000*t+2703115*n₀+1351504*n₁+190079*n₃-13118*tau+514859*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved,row]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved,row]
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
 ⟨true,1463,10649735856,137,92,428153,15038052620,(if q=1 then 25685691324 else 43853448395),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4488 21409 22797140059 383285728 q (394937123*q)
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
  ⟨4488, 2018, 900, 1170, 388, 13337, 21409, 22797140059, 383285728, 394852367, 394937123, 5939999900000000000, false, 0, 2,
   ⟨true,1463,10649735856,137,92,428153,15038052620,25685691324,0,0⟩, ⟨true,1463,10649735856,137,92,428153,15038052620,43853448395,0,0⟩,
   26922753, 206692703802, 1370676050, 216732774730853394, 2092019555658994842699, 20619240717605760945, 19664061027540, 1383354548690,
   26901345, 206461095872, 1368639888, 216489916480699637, 2089013155543403788253, 20582152447715037480, 19628690859456, 1380615232752,
   32892811213, 122344942051160, 32879686212, 122283300079704, 32863612285, 122202042602591, 39436850835, 156701666513672, 39385600219, 156431210568032, 49002409363, 211185842449160, 48942804443, 210845992636768, 54472932958, 244441555385960, 54387924501, 243932105852175⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, u0W, u0V, u0U, u0Y, u0X, u0a, u0Z, u0c, u0b⟩
private theorem _aw : _cfg.checkAW 16100869125 2018 16095626250 2017 17030809919 (-1800) 540 (-1024) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3122334419155737710168) 10621853180032363 25384004604694222 12690511002369446 (-11602228906334366) 361251057778908 (-803954860362972) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3122537830891060862046) 10621852184682598 25384138016891516 12690645604037338 (-11601357985320358) 360516001714616 (-804005500038828) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3122714129349946368609) 10621801545006742 25384273625280716 12690781212426538 (-11601398667837118) 360593147820472 (-803904145349122) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-6244668830405452568044) 21243706333163381 50768009145100806 25381021972599108 (-23204457783284178) 722502114642912 (-1607909718689782) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-6245075653876098871800) 21243704342463851 50768275969495394 25381291175934892 (-23202715941256162) 721032002514328 (-1608010998041494) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-6245428250793869884926) 21243603063112139 50768547186273794 25381562392713292 (-23202797306289682) 721186294726040 (-1607808288662082) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:293991006716≤1000000*t+2389827*n₀+1194786*n₁-1092226*n₃-75685*tau+33948*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved,row]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved,row]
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
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.Direct76
