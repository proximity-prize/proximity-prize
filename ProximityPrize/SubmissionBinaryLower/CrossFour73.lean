import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
/-! An independent interpolation plan for the logarithmic branch with a fourth-power numerator.
At each regular site we keep the exact mixed-height width for every ordinate. -/
namespace ProximityPrize.SubmissionBinaryLower.uAQh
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uwF:affineMoments 1048575 2770 13965 2771 = ![3840606,7092319080,0,7436824933151460,15451863004855446015,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2770 13965 13965 = ![34853583,266593406926,0,279543135176049610,2631873781968746009170,0,0,0]:=by
 apply udB 1048575 2770 13965 2771 5597 0 2770 0 2771 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2770 13965 13966 = ![34856353,266632089976,0,279583697251368295,2632440231350571445195,0,0,0]:=by
 rw[show (13966:ℕ)=13965+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2770 13965 16736 = ![38692803,323752354156,3544239930,339478571179267000,3525919828241699744485,57047682488022883965,54404968505580,4909657883130]:=by
 apply udB 1048575 2770 13965 13966 1385 1 2770 2 2768 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2769 13961 2770 = ![3837835,7084643410,0,7428776421319045,15429568627079656465,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2769 13961 13962 = ![34834079,266383725390,0,279323268401945389,2629230829057082255785,0,0,0]:=by
 apply udB 1048575 2769 13961 2770 5596 0 2769 0 2770 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2769 13961 16730 = ![38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720]:=by
 apply udB 1048575 2769 13961 13962 1384 1 2768 2 2768 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2769 13961 16731 = ![38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720]:=by
 rw[show (16731:ℕ)=16730+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,736,10629668915,161,169,427916,7563216456,(if q=1 then 18190788219 else 32601067788),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4676 25045 26740487241 228700965 q (669397898*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uqL:rankKerD 4676 2770=46186476111∧localMoment 4676 2770=191307663202020:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 4676 2769=46173723914∧localMoment 4676 2769=191235951347460:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 4677 2770=46208553533∧localMoment 4677 2770=191428846781587:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 4675 2769=46151658615∧localMoment 4675 2769=191114863310695:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 5951 2770=78835450836∧localMoment 5951 2770=391731396932745:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 5949 2769=78754430180∧localMoment 5949 2769=391195144667105:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 5393 2770=63438284811∧localMoment 5393 2770=292178418698223:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 5390 2769=63342204845∧localMoment 5390 2769=291587257995500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQh
namespace ProximityPrize.SubmissionBinaryLower.uAQh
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def ugzCfg : UgZCore.Cfg :=
  ⟨4667,2770,1289,797,0,13965,25045,26742399225,230457601,778696205,778812545,5936200000000000000,true,172884423256,3,⟨true,742,10971223802,156,167,427918,7621146591,18590273241,0,0⟩,⟨true,742,10971223802,156,167,427918,7621146591,33371072769,0,0⟩,38692803,323752354156,3544239930,339478571179267000,3525919828241699744485,57047682488022883965,54404968505580,4909657883130,38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720,45988028658,190219341530517,45975335627,190148022513423,45953320179,190027400184700,45988028658,190219341530517,45931310270,189906829545925,78981217231,392713396685540,78900095495,392176130546460,65301626845,303772132532660,65203792824,303163981405545⟩
abbrev affineWeight := ugzCfg.affineWeight
abbrev rawMargin := ugzCfg.rawMargin
abbrev udx := ugzCfg.udx
private theorem _cert : UgZCore.Cert ugzCfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
theorem ugzAw : ugzCfg.checkAW 17547902625 2770 17542659750 2769 19189602295 (-2578) (-984) (-2578) = true := by decide +kernel
theorem ugzRm10 : ugzCfg.checkRM 1 5 0 (-8622255169654487523258) 30110113588348209 68564317747361238 34277867550192588 (-32947254133692088) 43646158720 (-2987371939244520) = true := by decide +kernel
theorem ugzRm11 : ugzCfg.checkRM 1 42 0 (-8622987951187508416222) 30110112157641126 68564680724604136 34278232156578638 (-32946033515191466) 409881278036 (-2987502934173280) = true := by decide +kernel
theorem ugzRm12 : ugzCfg.checkRM 1 42 37 (-8623495778861135335777) 30109981162712366 68565046668223836 34278598100198338 (-32945893837719866) 775824897736 (-2987240802367110) = true := by decide +kernel
theorem ugzRm20 : ugzCfg.checkRM 2 10 0 (-17244510328236701883640) 60220227138028659 137128635406671762 68555735056365358 (-65894508225073046) 87292317440 (-5974743874652590) = true := by decide +kernel
theorem ugzRm21 : ugzCfg.checkRM 2 84 0 (-17245975891302743669568) 60220224276614493 137129361361157558 68556464269137458 (-65892066988071802) 819762556072 (-5975005864510110) = true := by decide +kernel
theorem ugzRm22 : ugzCfg.checkRM 2 84 74 (-17246991546649997508678) 60219962286756973 137130093248396958 68557196156376858 (-65891787633128602) 1551649795472 (-5974481600897770) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:286469222516≤1000000*t+2277384*n₀+1138549*n₁-1095446*n₃-99008*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check ugzAw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check ugzAw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check ugzRm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check ugzRm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check ugzRm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

namespace F78
def ugzCfg : UgZCore.Cfg :=
  ⟨4676,2770,1281,1012,1,13965,25045,26810458629,231043913,776724552,776840892,5936200000000000000,true,171573227399,3,⟨true,744,10791548503,159,167,427918,7640493976,18429945327,0,0⟩,⟨true,744,10791548503,159,167,427918,7640493976,33040743378,0,0⟩,38692803,323752354156,3544239930,339478571179267000,3525919828241699744485,57047682488022883965,54404968505580,4909657883130,38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720,46186476111,191307663202020,46173723914,191235951347460,46151658615,191114863310695,46208553533,191428846781587,46151658615,191114863310695,79010387133,392909994604947,78929245175,392372525553255,71363414381,342368796500788,71259980360,341705214867465⟩
abbrev udx := ugzCfg.udx
private theorem _cert : UgZCore.Cert ugzCfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
theorem ugzAw : ugzCfg.checkAW 17547902625 2770 17542659750 2769 19182627743 (-2562) (-538) (-2560) = true := by decide +kernel
theorem ugzRm10 : ugzCfg.checkRM 1 5 0 (-8600949023828595297894) 30033874185312582 68545592070236384 34268515461790210 (-32951867581570190) 2901035215242 (-2979807791092670) = true := by decide +kernel
theorem ugzRm11 : ugzCfg.checkRM 1 42 0 (-8601669781801050249554) 30033872754605499 68545952766639812 34268877791025764 (-32950467517007774) 3262794081218 (-2979938786021430) = true := by decide +kernel
theorem ugzRm12 : ugzCfg.checkRM 1 42 37 (-8602176619446436414309) 30033741759676739 68546316439081112 34269241463467064 (-32950391148634074) 3626182625218 (-2979676654215260) = true := by decide +kernel
theorem ugzRm20 : ugzCfg.checkRM 2 10 0 (-17201898036584243259760) 60067748331957405 137091184052222650 68537030879460900 (-65903735120715906) 5802070426804 (-5959615578348890) = true := by decide +kernel
theorem ugzRm21 : ugzCfg.checkRM 2 84 0 (-17203339552529153163080) 60067745470543239 137091905445029506 68537755537932008 (-65900934991591074) 6525588158756 (-5959877568206410) = true := by decide +kernel
theorem ugzRm22 : ugzCfg.checkRM 2 84 74 (-17204353227819925492590) 60067483480685719 137092632789912106 68538482882814608 (-65900782254843674) 7252365246756 (-5959353304594070) = true := by decide +kernel
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end F78
