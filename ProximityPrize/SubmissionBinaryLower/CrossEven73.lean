import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
/-! An independent interpolation plan for the logarithmic branch with a fourth-power numerator.
At each regular site we keep the exact mixed-height width for every ordinate. -/
namespace ProximityPrize.SubmissionBinaryLower.uAQg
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
private theorem uwF:affineMoments 1048575 2770 11163 2771 = ![3840606,7092319080,0,7436824933151460,15451863004855446015,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2770 11163 11163 = ![27090642,169063696972,0,177275930310766960,1341713994795138146755,0,0,0]:=by
 apply udB 1048575 2770 11163 2771 4196 0 2770 0 2771 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2770 11163 11164 = ![27093412,169094618482,0,177308353829280145,1342075938532300830910,0,0,0]:=by
 rw[show (11164:ℕ)=11163+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2770 11163 13934 = ![30929862,215465149762,3544239930,225931326581561350,1931488509174390306790,46634325808374384465,44474008221720,4909657883130]:=by
 apply udB 1048575 2770 11163 11164 1385 1 2770 2 2768 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2769 11159 2770 = ![3837835,7084643410,0,7428776421319045,15429568627079656465,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2769 11159 11160 = ![27073940,168912498780,0,177117387701337400,1340150027976975767260,0,0,0]:=by
 apply udB 1048575 2769 11159 2770 4195 0 2769 0 2770 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2769 11159 13928 = ![30907620,215232937380,3540403480,225687834529359120,1928714785077137442480,46567140946267301740,44409935673040,4902573239720]:=by
 apply udB 1048575 2769 11159 11160 1384 1 2768 2 2768 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2769 11159 13929 = ![30907620,215232937380,3540403480,225687834529359120,1928714785077137442480,46567140946267301740,44409935673040,4902573239720]:=by
 rw[show (13929:ℕ)=13928+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,863,11166155709,137,144,428101,8866708171,(if q=1 then 20030766728 else 35629273537),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 3691 22243 23902530427 225766006 q (669412051*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uqL:rankKerD 3691 2770=27130952746∧localMoment 3691 2770=95340488932805:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 3691 2769=27123714579∧localMoment 3691 2769=95303417378975:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 3692 2770=27147572283∧localMoment 3692 2770=95416000930692:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 3690 2769=27107105195∧localMoment 3690 2769=95227973527100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 4958 2770=52631849076∧localMoment 4958 2770=227575990227828:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 4956 2769=52569911894∧localMoment 4956 2769=227218972473540:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 4787 2770=48670897758∧localMoment 4787 2770=205077923975757:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 4784 2769=48589378760∧localMoment 4784 2769=204620684051940:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQg
namespace ProximityPrize.SubmissionBinaryLower.uAQg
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
private def _cfg : UgZCore.Cfg :=
  ⟨3691, 2770, 1267, 1096, 1, 11163, 22243, 23902530427, 225766006, 669295711, 669412051, 5936200000000000000, true, 130889687726, 3,
   ⟨true,863,11166155709,137,144,428101,8866708171,20030766728,0,0⟩, ⟨true,863,11166155709,137,144,428101,8866708171,35629273537,0,0⟩,
   30929862, 215465149762, 3544239930, 225931326581561350, 1931488509174390306790, 46634325808374384465, 44474008221720, 4909657883130,
   30907620, 215232937380, 3540403480, 225687834529359120, 1928714785077137442480, 46567140946267301740, 44409935673040, 4902573239720,
   27130952746, 95340488932805, 27123714579, 95303417378975, 27107105195, 95227973527100, 27147572283, 95416000930692, 27107105195, 95227973527100, 52631849076, 227575990227828, 52569911894, 227218972473540, 48670897758, 205077923975757, 48589378760, 204620684051940⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqJ, uqM, uqJ, uqQ, uqP, uqO, uqN⟩
private theorem _aw : _cfg.checkAW 14609795475 2770 14604552600 2769 16216068407 (-2534) (-342) (-2532) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5778249388276689875298) 20686122146649960 44458678566311066 22225650639785840 (-22341395663751890) 1385900052022 (-2567673163771120) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5779097649878397323430) 20686121003068020 44459036054119856 22226009356689046 (-22340119903480014) 1744046896672 (-2567804158699880) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5779600448774391239285) 20685990008139260 44459395751998956 22226369054568146 (-22340071357041714) 2103460878472 (-2567542026893710) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-11556498767920333400322) 41372244262392300 88917357066195674 44451301246363990 (-44682791294123040) 2771800102028 (-5135346323705790) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-11558195291123748296586) 41372241975228420 88918072041813254 44452018680170402 (-44680239773579288) 3488093791328 (-5135608313563310) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-11559200888915736128296) 41371979985370900 88918791437571454 44452738075928602 (-44680142680702688) 4206921754928 (-5135084049950970) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:279936805965≤1000000*t+2143824*n₀+1071734*n₁-1075335*n₃-123822*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

end ProximityPrize.SubmissionBinaryLower.uAQg

set_option linter.all false
/-! An independent interpolation plan for the logarithmic branch with a fourth-power numerator.
At each regular site we keep the exact mixed-height width for every ordinate. -/
namespace ProximityPrize.SubmissionBinaryLower.Cross43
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
private theorem uwF:affineMoments 1048575 2770 10705 2771 = ![3840606,7092319080,0,7436824933151460,15451863004855446015,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2770 10705 10705 = ![25821753,155190298976,0,162728633764205360,1182637868776029890220,0,0,0]:=by
 apply udB 1048575 2770 10705 2771 3967 0 2770 0 2771 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2770 10705 10706 = ![25824523,155219951826,0,162759726997559045,1182970721839081088145,0,0,0]:=by
 rw[show (10706:ℕ)=10705+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2770 10705 13476 = ![29660973,199833389006,3544239930,209540254803932750,1728688485980539299135,44932213974227698965,42850746333780,4909657883130]:=by
 apply udB 1048575 2770 10705 10706 1385 1 2770 2 2768 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2769 10701 2770 = ![3837835,7084643410,0,7428776421319045,15429568627079656465,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2769 10701 10702 = ![25805509,155047913620,0,162579332073016069,1181218560099536381065,0,0,0]:=by
 apply udB 1048575 2769 10701 2770 3966 0 2769 0 2770 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2769 10701 13470 = ![29639189,199612526780,3540403480,209308664240289789,1726136015178598982525,44866871557066523740,42788430879200,4902573239720]:=by
 apply udB 1048575 2769 10701 10702 1384 1 2768 2 2768 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2769 10701 13471 = ![29639189,199612526780,3540403480,209308664240289789,1726136015178598982525,44866871557066523740,42788430879200,4902573239720]:=by
 rw[show (13471:ℕ)=13470+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,863,10870901200,137,144,428101,8866705760,(if q=1 then 19735509808 else 35038759697),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 3519 21785 23270580575 225766006 q (669414667*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uqL:rankKerD 3519 2770=24354831380∧localMoment 3519 2770=82951591933705:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 3519 2769=24348357065∧localMoment 3519 2769=82918992336875:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 3520 2770=24370497865∧localMoment 3520 2770=83020231473620:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 3518 2769=24332700389∧localMoment 3518 2769=82850416556972:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 4705 2770=46828970995∧localMoment 4705 2770=194843070691775:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 4703 2769=46771580729∧localMoment 4703 2769=194524945306827:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 3957 2770=31747042133∧localMoment 3957 2770=116903092010947:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 3954 2769=31684274495∧localMoment 3954 2769=116598236394460:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.Cross43
namespace ProximityPrize.SubmissionBinaryLower.Cross43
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
private def _cfg : UgZCore.Cfg :=
  ⟨3519, 2770, 1186, 438, 1, 10705, 21785, 23270580575, 225766006, 669298327, 669414667, 5936200000000000000, true, 119044426815, 3,
   ⟨true,863,10870901200,137,144,428101,8866705760,19735509808,0,0⟩, ⟨true,863,10870901200,137,144,428101,8866705760,35038759697,0,0⟩,
   29660973, 199833389006, 3544239930, 209540254803932750, 1728688485980539299135, 44932213974227698965, 42850746333780, 4909657883130,
   29639189, 199612526780, 3540403480, 209308664240289789, 1726136015178598982525, 44866871557066523740, 42788430879200, 4902573239720,
   24354831380, 82951591933705, 24348357065, 82918992336875, 24332700389, 82850416556972, 24370497865, 83020231473620, 24332700389, 82850416556972, 46828970995, 194843070691775, 46771580729, 194524945306827, 31747042133, 116903092010947, 31684274495, 116598236394460⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqJ, uqM, uqJ, uqQ, uqP, uqO, uqN⟩
private theorem _aw : _cfg.checkAW 14129548125 2770 14124305250 2769 15368303703 (-2372) (-1496) (-2370) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5519176119097270771620) 19837259880253267 41908293751600834 20950456922051944 (-20673277249339044) 1230736991844 (-2567684957018420) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5520008207205214325982) 19837258783603274 41908628367444854 20950792696489988 (-20672524825990976) 1565941422170 (-2567815951947180) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5520458837508956369737) 19837127788674514 41908965069642654 20951129398687788 (-20672312470810576) 1902359722670 (-2567553820141010) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-11038352229948578992804) 39674519730867345 83816587440586042 41900913812801614 (-41346554467789852) 2461473981900 (-5135369910200390) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-11040016406164466101528) 39674517537567359 83817256672274082 41901585361677702 (-41345049621093716) 3131882842552 (-5135631900057910) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-11040917666771950189038) 39674255547709839 83817930076669682 41902258766073302 (-41344624910732916) 3804719443552 (-5135107636445570) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:2372*(n₀+n₁)+2770*tau≤567090294 ∧
    278453439844≤1000000*t+2110680*n₀+1055170*n₁-1040835*n₃-129311*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 obtain ⟨room,row⟩:=row
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,room]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,room]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
