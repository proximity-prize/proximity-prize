import ProximityPrize.SubmissionBinaryLower.BetaPlans76x1
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund376
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (cut)
open udH (diagonalTop)
open udj (three)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcStep0:
  affineMoments 1048575 2740 4888 2741 = ![3757911,6864450760,0,7197888023441620,14793459360178389505,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2740 4888 4889 = ![9644505,29318864110,0,30743016438755470,106979643777833077825,0,0,0]:=by
 apply udB 1048575 2740 4888 2741 1074 0 2740 0 2741 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2740 4888 7629 = ![13398305,51097786990,3430348480,53579843640709680,241116834993341519060,22510779852356262755,21467979783320,4700436413080]:=by
 apply udB 1048575 2740 4888 4889 1370 1 2739 2 2739 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2740 4888 7629 = ![13398305,51097786990,3430348480,53579843640709680,241116834993341519060,22510779852356262755,21467979783320,4700436413080]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2739 4884 2740 = ![3755170,6856940420,0,7190012872431290,14771881446410085305,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2739 4884 4884 = ![9628658,29243740468,0,30664243690489178,106603109173975659113,0,0,0]:=by
 apply udB 1048575 2739 4884 2740 1072 0 2739 0 2740 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2739 4884 4885 = ![9631397,29257117744,0,30678270763921187,106671617400617591069,0,0,0]:=by
 rw[show (4885:ℕ)=4884+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2739 4884 7623 = ![13382457,51003886725,3426591941,53481382198737702,240511969575653241400,22469955927391791071,21429047007643,4693571967799]:=by
 apply udB 1048575 2739 4884 4885 1369 1 2739 2 2737 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 2739 4884 7624 = ![13382458,51003894348,3426594680,53481390192022188,240512030508460878178,22469977820997998225,21429067887040,4693579469920]:=by
 rw[show (7624:ℕ)=7623+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2739 4884 7624 = ![13382458,51003894348,3426594680,53481390192022188,240512030508460878178,22469977820997998225,21429067887040,4693579469920]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1510,2740,1230,398,133,4888,15848,17221336279,204775923,782645316,782760396,5939915999411919616,
  ⟨true,736,10300583439,107,162,427843,7557833237,16858073478,0,0⟩,⟨true,736,10300583439,107,162,427843,7557833237,30437434783,0,0⟩,
  13398305,51097786990,3430348480,53579843640709680,241116834993341519060,22510779852356262755,21467979783320,4700436413080,
  13382458,51003894348,3426594680,53481390192022188,240512030508460878178,22469977820997998225,21429067887040,4693579469920,
  4154940,58521728635,
  3689081474,8047679276637,3694353920,8061292542075,3699630615,8074921244130,3700771420,8079194699660,13695121429,39840605613567,13721391180,39939967466565,6149538060,14841237786645,6126589220,14772195432690,4441045430,10034326061725,4427997820,9997619702700,4433844161,10013375038341⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 7998530100 2740 7993287225 2739 9618265519 (-2460) (-1664) 266 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2724184023480230609114) 10473667012842548 15327417801894038 7067883850090468 (-8935957388254340) (-1184999212724960) 277885504577576 1196223277734212 (-2937872212031720) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2725295030774182380200) 10473666517691602 15327781852521514 7068248291193374 (-8935378792410618) (-1184634381461050) 277731612467288 1196223277734212 (-2937998996034880) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2725785954709958183270) 10473539733688442 15328123523397514 7068589962069374 (-8935147678452218) (-1184292710585050) 277694667567688 1196223277734212 (-2937745289137960) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5448368043479790787946) 20947334012302638 30654835584203924 14135767691150174 (-17871914765090974) (-2369998423935790) 555771008800042 2392446553939988 (-5875744420309640) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5450590058067694330118) 20947333022000746 30655563685458876 14136496573355986 (-17870757573403530) (-2369268761407970) 555463224579466 2392446553939988 (-5875997988315960) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5451571905939245936258) 20947079453994426 30656247027210876 14137179915107986 (-17870295345486730) (-2368585419655970) 555389334780266 2392446553939988 (-5875490574522120) = true := by decide +kernel
theorem deepBudgetBoth79 {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hBPdeep1:4364467*n₃+38338*E+1088896*tau+1048580494976≤4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (newbxdeep0:4477129*n₃+728414*E+1015240*tau+1048580232832≤4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄):
  2740*(t+4*n₀+2*n₁-2*n₃-235440)+266*E≤204775924:=by
 linarith only[hr_le,hn0,hn3,hE,hr,hNoDirect,hBPdeep1,newbxdeep0]
theorem paidDeepBoth79 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hGlo:2*n₃+285440≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hBPdeep1:4364467*n₃+38338*E+1088896*tau+1048580494976≤4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (newbxdeep0:4477129*n₃+728414*E+1015240*tau+1048580232832≤4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGlo,hn0,hn3,hr,hNoDirect,hBPdeep1,newbxdeep0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGlo,hn0,hn3,hr,hNoDirect,hBPdeep1,newbxdeep0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hn0,hn3,hE,hr,hNoDirect,hBPdeep1,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hn0,hn3,hE,hr,hNoDirect,hBPdeep1,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hn0,hn3,hE,hr,hNoDirect,hBPdeep1,newbxdeep0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hn0,hn3,hE,hr,hNoDirect,hBPdeep1,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hn0,hn3,hE,hr,hNoDirect,hBPdeep1,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hn0,hn3,hE,hr,hNoDirect,hBPdeep1,newbxdeep0]

theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5673535)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤292845)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2740:ℤ)*G_val f.WF f.k (Az z)+2*(133:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤204775923+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund376


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund776
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (cut)
open udH (diagonalTop)
open udj (three)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcStep0:
  affineMoments 1048575 2740 5557 2741 = ![3757911,6864450760,0,7197888023441620,14793459360178389505,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2740 5557 5557 = ![11475159,38879454792,0,40768010305595220,159406555150421458945,0,0,0]:=by
 apply udB 1048575 2740 5557 2741 1408 0 2740 0 2741 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2740 5557 5558 = ![11477899,38894680972,0,40783976093536290,159495277034009984935,0,0,0]:=by
 rw[show (5558:ℕ)=5557+1 by decide,momentsNext,ufcStep1]
 decide +kernel
private theorem ufcStep3:
  affineMoments 1048575 2740 5557 8298 = ![15231699,63184894682,3430347110,66254080077557750,325949790857915329210,24917145984698091055,23762871548180,4700432657910]:=by
 apply udB 1048575 2740 5557 5558 1370 1 2740 2 2738 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2740 5557 8298 = ![15231699,63184894682,3430347110,66254080077557750,325949790857915329210,24917145984698091055,23762871548180,4700432657910]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2739 5553 2740 = ![3755170,6856940420,0,7190012872431290,14771881446410085305,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2739 5553 5554 = ![11464123,38822114738,0,40707884977443893,159087848914086679433,0,0,0]:=by
 apply udB 1048575 2739 5553 2740 1407 0 2739 0 2740 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2739 5553 8292 = ![15215183,63078344228,3426593310,66142353965485083,325199165888419904158,24873710683740496655,23721448367920,4693575717490]:=by
 apply udB 1048575 2739 5553 5554 1369 1 2738 2 2738 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2739 5553 8293 = ![15215183,63078344228,3426593310,66142353965485083,325199165888419904158,24873710683740496655,23721448367920,4693575717490]:=by
 rw[show (8293:ℕ)=8292+1 by decide,momentsNext,ufaStep2]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2739 5553 8293 = ![15215183,63078344228,3426593310,66142353965485083,325199165888419904158,24873710683740496655,23721448367920,4693575717490]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1755,2740,1012,38,107,5557,16517,17872237679,237716860,674424703,674539783,5939915999411919616,
  ⟨true,848,11105051022,103,142,427863,8708712626,18714836783,0,0⟩,⟨true,848,11105051022,103,142,427863,8708712626,33624814773,0,0⟩,
  15231699,63184894682,3430347110,66254080077557750,325949790857915329210,24917145984698091055,23762871548180,4700432657910,
  15215183,63078344228,3426593310,66142353965485083,325199165888419904158,24873710683740496655,23721448367920,4693575717490,
  3820300,55718250214,
  5110254444,11868999487632,5116597785,11886701126625,5122945620,11904420743865,5124486510,11910444596505,14000917435,40960679959395,14027557788,41062080047127,5369111605,12597522702050,5347958835,12536017314120,5830074684,13913474389668,5814675890,13867177304805,5821505760,13886864135235⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 8700026775 2740 8694783900 2739 9427431447 (-2024) (-1948) 214 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2706263268339080278698) 10261432136660689 16463430165086442 7901192185967592 (-9143387486551068) (-654984099913140) 233486479473558 821797292619264 (-2531631163661490) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2707203457703501255324) 10261431573698918 16463722304404248 7901484795025188 (-9143069213116576) (-654691021448310) 233358053155838 821797292619264 (-2531757947613960) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2707570445339580097634) 10261304789746448 16464003418978648 7901765909599588 (-9142798654227776) (-654409906873910) 233328330567438 821797292619264 (-2531504240818420) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5412526532665539700144) 20522864258106195 32926860305761742 15802384360219712 (-18286774959544734) (-1309968198855070) 466972958600864 1643594584020012 (-5063262323569180) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5414406911394381653396) 20522863132182653 32927444584397354 15802969578334904 (-18286138412675750) (-1309382041925410) 466716105965424 1643594584020012 (-5063515891474120) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5415140886666539338016) 20522609564277713 32928006813546154 15803531807483704 (-18285597294898150) (-1308819812776610) 466656660788624 1643594584020012 (-5063008477883040) = true := by decide +kernel
theorem paidJ0Both79 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hGlo:2*n₃+285440≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hBPzero0:393693*n₃+38338*E+763068*tau+1101014013568≤4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (hBPzero1:393693*n₃+38338*E+1689698*tau+1101014800000≤4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄)
  (extrahr:0≤r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hEhi,hNoDirect,hTrade])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hEhi,hNoDirect,hTrade])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hGlo,hn0,hEhi,hTrade,hBPzero0,hBPzero1,extrahr]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hGlo,hn0,hEhi,hTrade,hBPzero0,hBPzero1,extrahr]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hGlo,hn0,hEhi,hTrade,hBPzero0,hBPzero1,extrahr]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hGlo,hn0,hEhi,hTrade,hBPzero0,hBPzero1,extrahr]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hGlo,hn0,hEhi,hTrade,hBPzero0,hBPzero1,extrahr]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hGlo,hn0,hEhi,hTrade,hBPzero0,hBPzero1,extrahr]

theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5673535)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤292845)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2740:ℤ)*G_val f.WF f.k (Az z)+2*(107:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤237716860+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund776

