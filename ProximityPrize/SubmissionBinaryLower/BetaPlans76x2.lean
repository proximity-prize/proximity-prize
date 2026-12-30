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
 ⟨1510,2740,1230,398,133,4888,15848,17215072879,204775923,782645316,782760396,5939915999411919616,
  ⟨true,737,10296820325,107,162,427923,7566694593,17068310540,0,0⟩,⟨true,737,10296820325,107,162,427923,7566694593,30750908808,0,0⟩,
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
private theorem _aw : cfg.checkAW 7998530100 2740 7993287225 2739 9618507119 (-2460) (-1664) 266 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2721187566588902293914) 10473667012842548 15327417801894038 7067883850090468 (-8935957388254340) (-1184999212724960) 277885504577576 1196223277734212 (-2937872212031720) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2722298454254385511400) 10473666517691602 15327781852521514 7068248291193374 (-8935378792410618) (-1184634381461050) 277731612467288 1196223277734212 (-2937998996034880) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2722789411746130274470) 10473539733688442 15328123523397514 7068589962069374 (-8935147678452218) (-1184292710585050) 277694667567688 1196223277734212 (-2937745289137960) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5442375129700962792746) 20947334012302638 30654835584203924 14135767691150174 (-17871914765090974) (-2369998423935790) 555771008800042 2392446553939988 (-5875744420309640) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5444596905031929227718) 20947333022000746 30655563685458876 14136496573355986 (-17870757573403530) (-2369268761407970) 555463224579466 2392446553939988 (-5875997988315960) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5445578820015418753858) 20947079453994426 30656247027210876 14137179915107986 (-17870295345486730) (-2368585419655970) 555389334780266 2392446553939988 (-5875490574522120) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+300680≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+308680)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+8000)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344≤4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄)
  (hBPfour0:6519689*n₃+38338*E+1414614*tau+1048584951424≤4000000*t+6509541*n₀+3641981*n₁+5679*f+22467*r₄)
  (hBPfour1:6278625*n₃+38338*E+1665095*tau+1048583902848≤4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour2:7480163*n₃+728414*E+100359*tau+1048584689280≤4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour3:6071933*n₃+728414*E+1906817*tau+1048584164992≤4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour4:393693*n₃+728414*E+1274872*tau+1048583378560≤4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2740:ℤ)*G_val f.WF f.k (Az z)+2*(133:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤204775923+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund376


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund476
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
  affineMoments 1048575 2690 5409 2691 = ![3622086,6495607560,0,6811128449423220,13743154428823702155,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2690 5409 5409 = ![10934865,36108706800,0,37862674151146320,144207017131069038000,0,0,0]:=by
 apply udB 1048575 2690 5409 2691 1359 0 2690 0 2691 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2690 5409 5410 = ![10937555,36123257010,0,37877931133980365,144289542151218387405,0,0,0]:=by
 rw[show (5410:ℕ)=5409+1 by decide,momentsNext,ufcStep1]
 decide +kernel
private theorem ufcStep3:
  affineMoments 1048575 2690 5409 8100 = ![14555605,58939282870,3245993410,61802238961759750,296685337650020816575,22989214458343735705,21924250536900,4366672182210]:=by
 apply udB 1048575 2690 5409 5410 1345 1 2690 2 2688 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2690 5409 8100 = ![14555605,58939282870,3245993410,61802238961759750,296685337650020816575,22989214458343735705,21924250536900,4366672182210]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2689 5405 2690 = ![3619395,6488368770,0,6803538038818365,13722736224296642205,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2689 5405 5406 = ![10924077,36054069844,0,37805383223168797,143911169162958083269,0,0,0]:=by
 apply udB 1048575 2689 5405 2690 1358 0 2689 0 2690 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2689 5405 8094 = ![14539437,58837466004,3242375360,61695476370505437,295985413409355394149,22948290785042771680,21885222634240,4360183813440]:=by
 apply udB 1048575 2689 5405 5406 1344 1 2688 2 2688 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2689 5405 8095 = ![14539437,58837466004,3242375360,61695476370505437,295985413409355394149,22948290785042771680,21885222634240,4360183813440]:=by
 rw[show (8095:ℕ)=8094+1 by decide,momentsNext,ufaStep2]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2689 5405 8095 = ![14539437,58837466004,3242375360,61695476370505437,295985413409355394149,22948290785042771680,21885222634240,4360183813440]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1698,2690,993,978,111,5409,16169,17649070389,209042679,766710794,766823774,5939915999411919616,
  ⟨true,751,10655906295,106,159,427926,7710528977,17568142438,0,0⟩,⟨true,751,10655906295,106,159,427926,7710528977,31680200467,0,0⟩,
  14555605,58939282870,3245993410,61802238961759750,296685337650020816575,22989214458343735705,21924250536900,4366672182210,
  14539437,58837466004,3242375360,61695476370505437,295985413409355394149,22948290785042771680,21885222634240,4360183813440,
  3684030,52571856491,
  4684127280,10612753786440,4690131266,10629074095081,4696139639,10645411469152,4697582090,10650923555240,12969504130,37048603760225,12994837206,37142695979025,12832488616,36561396364495,12796590114,36429934802877,5392209915,12573787117815,5377574176,12530833309436,5384071224,12549112477812⟩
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
private theorem _aw : cfg.checkAW 8492408925 2690 8487166050 2689 9179681231 (-1986) (-30) 222 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2931680953071876095584) 11147484390959226 17664714930311260 8451378786170062 (-10923895301636196) (-755230271630536) 266854637254246 953515279936980 (-2773975175823890) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2932578871818685420922) 11147483853000057 17664992115385760 8451656415864164 (-10923165301762282) (-754952197641470) 266726094388672 953515279936980 (-2774095143712210) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2932922536499302886557) 11147363885111737 17665257976935860 8451922277414264 (-10923161285726782) (-754686336091370) 266696375725972 953515279936980 (-2773855074067720) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5863361902320105014108) 22294968767379015 35329429837582858 16902757561317208 (-21847790589024560) (-1510460542276016) 533709274160396 1907030558630316 (-5547950348029730) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5865157739813723664784) 22294967691460677 35329984207731858 16903312820705412 (-21846330589276732) (-1509904394297884) 533452188429248 1907030558630316 (-5548190283806370) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5865845069174958596054) 22294727755684037 35330515930832058 16903844543805612 (-21846322557205732) (-1509372671197684) 533392751103848 1907030558630316 (-5547710144517390) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+300680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+8000≤E)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344≤4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄)
  (hBPfour0:6519689*n₃+38338*E+1414614*tau+1048584951424≤4000000*t+6509541*n₀+3641981*n₁+5679*f+22467*r₄)
  (hBPfour1:6278625*n₃+38338*E+1665095*tau+1048583902848≤4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour2:7480163*n₃+728414*E+100359*tau+1048584689280≤4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour3:6071933*n₃+728414*E+1906817*tau+1048584164992≤4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour4:393693*n₃+728414*E+1274872*tau+1048583378560≤4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2690:ℤ)*G_val f.WF f.k (Az z)+2*(111:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤209042679+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund476


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund676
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
  affineMoments 1048575 2636 5131 2637 = ![3478203,6112362072,0,6409267003466364,12672723182603868219,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2636 5131 5131 = ![10053634,31648048984,0,33185341242442252,120231451682600934421,0,0,0]:=by
 apply udB 1048575 2636 5131 2637 1247 0 2636 0 2637 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2636 5131 5132 = ![10056270,31661574300,0,33199523547194022,120304221088282266291,0,0,0]:=by
 rw[show (5132:ℕ)=5131+1 by decide,momentsNext,ufcStep1]
 decide +kernel
private theorem ufcStep3:
  affineMoments 1048575 2636 5131 7768 = ![13530518,52542383382,3054442594,55094611824939914,253303648760688957624,20655729719292519481,19698863464744,4026518514930]:=by
 apply udB 1048575 2636 5131 5132 1318 1 2636 2 2634 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2636 5131 7768 = ![13530518,52542383382,3054442594,55094611824939914,253303648760688957624,20655729719292519481,19698863464744,4026518514930]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2635 5127 2636 = ![3475566,6105410940,0,6401978223705030,12653509959152991795,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2635 5127 5128 = ![10043232,31597807142,0,33132658919958830,119972548041976399965,0,0,0]:=by
 apply udB 1048575 2635 5127 2636 1246 0 2635 0 2636 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2635 5127 7762 = ![13514844,52447730212,3050968346,54995360904619000,252680459905727798740,20617838788398707185,19662727813932,4020413103990]:=by
 apply udB 1048575 2635 5127 5128 1317 1 2634 2 2634 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2635 5127 7763 = ![13514844,52447730212,3050968346,54995360904619000,252680459905727798740,20617838788398707185,19662727813932,4020413103990]:=by
 rw[show (7763:ℕ)=7762+1 by decide,momentsNext,ufaStep2]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2635 5127 7763 = ![13514844,52447730212,3050968346,54995360904619000,252680459905727798740,20617838788398707185,19662727813932,4020413103990]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1607,2636,1029,112,116,5131,15675,16964053155,221189238,724709062,724819774,5939915999411919616,
  ⟨true,785,10749378236,101,152,427933,8059834421,18062296690,0,0⟩,⟨true,785,10749378236,101,152,427933,8059834421,32468166509,0,0⟩,
  13530518,52542383382,3054442594,55094611824939914,253303648760688957624,20655729719292519481,19698863464744,4026518514930,
  13514844,52447730212,3050968346,54995360904619000,252680459905727798740,20617838788398707185,19662727813932,4020413103990,
  3626196,50271486986,
  4086402760,8937971119055,4091924991,8952411825390,4097451464,8966868339538,4098743492,8971657456658,12193459865,34124730603865,12217773012,34213200030591,4744978620,10694066401950,4725489626,10639652522785,4769060686,10759432365769,4755529156,10721110312220,4761550129,10737452792213⟩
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
private theorem _aw : cfg.checkAW 8144282025 2636 8139039150 2635 9061924055 (-2058) (-1834) 232 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2568278029641660591614) 9794277416526740 15246058823303380 7235917652546808 (-8584430504669178) (-768075118177318) 244094595895868 925401294398464 (-2517798131900542) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2569159765545875592098) 9794276916477512 15246336166910374 7236195405112804 (-8584087624859100) (-767796956966228) 243966529633288 925401294398464 (-2517911017729344) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2569514531913238431148) 9794164030648710 15246600716998582 7236459955201012 (-8583851869338316) (-767532406878020) 243936706688456 925401294398464 (-2517685117524564) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5136556055739511120598) 19588554819538636 30492117625569222 14471835295109024 (-17168860997492938) (-1536150235294766) 488189191454872 1850802587520000 (-5035596260326836) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5138319527547941121566) 19588553819440180 30492672312783210 14472390800241016 (-17168175237872782) (-1535593912872586) 487933058929712 1850802587520000 (-5035822031984440) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5139029060282666799666) 19588328047782576 30493201412959626 14472919900417432 (-17167703726831214) (-1535064812696170) 487873413040048 1850802587520000 (-5035370231574880) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+308680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+8000)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344≤4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄)
  (hBPfour0:6519689*n₃+38338*E+1414614*tau+1048584951424≤4000000*t+6509541*n₀+3641981*n₁+5679*f+22467*r₄)
  (hBPfour1:6278625*n₃+38338*E+1665095*tau+1048583902848≤4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour2:7480163*n₃+728414*E+100359*tau+1048584689280≤4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour3:6071933*n₃+728414*E+1906817*tau+1048584164992≤4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour4:393693*n₃+728414*E+1274872*tau+1048583378560≤4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2636:ℤ)*G_val f.WF f.k (Az z)+2*(116:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤221189238+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund676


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
 ⟨1755,2740,1012,38,107,5557,16517,17866841479,237716860,674424703,674539783,5939915999411919616,
  ⟨true,848,11101630425,103,142,427943,8707085145,18959727895,0,0⟩,⟨true,848,11101630425,103,142,427943,8707085145,33990441132,0,0⟩,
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
private theorem _aw : cfg.checkAW 8700026775 2740 8694783900 2739 9427712247 (-2024) (-1948) 214 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2703135502302447898698) 10261432136660689 16463430165086442 7901192185967592 (-9143387486551068) (-654984099913140) 233486479473558 821797292619264 (-2531631163661490) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2704075533587203578524) 10261431573698918 16463722304404248 7901484795025188 (-9143069213116576) (-654691021448310) 233358053155838 821797292619264 (-2531757947613960) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2704442560223762900834) 10261304789746448 16464003418978648 7901765909599588 (-9142798654227776) (-654409906873910) 233328330567438 821797292619264 (-2531504240818420) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5406271000596912632944) 20522864258106195 32926860305761742 15802384360219712 (-18286774959544734) (-1309968198855070) 466972958600864 1643594584020012 (-5063262323569180) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5408151063166423992596) 20522863132182653 32927444584397354 15802969578334904 (-18286138412675750) (-1309382041925410) 466716105965424 1643594584020012 (-5063515891474120) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5408885116439542637216) 20522609564277713 32928006813546154 15803531807483704 (-18285597294898150) (-1308819812776610) 466656660788624 1643594584020012 (-5063008477883040) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+308680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+8000≤E)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344≤4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄)
  (hBPfour0:6519689*n₃+38338*E+1414614*tau+1048584951424≤4000000*t+6509541*n₀+3641981*n₁+5679*f+22467*r₄)
  (hBPfour1:6278625*n₃+38338*E+1665095*tau+1048583902848≤4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour2:7480163*n₃+728414*E+100359*tau+1048584689280≤4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour3:6071933*n₃+728414*E+1906817*tau+1048584164992≤4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour4:393693*n₃+728414*E+1274872*tau+1048583378560≤4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2740:ℤ)*G_val f.WF f.k (Az z)+2*(107:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤237716860+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund776

