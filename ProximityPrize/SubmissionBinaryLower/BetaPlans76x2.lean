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
  affineMoments 1048575 2740 5445 2741 = ![3757911,6864450760,0,7197888023441620,14793459360178389505,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2740 5445 5445 = ![11168223,37191153296,0,38997699984852620,149668626660760351265,0,0,0]:=by
 apply udB 1048575 2740 5445 2741 1352 0 2740 0 2741 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2740 5445 5446 = ![11170963,37206072596,0,39013343986097690,149753808247539757415,0,0,0]:=by
 rw[show (5446:ℕ)=5445+1 by decide,momentsNext,ufcStep1]
 decide +kernel
private theorem ufcStep3:
  affineMoments 1048575 2740 5445 8186 = ![14924763,61075860706,3430347110,64042600196599150,310552392961681054170,24514284647960847055,23378672671860,4700432657910]:=by
 apply udB 1048575 2740 5445 5446 1370 1 2740 2 2738 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2740 5445 8186 = ![14924763,61075860706,3430347110,64042600196599150,310552392961681054170,24514284647960847055,23378672671860,4700432657910]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2739 5441 2740 = ![3755170,6856940420,0,7190012872431290,14771881446410085305,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2739 5441 5442 = ![11157299,37135349770,0,38939185821242069,149364088855293373985,0,0,0]:=by
 apply udB 1048575 2739 5441 2740 1351 0 2739 0 2740 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2739 5441 8180 = ![14908359,60971460540,3426593310,63933128822459259,309827422919692877430,24471290194776772655,23337669917200,4693575717490]:=by
 apply udB 1048575 2739 5441 5442 1369 1 2738 2 2738 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2739 5441 8181 = ![14908359,60971460540,3426593310,63933128822459259,309827422919692877430,24471290194776772655,23337669917200,4693575717490]:=by
 rw[show (8181:ℕ)=8180+1 by decide,momentsNext,ufaStep2]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2739 5441 8181 = ![14908359,60971460540,3426593310,63933128822459259,309827422919692877430,24471290194776772655,23337669917200,4693575717490]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1698,2740,1041,994,133,5445,16405,17870122143,202147999,747797568,747912648,5939900000000000000,
  ⟨true,773,10688654557,107,155,428090,7941302891,18627860296,0,0⟩,⟨true,773,10688654557,107,155,428090,7941302891,33286151807,0,0⟩,
  14924763,61075860706,3430347110,64042600196599150,310552392961681054170,24514284647960847055,23378672671860,4700432657910,
  14908359,60971460540,3426593310,63933128822459259,309827422919692877430,24471290194776772655,23337669917200,4693575717490,
  3901668,56509070062,
  4756080080,10889376326040,4762168916,10906070865606,4768262189,10922782776027,4769704640,10928366984665,13683872356,39799542747426,13710128410,39898829573735,13186942364,37998977310193,13150339380,37863537814350,5620283796,13311179264730,5605226560,13266321136875,5611914295,13285419951090⟩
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
private theorem _aw : cfg.checkAW 8582586375 2740 8577343500 2739 9381551183 (-2082) (-94) 266 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2919775589947770792894) 11148373571976936 17406751405364392 8293715416811290 (-10792514079673722) (-812684650900586) 301511014748370 1142960725172084 (-2807058644724090) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2920751708438891682112) 11148373020367653 17407053812193224 8294018274542324 (-10791735347302420) (-812381342595688) 301348231906750 1142960725172084 (-2807185428676560) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2921128635105195646022) 11148246236415183 17407342982422424 8294307444771524 (-10791722291586020) (-812092172366488) 301311287007150 1142960725172084 (-2806931721881020) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5839551175991111928152) 22296747129045513 34813502787451370 16587430822531712 (-21585028144914944) (-1625369300714368) 603022029093484 2285921448815732 (-5614117285694380) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5841503412973353706588) 22296746025826947 34814107601109034 16588036537993780 (-21583470680172340) (-1624762684104572) 602696463410244 2285921448815732 (-5614370853599320) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5842257266305961634408) 22296492457922007 34814685941567434 16588614878452180 (-21583444568739540) (-1624184343646172) 602622573611044 2285921448815732 (-5613863440008240) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+301160≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+309160)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+8000)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344≤4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hEhi,hDen])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hEhi,hDen])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hG,hn3,hE,hf,hr,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hG,hn0,hn3,hE,hf,hr,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hG,hn3,hE,hf,hr,hInvoice,hTilt,hDen]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hG,hn3,hE,hf,hr,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hG,hn0,hn3,hE,hf,hr,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hG,hn3,hE,hf,hr,hInvoice,hTilt,hDen]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2740:ℤ)*G_val f.WF f.k (Az z)+2*(133:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤202147999+1)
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
 ⟨1698,2690,993,978,111,5409,16169,17634185967,206359999,732575431,732688411,5939900000000000000,
  ⟨true,789,10647042860,106,152,428093,8106317108,18751262816,0,0⟩,⟨true,789,10647042860,106,152,428093,8106317108,33450449288,0,0⟩,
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
private theorem _aw : cfg.checkAW 8492408925 2690 8487166050 2689 9180224591 (-1986) (-30) 222 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2794723676766402375604) 10651175431148595 16878247704543954 8075107547191554 (-10437540384353180) (-721605027495208) 254972253935398 911063040554208 (-2650471725721740) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2795621303207717633102) 10651174893189426 16878524889618454 8075385176885656 (-10436810384479266) (-721326953506142) 254843711069824 911063040554208 (-2650591693610060) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2795965040626770074737) 10651054925301106 16878790751168554 8075651038435756 (-10436806368443766) (-721061091956042) 254813992407124 911063040554208 (-2650351623965570) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5589447349717942618628) 21302350847757753 33756495386048246 16150215083360192 (-20875080754458528) (-1443210054005360) 509944507522700 1822126079864772 (-5300943447825430) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5591242602600573133624) 21302349771839415 33757049756197246 16150770342748396 (-20873620754710700) (-1442653906027228) 509687421791552 1822126079864772 (-5301183383602070) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5591930077438678016894) 21302109836062775 33757581479297446 16151302065848596 (-20873612722639700) (-1442122182927028) 509627984466152 1822126079864772 (-5300703244313090) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+301160≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+8000≤E)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344≤4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hDen])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hDen])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2690:ℤ)*G_val f.WF f.k (Az z)+2*(111:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤206359999+1)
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
  affineMoments 1048575 2636 5275 2637 = ![3478203,6112362072,0,6409267003466364,12672723182603868219,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2636 5275 5275 = ![10433290,33623209360,0,35256444533414740,131007054630079469845,0,0,0]:=by
 apply udB 1048575 2636 5275 2637 1319 0 2636 0 2637 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2636 5275 5276 = ![10435926,33637114260,0,35271024860459310,131083965855239576595,0,0,0]:=by
 rw[show (5276:ℕ)=5275+1 by decide,momentsNext,ufcStep1]
 decide +kernel
private theorem ufcStep3:
  affineMoments 1048575 2636 5275 7912 = ![13910174,55018215054,3054442594,57690706520115602,270464721277811547576,21116934667885030681,20138703198280,4026518514930]:=by
 apply udB 1048575 2636 5275 5276 1318 1 2636 2 2634 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2636 5275 7912 = ![13910174,55018215054,3054442594,57690706520115602,270464721277811547576,21116934667885030681,20138703198280,4026518514930]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2635 5271 2636 = ![3475566,6105410940,0,6401978223705030,12653509959152991795,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2635 5271 5272 = ![10422744,33571079822,0,35201782820477630,130731645577898389605,0,0,0]:=by
 apply udB 1048575 2635 5271 2636 1318 0 2635 0 2636 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2635 5271 7906 = ![13894356,54920915020,3050968346,57588680164755400,269811500623195823260,21078519143609307985,20102067255756,4020413103990]:=by
 apply udB 1048575 2635 5271 5272 1317 1 2634 2 2634 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2635 5271 7907 = ![13894356,54920915020,3050968346,57588680164755400,269811500623195823260,21078519143609307985,20102067255756,4020413103990]:=by
 rw[show (7907:ℕ)=7906+1 by decide,momentsNext,ufaStep2]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2635 5271 7907 = ![13894356,54920915020,3050968346,57588680164755400,269811500623195823260,21078519143609307985,20102067255756,4020413103990]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1655,2636,981,976,116,5275,15819,17257834551,216162799,699436215,699546927,5939900000000000000,
  ⟨true,827,10935588723,101,145,428100,8490354363,19423845934,0,0⟩,⟨true,827,10935588723,101,145,428100,8490354363,34603596179,0,0⟩,
  13910174,55018215054,3054442594,57690706520115602,270464721277811547576,21116934667885030681,20138703198280,4026518514930,
  13894356,54920915020,3050968346,57588680164755400,269811500623195823260,21078519143609307985,20102067255756,4020413103990,
  3551220,49593470730,
  4356272120,9649131353875,4361999095,9664342269770,4367730360,9679569481230,4369100700,9684692725710,12193459865,34124730603865,12217773012,34213200030591,12165705412,34030332782866,12131073570,33905789270925,5063505062,11565250329941,5049468980,11524904660080,5055700265,11542074889345⟩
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
private theorem _aw : cfg.checkAW 8295276825 2636 8290033950 2635 9002886423 (-1962) (-10) 232 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2548778062042564673756) 9718160794010096 15354780359228454 7337502261977544 (-9577403558862420) (-673774705174116) 243369313057244 893129688424448 (-2429993493464774) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2549628256978397151464) 9718160279918924 15355043531510440 7337765858373140 (-9576711368010230) (-673510684982370) 243239321163112 893129688424448 (-2430106379293576) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2549956024269757978482) 9718047394090122 15355295741069752 7338018067932452 (-9576710082538470) (-673258475423058) 243209498218280 893129688424448 (-2429880479088796) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5097556120441149401362) 19436321574125836 30709560696503770 14675004513464480 (-19154807104031710) (-1347549409384890) 486738625766488 1786259375571968 (-4859986983455300) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5099256510312814356778) 19436320545943492 30710087041067742 14675531706255672 (-19153422722327330) (-1347021369001398) 486478641978224 1786259375571968 (-4860212755112904) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5099912044895536010814) 19436094774285888 30710591460186366 14676036125374296 (-19153420151383810) (-1346516949882774) 486418996088560 1786259375571968 (-4859760954703344) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+309160≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+8000)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344≤4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hEhi,hDen])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hEhi,hDen])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGlo,hn3,hE,hf,hr,hInvoice,hTilt,hDen]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGlo,hn3,hE,hf,hr,hInvoice,hTilt,hDen]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2636:ℤ)*G_val f.WF f.k (Az z)+2*(116:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤216162799+1)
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
 ⟨1755,2740,1012,38,107,5557,16517,17856090407,232391999,650689103,650804183,5939900000000000000,
  ⟨true,889,11094952115,103,136,428109,9126186306,20219041269,0,0⟩,⟨true,889,11094952115,103,136,428109,9126186306,35876072018,0,0⟩,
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
private theorem _aw : cfg.checkAW 8700026775 2740 8694783900 2739 9428273847 (-2024) (-1948) 214 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2601968241873463607498) 9900290639045889 15884017063031242 7623118428764392 (-8821594415639868) (-631931847837140) 225267980502358 792875084249664 (-2442532468381490) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2602907956998888693724) 9900290076084118 15884309202349048 7623411037821988 (-8821276142205376) (-631638769372310) 225139554184638 792875084249664 (-2442659252333960) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2603275061636408976034) 9900163292131648 15884590316923448 7623692152396388 (-8821005583316576) (-631357654797910) 225109831596238 792875084249664 (-2442405545538420) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5203936479748219436144) 19800581262876595 31768034101651342 15246236845813312 (-17643188817722334) (-1263863694703070) 450535960658464 1585750167280812 (-4885064933009180) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5205815909999069608596) 19800580136953053 31768618380286954 15246822063928504 (-17642552270853350) (-1263277537773410) 450279108023024 1585750167280812 (-4885318500914120) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5206550119274110173216) 19800326569048113 31769180609435754 15247384293077304 (-17642011153075750) (-1262715308624610) 450219662846224 1585750167280812 (-4884811087323040) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+309160≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+8000≤E)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344≤4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hDen])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hDen])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2740:ℤ)*G_val f.WF f.k (Az z)+2*(107:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤232391999+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund776

