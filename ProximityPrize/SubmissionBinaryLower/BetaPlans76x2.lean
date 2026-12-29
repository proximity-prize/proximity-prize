import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x1
import ProximityPrize.SubmissionBinaryLower.CrossPrelude76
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
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2740 5445 5445 = ![11168223,37191153296,0,38997699984852620,149668626660760351265,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 2740 5445 5446 = ![11170963,37206072596,0,39013343986097690,149753808247539757415,0,0,0]:=udB_s ufcStep1 (by decide +kernel)
private theorem ufcStep3:
  affineMoments 1048575 2740 5445 8186 = ![14924763,61075860706,3430347110,64042600196599150,310552392961681054170,24514284647960847055,23378672671860,4700432657910]:=udB_t ufcStep2 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 2740 5445 8186 = ![14924763,61075860706,3430347110,64042600196599150,310552392961681054170,24514284647960847055,23378672671860,4700432657910]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2739 5441 2740 = ![3755170,6856940420,0,7190012872431290,14771881446410085305,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2739 5441 5442 = ![11157299,37135349770,0,38939185821242069,149364088855293373985,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 2739 5441 8180 = ![14908359,60971460540,3426593310,63933128822459259,309827422919692877430,24471290194776772655,23337669917200,4693575717490]:=udB_t ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 2739 5441 8181 = ![14908359,60971460540,3426593310,63933128822459259,309827422919692877430,24471290194776772655,23337669917200,4693575717490]:=udB_s ufaStep2 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 2739 5441 8181 = ![14908359,60971460540,3426593310,63933128822459259,309827422919692877430,24471290194776772655,23337669917200,4693575717490]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1698,2740,1041,994,133,5445,16405,17877717559,202147999,782787986,782903066,5939915999411919616,
  ⟨true,737,10693201653,107,162,428003,7586412311,18277516812,0,0⟩,⟨true,737,10693201653,107,162,428003,7586412311,32762910144,0,0⟩,
  14924763,61075860706,3430347110,64042600196599150,310552392961681054170,24514284647960847055,23378672671860,4700432657910,
  14908359,60971460540,3426593310,63933128822459259,309827422919692877430,24471290194776772655,23337669917200,4693575717490,
  3901668,56509070062,
  4756080080,10889376326040,4762168916,10906070865606,4768262189,10922782776027,4769704640,10928366984665,13683872356,39799542747426,13710128410,39898829573735,13186942364,37998977310193,13150339380,37863537814350,5620283796,13311179264730,5605226560,13266321136875,5611914295,13285419951090⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 8582586375 2740 8577343500 2739 9381279503 (-2082) (-94) 266 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3059881810860544148102) 11670023285080998 18221237851183444 8681789524114114 (-11297513287458722) (-850712377144658) 315621110749378 1196441339698332 (-2938405675812490) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3060858079212875042760) 11670022733471715 18221540258012276 8682092381845148 (-11296734555087420) (-850409068839760) 315458327907758 1196441339698332 (-2938532459764960) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3061234968145380798670) 11669895949519245 18221829428241476 8682381552074348 (-11296721499371020) (-850119898610560) 315421383008158 1196441339698332 (-2938278752969420) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6119763617812201999848) 23340046555253637 36442475679089474 17363579037137360 (-22595026560484944) (-1701424753202512) 631242221095500 2392882677868228 (-5876811347871180) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6121716154516863789164) 23340045452035071 36443080492747138 17364184752599428 (-22593469095742340) (-1700818136592716) 630916655412260 2392882677868228 (-5877064915776120) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6122469932381875300984) 23339791884130131 36443658833205538 17364763093057828 (-22593442984309540) (-1700239796134316) 630842765613060 2392882677868228 (-5876557502185040) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+300920<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+308920)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+8000)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344<=4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344<=4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344<=4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄)
  (hBPfour0:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour1:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour2:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour3:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5669469)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285945)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2740:ℤ)*G_val f.WF f.k (Az z)+2*(133:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=202147999+1)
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
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2690 5409 5409 = ![10934865,36108706800,0,37862674151146320,144207017131069038000,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 2690 5409 5410 = ![10937555,36123257010,0,37877931133980365,144289542151218387405,0,0,0]:=udB_s ufcStep1 (by decide +kernel)
private theorem ufcStep3:
  affineMoments 1048575 2690 5409 8100 = ![14555605,58939282870,3245993410,61802238961759750,296685337650020816575,22989214458343735705,21924250536900,4366672182210]:=udB_t ufcStep2 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 2690 5409 8100 = ![14555605,58939282870,3245993410,61802238961759750,296685337650020816575,22989214458343735705,21924250536900,4366672182210]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2689 5405 2690 = ![3619395,6488368770,0,6803538038818365,13722736224296642205,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2689 5405 5406 = ![10924077,36054069844,0,37805383223168797,143911169162958083269,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 2689 5405 8094 = ![14539437,58837466004,3242375360,61695476370505437,295985413409355394149,22948290785042771680,21885222634240,4360183813440]:=udB_t ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 2689 5405 8095 = ![14539437,58837466004,3242375360,61695476370505437,295985413409355394149,22948290785042771680,21885222634240,4360183813440]:=udB_s ufaStep2 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 2689 5405 8095 = ![14539437,58837466004,3242375360,61695476370505437,295985413409355394149,22948290785042771680,21885222634240,4360183813440]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1698,2690,993,978,111,5409,16169,17641642729,206359999,766853818,766966798,5939915999411919616,
  ⟨true,751,10651474577,106,159,428006,7744050171,18393427596,0,0⟩,⟨true,751,10651474577,106,159,428006,7744050171,32915912330,0,0⟩,
  14555605,58939282870,3245993410,61802238961759750,296685337650020816575,22989214458343735705,21924250536900,4366672182210,
  14539437,58837466004,3242375360,61695476370505437,295985413409355394149,22948290785042771680,21885222634240,4360183813440,
  3684030,52571856491,
  4684127280,10612753786440,4690131266,10629074095081,4696139639,10645411469152,4697582090,10650923555240,12969504130,37048603760225,12994837206,37142695979025,12832488616,36561396364495,12796590114,36429934802877,5392209915,12573787117815,5377574176,12530833309436,5384071224,12549112477812⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 8492408925 2690 8487166050 2689 9179952911 (-1986) (-30) 222 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2928859411842176424544) 11149563879396714 17668010154929148 8452955327708046 (-10925933083560164) (-755371158279880) 266904423336550 953693150876436 (-2774492643807090) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2929757184436238715962) 11149563341437545 17668287340003648 8453232957402148 (-10925203083686250) (-755093084290814) 266775880470976 953693150876436 (-2774612611695410) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2930100885486073669597) 11149443373549225 17668553201553748 8453498818952248 (-10925199067650750) (-754827222740714) 266746161808276 953693150876436 (-2774372542050920) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5857718819865098194268) 22299127744253991 35336020286818634 16905910644393176 (-21851866152872496) (-1510742315574704) 533808846325004 1907386300509228 (-5548985283996130) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5859514365053222777104) 22299126668335653 35336574656967634 16906465903781380 (-21850406153124668) (-1510186167596572) 533551760593856 1907386300509228 (-5549225219772770) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5860201767152892684374) 22298886732559013 35337106380067834 16906997626881580 (-21850398121053668) (-1509654444496372) 533492323268456 1907386300509228 (-5548745080483790) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+300920<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hElo:0+8000<=E)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344<=4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344<=4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344<=4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄)
  (hBPfour0:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour1:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour2:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour3:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5669469)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285945)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2690:ℤ)*G_val f.WF f.k (Az z)+2*(111:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=206359999+1)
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
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2636 5275 5275 = ![10433290,33623209360,0,35256444533414740,131007054630079469845,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 2636 5275 5276 = ![10435926,33637114260,0,35271024860459310,131083965855239576595,0,0,0]:=udB_s ufcStep1 (by decide +kernel)
private theorem ufcStep3:
  affineMoments 1048575 2636 5275 7912 = ![13910174,55018215054,3054442594,57690706520115602,270464721277811547576,21116934667885030681,20138703198280,4026518514930]:=udB_t ufcStep2 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 2636 5275 7912 = ![13910174,55018215054,3054442594,57690706520115602,270464721277811547576,21116934667885030681,20138703198280,4026518514930]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2635 5271 2636 = ![3475566,6105410940,0,6401978223705030,12653509959152991795,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2635 5271 5272 = ![10422744,33571079822,0,35201782820477630,130731645577898389605,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 2635 5271 7906 = ![13894356,54920915020,3050968346,57588680164755400,269811500623195823260,21078519143609307985,20102067255756,4020413103990]:=udB_t ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 2635 5271 7907 = ![13894356,54920915020,3050968346,57588680164755400,269811500623195823260,21078519143609307985,20102067255756,4020413103990]:=udB_s ufaStep2 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 2635 5271 7907 = ![13894356,54920915020,3050968346,57588680164755400,269811500623195823260,21078519143609307985,20102067255756,4020413103990]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1655,2636,981,976,116,5275,15819,17265183499,218350679,724843196,724953908,5939915999411919616,
  ⟨true,786,10940239832,101,152,428013,8192830578,19130973258,0,0⟩,⟨true,786,10940239832,101,152,428013,8192830578,34166612733,0,0⟩,
  13910174,55018215054,3054442594,57690706520115602,270464721277811547576,21116934667885030681,20138703198280,4026518514930,
  13894356,54920915020,3050968346,57588680164755400,269811500623195823260,21078519143609307985,20102067255756,4020413103990,
  3551220,49593470730,
  4356272120,9649131353875,4361999095,9664342269770,4367730360,9679569481230,4369100700,9684692725710,12193459865,34124730603865,12217773012,34213200030591,12165705412,34030332782866,12131073570,33905789270925,5063505062,11565250329941,5049468980,11524904660080,5055700265,11542074889345⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 8295276825 2636 8290033950 2635 9002621623 (-1962) (-10) 232 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2644396666783807748506) 10071174432909332 15912543319284832 7604036940111992 (-9925304652602950) (-698250317064618) 252210942445244 925572573858816 (-2518263646390062) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2645246997850982571814) 10071173918818160 15912806491566818 7604300536507588 (-9924612461750760) (-697986296872872) 252080950551112 925572573858816 (-2518376532218864) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2645574731103051194032) 10071061032989358 15913058701126130 7604552746066900 (-9924611176279000) (-697734087313560) 252051127606280 925572573858816 (-2518150632014084) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5288793329919446944462) 20142348851924308 31825086616616526 15208073869733376 (-19850609291512770) (-1396500633165894) 504421884542488 1851145146440704 (-5036527289305876) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5290493992053796591078) 20142347823741964 31825612961180498 15208601062524568 (-19849224909808390) (-1395972592782402) 504161900754224 1851145146440704 (-5036753060963480) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5291149458557933835514) 20142122052084360 31826117380299122 15209105481643192 (-19849222338864870) (-1395468173663778) 504102254864560 1851145146440704 (-5036301260553920) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+308920<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+8000)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344<=4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344<=4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344<=4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄)
  (hBPfour0:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour1:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour2:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour3:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5669469)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285945)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2636:ℤ)*G_val f.WF f.k (Az z)+2*(116:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=218350679+1)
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
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2740 5557 5557 = ![11475159,38879454792,0,40768010305595220,159406555150421458945,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 2740 5557 5558 = ![11477899,38894680972,0,40783976093536290,159495277034009984935,0,0,0]:=udB_s ufcStep1 (by decide +kernel)
private theorem ufcStep3:
  affineMoments 1048575 2740 5557 8298 = ![15231699,63184894682,3430347110,66254080077557750,325949790857915329210,24917145984698091055,23762871548180,4700432657910]:=udB_t ufcStep2 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 2740 5557 8298 = ![15231699,63184894682,3430347110,66254080077557750,325949790857915329210,24917145984698091055,23762871548180,4700432657910]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2739 5553 2740 = ![3755170,6856940420,0,7190012872431290,14771881446410085305,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2739 5553 5554 = ![11464123,38822114738,0,40707884977443893,159087848914086679433,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 2739 5553 8292 = ![15215183,63078344228,3426593310,66142353965485083,325199165888419904158,24873710683740496655,23721448367920,4693575717490]:=udB_t ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 2739 5553 8293 = ![15215183,63078344228,3426593310,66142353965485083,325199165888419904158,24873710683740496655,23721448367920,4693575717490]:=udB_s ufaStep2 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 2739 5553 8293 = ![15215183,63078344228,3426593310,66142353965485083,325199165888419904158,24873710683740496655,23721448367920,4693575717490]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1755,2740,1012,38,107,5557,16517,17861483639,234666199,674550546,674665626,5939915999411919616,
  ⟨true,848,11098372713,103,142,428023,8803449539,19899725100,0,0⟩,⟨true,848,11098372713,103,142,428023,8803449539,35398808074,0,0⟩,
  15231699,63184894682,3430347110,66254080077557750,325949790857915329210,24917145984698091055,23762871548180,4700432657910,
  15215183,63078344228,3426593310,66142353965485083,325199165888419904158,24873710683740496655,23721448367920,4693575717490,
  3820300,55718250214,
  5110254444,11868999487632,5116597785,11886701126625,5122945620,11904420743865,5124486510,11910444596505,14000917435,40960679959395,14027557788,41062080047127,5369111605,12597522702050,5347958835,12536017314120,5830074684,13913474389668,5814675890,13867177304805,5821505760,13886864135235⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 8700026775 2740 8694783900 2739 9427993047 (-2024) (-1948) 214 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2700511529270004621334) 10263346860934958 16466502136429148 7902666496110488 (-9145093590690954) (-655106319893170) 233530052863994 821950634328252 (-2532103553114890) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2701451402475095004360) 10263346297973187 16466794275746954 7902959105168084 (-9144775317256462) (-654813241428340) 233401626546274 821950634328252 (-2532230337067360) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2701818468112134806670) 10263219514020717 16467075390321354 7903240219742484 (-9144504758367662) (-654532126853940) 233371903957874 821950634328252 (-2531976630271820) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5401023054536663771016) 20526693706654733 32933004248447154 15805332980505504 (-18290187167824506) (-1310212638815130) 467060105381736 1643901267437988 (-5064207102475980) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5402902800946844537068) 20526692580731191 32933588527082766 15805918198620696 (-18289550620955522) (-1309626481885470) 466803252746296 1643901267437988 (-5064460670380920) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5403636932220924141688) 20526439012826251 32934150756231566 15806480427769496 (-18289009503177922) (-1309064252736670) 466743807569496 1643901267437988 (-5063953256789840) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+308920<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hElo:0+8000<=E)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344<=4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344<=4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344<=4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄)
  (hBPfour0:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour1:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour2:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour3:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hf,hr,hElo,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5669469)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285945)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2740:ℤ)*G_val f.WF f.k (Az z)+2*(107:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=234666199+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund776
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bpRzero0 : Rate:=⟨11839362,4862060,393693,1659760,107903,586210,426875⟩
theorem bpLzero0k0 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHzero0 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=491960*H+3508040*a+107903*i+426875*m-1659760*x0+877009*xC+305746*y+8770100*ρ-4199992*τ+400001*φ+11839362:=by
 obtain ⟨⟨_,f4_1⟩,_,_,_,f9,f10,_,_,f13,f14,f15,f16,⟨f19,_⟩,_,_,_,_,_,f28,_,_,_,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-491960*H-3508040*a-107903*i-426875*m+1659760*x0-877009*xC-305746*y-8770100*ρ+4199992*τ-400001*φ-11839363:=by clear * - bad0;omega
 linarith
theorem bpSzero0k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=438505*((8*a+20*ρ-8*τ))+491960*(H)+305746*(y)-691952*(τ)+877009*(ucQ76 2 τ)+400001*(φ)+107903*(i)+426875*(m)-1659760*((a%2))+11839362:=by
 have hL:=bpLzero0k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero0 s dv info lev)
 linarith only[hL]
theorem bpLzero0k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHzero1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=491960*H+3508040*a+107903*i+426875*m-1659760*x0+877009*xC+305746*y+8770100*ρ-4199992*τ+400001*φ+4862060:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,_,f23,f24,f26,_,⟨f31,_⟩,⟨f32,f32_1⟩,f33,f34,⟨f35,f35_1⟩,⟨f38,f38_1⟩,f43,f44,f45,f46,_,_,_,_,_,⟨_,g2_1⟩,_,⟨g4,_⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-491960*H-3508040*a-107903*i-426875*m+1659760*x0-877009*xC-305746*y-8770100*ρ+4199992*τ-400001*φ-4862061:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f24 with f24|f24<;>[(rcases f26 with f26|⟨f26,f26_1⟩<;>[(cases bpT x3 0<;>[(cases bpT a 2<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x5 1<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x7 2<;>[linarith;(cases bpT x3 (-1)<;>[linarith;(cases bpT x1 2<;>linarith)])])])])]);linarith]);linarith]);(rcases f26 with f26|⟨f26,f26_1⟩<;>[(cases bpT x7 0<;>[linarith;(cases bpT x3 0<;>[(cases bpT x5 1<;>[(cases bpT H 1<;>linarith);linarith]);linarith])]);linarith])]);(rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f23 with f23|f23|f23<;>[linarith;linarith;(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith);linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith)]);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x4 0<;>[(cases bpT x6 0<;>[linarith;(cases bpT xC 1<;>linarith)]);(cases bpT x2 1<;>linarith)]);(cases bpT x4 0<;>[(cases bpT x6 0<;>[linarith;(cases bpT xC 1<;>linarith)]);(cases bpT x2 1<;>linarith)])]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x6 0<;>[(cases bpT x4 (-1)<;>linarith);(cases bpT x4 0<;>[(cases bpT xC 1<;>linarith);(cases bpT x2 1<;>linarith)])]);(cases bpT x6 0<;>[(cases bpT x4 (-1)<;>[(rcases f17 with f17|f17|f17<;>linarith);linarith]);(cases bpT x4 0<;>[(cases bpT xC 1<;>linarith);(cases bpT x2 1<;>linarith)])])])])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>linarith)])])]
theorem bpSzero0k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=438505*((8*a+20*ρ-8*τ))+491960*(H)+305746*(y)-691952*(τ)+877009*(ucQ76 2 τ)+400001*(φ)+107903*(i)+426875*(m)-1659760*((a%2))+4862060:=by
 have hL:=bpLzero0k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero1 s dv info lev)
 linarith only[hL]
theorem bpLzero0k2 (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ) (hh:bpHzero2 H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ) :
 0<=491960*H+3508040*a+107903*i+426875*m-1659760*x0-586210*xA+877009*xC+305746*y+8770100*ρ-4199992*τ+400001*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f35,f35_1⟩,f37,f38,f47,f49,f50,⟨f111,f111_1⟩,f104,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-491960*H-3508040*a-107903*i-426875*m+1659760*x0+586210*xA-877009*xC-305746*y-8770100*ρ+4199992*τ-400001*φ-1:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x3 0<;>linarith);linarith]);(cases bpT x1 1<;>[(cases bpT ρ 0<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith)]);(cases bpT t 2<;>[(cases bpT ρ 0<;>linarith);(cases bpT x1 2<;>[(cases bpT x3 1<;>linarith);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)])])])])])]);(rcases f21 with f21|f21|f21|f21<;>[linarith;(rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x3 0<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT ρ (-1)<;>[linarith;(cases bpT xC 1<;>linarith)])])])]);(cases bpT x2 1<;>[linarith;(cases bpT x3 0<;>[linarith;(cases bpT x1 2<;>linarith)])]);(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>[linarith;(cases bpT x3 0<;>[linarith;(cases bpT x1 2<;>linarith)])]);(cases bpT x2 1<;>[linarith;(cases bpT x3 0<;>[linarith;(cases bpT x1 2<;>linarith)])])]);(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x3 1<;>[(cases bpT xC 1<;>linarith);linarith])])]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT ρ 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT ρ 0<;>[(cases bpT H 6<;>[linarith;(cases bpT a 5<;>[linarith;(cases bpT x3 1<;>[(cases bpT xC 1<;>linarith);linarith])])]);(cases bpT x2 2<;>linarith)])])]);(rcases f104 with f104|f104|f104<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);linarith;linarith])]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT ρ 0<;>linarith)])]);(rcases f104 with f104|f104|f104<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);linarith;linarith])]);(cases bpT x2 1<;>[linarith;(cases bpT ρ 1<;>[(cases bpT x1 1<;>[linarith;(cases bpT ρ 0<;>linarith)]);linarith])]);(cases bpT x2 1<;>[linarith;(cases bpT ρ 1<;>linarith)]);(cases bpT x2 1<;>[linarith;(cases bpT ρ 1<;>[(cases bpT x1 1<;>linarith);linarith])]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT ρ 0<;>[(cases bpT H 6<;>linarith);linarith])])]);(rcases f104 with f104|f104|f104<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);linarith;linarith])]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT ρ 0<;>[(cases bpT H 6<;>linarith);(cases bpT x2 2<;>linarith)])])]);(rcases f104 with f104|f104|f104<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[linarith;(cases bpT x2 2<;>linarith)]);linarith;linarith])])]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT ρ 0<;>[(cases bpT H 6<;>linarith);(cases bpT x2 2<;>linarith)])])]);(rcases f104 with f104|f104|f104<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x3 (-1)<;>linarith);(cases bpT x2 2<;>linarith)]);(cases bpT x2 3<;>linarith);linarith])])])]);linarith;linarith])]
theorem bpSzero0k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=438505*((8*a+20*ρ-8*τ))+491960*(H)+305746*(y)-691952*(τ)+877009*(ucQ76 2 τ)+400001*(φ)+107903*(i)+426875*(m)-1659760*((a%2))-586210*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=bpLzero0k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero2 s dv info lev)
 linarith only[hL]
theorem bpLzero0k3 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:bpHzero3 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0<=491960*H+3508040*a+107903*i+426875*m-1659760*x0+877009*xC+305746*y+8770100*ρ-4199992*τ+400001*φ-393693:=by
 obtain ⟨⟨_,f4_1⟩,_,f9,f10,f13,f14,f15,f16,⟨f19,_⟩,_,f27,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-491960*H-3508040*a-107903*i-426875*m+1659760*x0-877009*xC-305746*y-8770100*ρ+4199992*τ-400001*φ+393692:=by clear * - bad0;omega
 linarith
theorem bpSzero0k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=438505*((8*a+20*ρ-8*τ))+491960*(H)+305746*(y)-691952*(τ)+877009*(ucQ76 2 τ)+400001*(φ)+107903*(i)+426875*(m)-1659760*((a%2))-393693:=by
 have hL:=bpLzero0k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero3 s dv info lev)
 linarith only[hL]
theorem bpLzero0k4 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHzero4 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=491960*H+3508040*a+107903*i+426875*m-1659760*x0+877009*xC+305746*y+8770100*ρ-4199992*τ+400001*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f30,f31,⟨f33,f33_1⟩,f35,f36,f45,f48,⟨f111,_⟩,f104,_,⟨gdv,_⟩,_,⟨_,g2_1⟩,⟨g3,_⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-491960*H-3508040*a-107903*i-426875*m+1659760*x0-877009*xC-305746*y-8770100*ρ+4199992*τ-400001*φ-1:=by clear * - bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48|f48<;>[(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT t 3<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith]);(cases bpT x4 0<;>linarith)]);linarith;(cases bpT x4 0<;>linarith)]);linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 0<;>[linarith;(cases bpT x0 1<;>linarith)])]);linarith;(cases bpT x4 0<;>linarith)]);linarith;linarith;linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT x4 0<;>[linarith;(cases bpT τ 1<;>[(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT t 3<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith]);linarith]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x2 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT a 6<;>linarith);linarith])])])])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x2 1<;>[linarith;(cases bpT x4 0<;>[linarith;(cases bpT x3 0<;>[(cases bpT H 6<;>[(cases bpT a 6<;>linarith);(cases bpT x1 3<;>linarith)]);linarith])])])]);(cases bpT x4 0<;>linarith)]);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT t 3<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith]);(cases bpT x4 0<;>linarith)]);linarith;(cases bpT x4 0<;>linarith)]);linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 0<;>[linarith;(cases bpT x0 1<;>linarith)])]);linarith;(cases bpT x4 0<;>linarith)]);linarith;linarith;linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT x4 0<;>[linarith;(cases bpT τ 1<;>[(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT t 3<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith]);linarith]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x2 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT a 6<;>linarith);linarith])])])])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x2 1<;>[linarith;(cases bpT x4 0<;>[linarith;(cases bpT x3 0<;>[(cases bpT H 6<;>[(cases bpT a 6<;>linarith);(cases bpT x1 3<;>linarith)]);linarith])])])]);(cases bpT x4 0<;>linarith)]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>[(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT t 3<;>linarith);linarith]);linarith]);linarith;linarith]);(cases bpT x1 1<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT H 5<;>[linarith;(cases bpT ρ (-1)<;>[linarith;(cases bpT a 5<;>[linarith;(cases bpT x4 0<;>linarith)])])]);linarith]);(cases bpT x2 2<;>linarith)])])]);(rcases f104 with f104|f104|f104<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT t 3<;>linarith);linarith]);(cases bpT x4 0<;>linarith)]);linarith;(cases bpT x4 0<;>linarith)]);linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 0<;>[linarith;(cases bpT x0 1<;>linarith)])]);linarith;(cases bpT x4 0<;>linarith)]);linarith;linarith;linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT x4 0<;>[linarith;(cases bpT τ 1<;>[(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT t 3<;>linarith);linarith]);linarith]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x2 1<;>linarith)])])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x2 1<;>linarith)]);(cases bpT x4 0<;>linarith)]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>[(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT t 3<;>linarith);linarith]);linarith]);linarith;linarith]);(cases bpT x1 1<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT H 5<;>linarith);linarith]);(cases bpT x2 2<;>linarith)])])]);(rcases f104 with f104|f104|f104<;>[(cases bpT x2 2<;>linarith);(cases bpT x2 3<;>[linarith;(cases bpT x4 (-4)<;>linarith)]);linarith])])])]);(rcases f30 with f30|f30|f30<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);(cases bpT x1 1<;>[(rcases f20 with f20|f20<;>[(cases bpT ρ 0<;>linarith);linarith]);(cases bpT x3 0<;>[(cases bpT y 1<;>[(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>linarith)]);(rcases f20 with f20|f20<;>[(cases bpT ρ (-1)<;>[(cases bpT x4 2<;>[linarith;(cases bpT a 6<;>[linarith;(cases bpT x1 3<;>linarith)])]);(cases bpT x0 1<;>linarith)]);linarith])]);linarith])])]);linarith;(cases bpT x4 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT t 1<;>linarith);linarith])])]);(rcases f30 with f30|f30|f30<;>[(cases bpT y 1<;>[(cases bpT t 1<;>[linarith;(cases bpT ρ 0<;>linarith)]);(rcases f20 with f20|f20<;>[(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith])]);linarith;(cases bpT x4 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT t 1<;>linarith);linarith])])])]
theorem bpSzero0k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=438505*((8*a+20*ρ-8*τ))+491960*(H)+305746*(y)-691952*(τ)+877009*(ucQ76 2 τ)+400001*(φ)+107903*(i)+426875*(m)-1659760*((a%2))+0:=by
 have hL:=bpLzero0k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero4 s dv info lev)
 linarith only[hL]
theorem bpCzero0 {j:ℕ} (lev:j=0) :
 uAC676 ⟨438505,491960,0,305746,-691952,877009,400001⟩ bpRzero0 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=bpSzero0k0 s div info lev
  norm_num [bpRzero0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSzero0k1 s div info lev
  norm_num [bpRzero0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSzero0k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [bpRzero0,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bpSzero0k3 s div info lev
  norm_num [bpRzero0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSzero0k4 s div info lev
  norm_num [bpRzero0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEzero0 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:bpRzero0.total
  ((⟨438505,491960,0,305746,-691952,877009,400001⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRzero0
   4199997 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRzero0,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def f4Rj10 : Rate:=⟨13816017,1850983,39369,611755,568,72841,42687⟩
theorem f4Lj10k0 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHj10 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=925496*H+3074504*a+568*i+42687*m-611755*x0+384310*y+7686260*ρ-4199994*τ+1850977*φ+13816017:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,_,f13,f14,_,_,⟨f19,f19_1⟩,f20,_,f23,_,_,f28,f39,_,f116,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-925496*H-3074504*a-568*i-42687*m+611755*x0-384310*y-7686260*ρ+4199994*τ-1850977*φ-13816018:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f23 with f23|f23|f23<;>[linarith;(rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f116 with f116|f116|f116|f116<;>linarith);linarith;linarith;linarith;linarith;(rcases f116 with f116|f116|f116|f116<;>linarith)]);(rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39<;>linarith)])]
theorem f4Sj10k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125490*(τ)+1850977*(φ)+568*(i)+42687*(m)-611755*((a%2))+13816017:=by
 have hL:=f4Lj10k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj10 s dv info lev)
 linarith only[hL]
theorem f4Lj10k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ) (hh:bpHj11 H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ) :
 0<=925496*H+3074504*a+568*i+42687*m-611755*x0+384310*y+7686260*ρ-4199994*τ+1850977*φ+1850983:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,_,f16,⟨f19,f19_1⟩,f20,f21,f23,f24,f26,f27,⟨f31,f31_1⟩,⟨f32,f32_1⟩,f33,f34,f45,⟨f111,_⟩,f104,⟨gdv,_⟩,_,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,_⟩,⟨g5,_⟩,⟨_,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-925496*H-3074504*a-568*i-42687*m+611755*x0-384310*y-7686260*ρ+4199994*τ-1850977*φ-1850984:=by clear * - bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 0<;>[linarith;(cases bpT ρ (-1)<;>[(rcases f24 with f24|f24<;>[(cases bpT x1 2<;>[linarith;(cases bpT x5 1<;>[linarith;(rcases f27 with f27|f27|f27|f27|f27|f27|f27<;>[(cases bpT x3 (-1)<;>[(cases bpT a 8<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT ρ (-4)<;>[(cases bpT x3 (-2)<;>[(cases bpT x5 3<;>linarith);linarith]);(cases bpT x1 5<;>[(cases bpT x4 3<;>linarith);(cases bpT t 5<;>linarith)])])])])]);(cases bpT x0 1<;>linarith)]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 3<;>[linarith;(cases bpT ρ (-2)<;>linarith)])]);linarith;linarith;(cases bpT x1 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT ρ (-4)<;>[(cases bpT x3 (-2)<;>[(cases bpT x5 3<;>linarith);linarith]);(cases bpT x1 5<;>[(cases bpT x4 3<;>linarith);(cases bpT t 5<;>linarith)])])])]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 3<;>[linarith;(cases bpT ρ (-2)<;>linarith)])]);linarith])])]);(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>linarith)])]);(cases bpT x3 0<;>[(cases bpT a 2<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 1<;>linarith)])]);linarith])])]);(rcases f23 with f23|f23|f23<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT t 2<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(cases bpT x2 1<;>linarith)]);(cases bpT τ 2<;>[(cases bpT x2 1<;>linarith);linarith])]);(cases bpT x5 1<;>[linarith;(cases bpT xC 1<;>[(cases bpT H 1<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 2<;>linarith)]);(cases bpT τ 3<;>[(cases bpT H 1<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 2<;>linarith)]);(cases bpT x2 2<;>linarith)])])])]);(cases bpT x2 1<;>linarith);linarith]);(cases bpT x2 1<;>linarith);linarith;(rcases f21 with f21|f21|f21|f21<;>linarith);linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT x4 1<;>[(cases bpT t 2<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);linarith]);(cases bpT x2 1<;>linarith);linarith])]);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x5 2<;>[(cases bpT x1 2<;>[(cases bpT t 2<;>linarith);(cases bpT x3 0<;>linarith)]);(cases bpT ρ (-1)<;>[(rcases f104 with f104|f104|f104<;>[(cases bpT x2 2<;>[(cases bpT x5 3<;>linarith);linarith]);linarith;(cases bpT x2 2<;>[(cases bpT x5 3<;>linarith);linarith])]);linarith])])]);(cases bpT x2 1<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT φ 2<;>[(cases bpT t 1<;>[linarith;(cases bpT ρ 1<;>[(cases bpT t 2<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT φ 1<;>[(cases bpT t 3<;>[linarith;(cases bpT φ 0<;>[(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>linarith)]);(cases bpT x5 2<;>[(cases bpT H 4<;>linarith);linarith])])]);(cases bpT H 2<;>linarith)])])]);linarith])]);(cases bpT ρ 1<;>linarith)])])]);(cases bpT x2 1<;>linarith);linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x4 1<;>[(cases bpT x5 2<;>[(cases bpT x3 0<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT ρ (-1)<;>linarith)])]);linarith])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT x1 2<;>[linarith;(cases bpT x5 3<;>linarith)]);linarith])]);(cases bpT x2 1<;>[linarith;(cases bpT ρ 1<;>[(cases bpT x5 1<;>[linarith;(cases bpT φ 1<;>[(cases bpT t 3<;>[linarith;(cases bpT φ 0<;>[(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>linarith)]);(cases bpT x5 2<;>[(cases bpT H 4<;>linarith);linarith])])]);(cases bpT t 3<;>linarith)])]);linarith])]);(cases bpT x2 1<;>linarith);linarith;linarith;(cases bpT x2 1<;>linarith)])])]
theorem f4Sj10k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125490*(τ)+1850977*(φ)+568*(i)+42687*(m)-611755*((a%2))+1850983:=by
 have hL:=f4Lj10k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj11 s dv info lev)
 linarith only[hL]
theorem f4Lj10k2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ) (hh:bpHj12 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ) :
 0<=925496*H+3074504*a+568*i+42687*m-611755*x0-72841*xA+384310*y+7686260*ρ-4199994*τ+1850977*φ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,_,_,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,f28,⟨f35,f35_1⟩,⟨f36,f36_1⟩,f37,f38,⟨f39,f39_1⟩,⟨f42,_⟩,f48,f49,⟨f111,_⟩,_,⟨g1,_⟩,⟨g2,g2_1⟩,⟨_,g5_1⟩,⟨_,g7_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-925496*H-3074504*a-568*i-42687*m+611755*x0+72841*xA-384310*y-7686260*ρ+4199994*τ-1850977*φ-1:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x4 0<;>linarith);linarith]);(cases bpT x1 1<;>[(cases bpT ρ 0<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith)]);(cases bpT t 2<;>[(cases bpT x3 1<;>linarith);(cases bpT x1 2<;>[(cases bpT x4 1<;>linarith);(cases bpT t 3<;>[(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>linarith)])])])])])]);(rcases f28 with f28|f28|f28<;>[(rcases f21 with f21|f21|f21|f21<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x5 0<;>[linarith;(cases bpT ρ 1<;>linarith)]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT ρ 1<;>linarith);linarith;linarith;linarith;linarith])]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT t 5<;>linarith)]);(cases bpT x4 1<;>[(cases bpT x2 1<;>linarith);(cases bpT x6 2<;>[(cases bpT x5 1<;>[(cases bpT x3 0<;>linarith);linarith]);(cases bpT x1 1<;>[linarith;(cases bpT x2 1<;>linarith)])])]);linarith;linarith;linarith;linarith]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT t 5<;>linarith)]);(cases bpT x4 1<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 1<;>[(cases bpT ρ 1<;>linarith);(cases bpT x5 2<;>linarith)])]);linarith;linarith;linarith;linarith])])]);linarith;linarith]);linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>[(cases bpT x4 1<;>linarith);linarith]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>[(cases bpT x5 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith]);linarith;linarith;linarith;linarith])]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x1 2<;>linarith)]);(cases bpT x4 1<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 1<;>linarith);(cases bpT τ 2<;>linarith)])]);linarith;linarith;linarith;linarith]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x1 2<;>linarith)]);(cases bpT x4 1<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 1<;>linarith);(cases bpT x5 2<;>[linarith;(cases bpT ρ 0<;>linarith)])])]);linarith;linarith;linarith;linarith])])])])]
theorem f4Sj10k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125490*(τ)+1850977*(φ)+568*(i)+42687*(m)-611755*((a%2))-72841*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=f4Lj10k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj12 s dv info lev)
 linarith only[hL]
theorem f4Lj10k3 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:bpHj13 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0<=925496*H+3074504*a+568*i+42687*m-611755*x0+384310*y+7686260*ρ-4199994*τ+1850977*φ-39369:=by
 obtain ⟨⟨f6,f6_1⟩,f9,f10,f13,f14,_,_,⟨f19,f19_1⟩,⟨f22,f22_1⟩,f27,f38,f112,⟨g1,_⟩,⟨_,g5_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-925496*H-3074504*a-568*i-42687*m+611755*x0-384310*y-7686260*ρ+4199994*τ-1850977*φ+39368:=by clear * - bad0;omega
 rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38<;>linarith
theorem f4Sj10k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125490*(τ)+1850977*(φ)+568*(i)+42687*(m)-611755*((a%2))-39369:=by
 have hL:=f4Lj10k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj13 s dv info lev)
 linarith only[hL]
theorem f4Lj10k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bpHj14 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0<=925496*H+3074504*a+568*i+42687*m-611755*x0+384310*y+7686260*ρ-4199994*τ+1850977*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,_,⟨f19,f19_1⟩,f20,_,f24,f30,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,⟨f37,f37_1⟩,f47,⟨_,f111_1⟩,⟨f113,f113_1⟩,_,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,_,⟨g5,_⟩,⟨_,g6_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-925496*H-3074504*a-568*i-42687*m+611755*x0-384310*y-7686260*ρ+4199994*τ-1850977*φ-1:=by clear * - bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47<;>[(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith;(cases bpT x4 1<;>linarith)])]);linarith;(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>linarith)])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);linarith;linarith;linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT τ 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x2 1<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith);linarith])]);(cases bpT x5 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])]);(rcases f20 with f20|f20<;>[(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith;(cases bpT x4 1<;>linarith)])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>[(cases bpT x4 0<;>linarith);linarith]);linarith])]);(cases bpT x2 1<;>linarith);(cases bpT x4 0<;>linarith)])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>[(cases bpT t 1<;>[linarith;(cases bpT τ 1<;>linarith)]);linarith]);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);(rcases f30 with f30|f30|f30<;>[(cases bpT x4 1<;>linarith);linarith;(cases bpT x4 1<;>linarith)])]);(rcases f30 with f30|f30|f30<;>[(cases bpT t 1<;>[(cases bpT x5 0<;>linarith);(cases bpT x1 1<;>[(rcases f20 with f20|f20<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith]);(cases bpT x3 0<;>[(cases bpT x5 1<;>[linarith;(cases bpT ρ (-1)<;>[(cases bpT a 6<;>[linarith;(cases bpT x1 3<;>[linarith;(cases bpT x5 2<;>linarith)])]);linarith])]);linarith])])]);linarith;(cases bpT x5 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])]);(rcases f30 with f30|f30|f30<;>[(cases bpT x4 1<;>[(cases bpT x5 0<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x3 0<;>[(cases bpT x4 2<;>linarith);linarith])])])]);linarith;(cases bpT x5 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])])]
theorem f4Sj10k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125490*(τ)+1850977*(φ)+568*(i)+42687*(m)-611755*((a%2))+0:=by
 have hL:=f4Lj10k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj14 s dv info lev)
 linarith only[hL]
theorem f4Cj10 {j:ℕ} (lev:j=1) :
 uAC676 ⟨384313,925496,0,384310,-1125490,0,1850977⟩ f4Rj10 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=f4Sj10k0 s div info lev
  norm_num [f4Rj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sj10k1 s div info lev
  norm_num [f4Rj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sj10k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [f4Rj10,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=f4Sj10k3 s div info lev
  norm_num [f4Rj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sj10k4 s div info lev
  norm_num [f4Rj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem f4Ej10 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:f4Rj10.total
  ((⟨384313,925496,0,384310,-1125490,0,1850977⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 f4Rj10
   4199997 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[f4Rj10,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
