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
  affineMoments 1048575 3004 5294 3005 = ![4516515,9045074040,0,9484433988955980,21370800885615061935,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 3004 5294 5295 = ![11396820,37594900210,0,39421057632665410,148745626117242947305,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 3004 5294 8299 = ![15908828,66001751578,4520281016,69207762769817488,338649665184622208738,32213222071296160501,30720961547744,6790593849040]:=udB_t ufcStep1 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 3004 5294 8299 = ![15908828,66001751578,4520281016,69207762769817488,338649665184622208738,32213222071296160501,30720961547744,6790593849040]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 3003 5290 3004 = ![4513510,9036047020,0,9474968485972990,21342366514654159975,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 3003 5290 5290 = ![11379511,37505920738,0,39327756012240553,148262219138285710315,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 3003 5290 5291 = ![11382514,37521806608,0,39344413533868300,148350337427696491945,0,0,0]:=udB_s ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 3003 5290 8293 = ![15891518,65890203773,4515766005,69090796564132167,337868437302453403390,32159733644661055015,30669950947457,6781548781007]:=udB_t ufaStep2 (by decide +kernel)
private theorem ufaStep4:
  affineMoments 1048575 3003 5290 8294 = ![15891519,65890212066,4515769008,69090805259961639,337868509416967214686,32159759758236959431,30669975851336,6781557799016]:=udB_s ufaStep3 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 3003 5290 8294 = ![15891519,65890212066,4515769008,69090805259961639,337868509416967214686,32159759758236959431,30669975851336,6781557799016]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1634,3004,1369,994,163,5294,17310,18919478971,221899999,711726798,711852966,5939915999411919616,
  ⟨true,235,282577651,4285,1000,427085,8343799721,8624280220,0,0⟩,⟨true,235,282577651,4285,1000,427085,8343799721,13077745242,0,0⟩,
  15908828,66001751578,4520281016,69207762769817488,338649665184622208738,32213222071296160501,30720961547744,6790593849040,
  15891519,65890212066,4515769008,69090805259961639,337868509416967214686,32159759758236959431,30669975851336,6781557799016,
  5011909,77156730480,
  4727365168,11249243350632,4733603228,11266789520850,4739845925,11284354011855,4741181720,11289820975525,18036022004,57516874170756,18067583534,57647729996857,13405786284,39732925990857,13368309500,39591608852250,5821734311,14407137067651,5806099820,14358972457635,5813106914,14379651060141⟩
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
private theorem _aw : cfg.checkAW 8701075350 3004 8695832475 3003 10567727055 (-2738) (-750) 326 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2934967162658774869010) 11310353979448020 16428931054719628 7542776740254802 (-10525241157930358) (-1336777056564042) 318508903108680 1469633279626316 (-3211288604051024) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2936448418519914249224) 11310353391461817 16429419192848724 7543265340343476 (-10524222609534248) (-1336287994858928) 318278497486568 1469633279626316 (-3211455687504320) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2937110532016440241618) 11310186308008521 16429876286331172 7543722433825924 (-10524097401312248) (-1335830901376480) 318224073646072 1469633279626316 (-3211121353653432) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5869934321193921897106) 22620707943004521 32857862086356010 15085553469911752 (-21050482301072276) (-2673554111249816) 637017805769762 2939266557187748 (-6422577203590040) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5872896832916200657534) 22620706767032115 32858838362614202 15086530670089100 (-21048445204280056) (-2672575987839588) 636556994525538 2939266557187748 (-6422911370496632) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5874221059909252642322) 22620372600125523 32859752549579098 15087444857053996 (-21048194787836056) (-2671661800874692) 636448146844546 2939266557187748 (-6422242702794856) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+300680<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+308680)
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
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(3004:ℤ)*G_val f.WF f.k (Az z)+2*(163:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=221899999+1)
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
 ⟨1698,2690,993,978,111,5409,16169,17649122475,206359999,765225738,765338718,5939915999411919616,
  ⟨true,221,278899468,4050,1000,427085,7760742415,8037544731,0,0⟩,⟨true,221,278899468,4050,1000,427085,7760742415,12195800493,0,0⟩,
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
private theorem _aw : cfg.checkAW 8492408925 2690 8487166050 2689 9179681231 (-1986) (-30) 222 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2926002622889700080224) 11125892512805754 17630499742020188 8435009138626766 (-10902736473237604) (-753767408307400) 266337695200870 951668398952916 (-2768602168963090) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2926900541636509405562) 11125891974846585 17630776927094688 8435286768320868 (-10902006473363690) (-753489334318334) 266209152335296 951668398952916 (-2768722136851410) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2927244206317126871197) 11125772006958265 17631042788644788 8435552629870968 (-10902002457328190) (-753223472768234) 266179433672596 951668398952916 (-2768482067206920) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5852005241955752983388) 22251785011072071 35260999461000714 16870018266230616 (-21805472932227376) (-1507534815629744) 532675390053644 1903336796662188 (-5537204334308130) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5853801079449371634064) 22251783935153733 35261553831149714 16870573525618820 (-21804012932479548) (-1506978667651612) 532418304322496 1903336796662188 (-5537444270084770) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5854488408810606565334) 22251543999377093 35262085554249914 16871105248719020 (-21804004900408548) (-1506446944551412) 532358866997096 1903336796662188 (-5536964130795790) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+300680<=t+4*n₀+2*n₁)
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
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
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
  affineMoments 1048575 2709 5214 2710 = ![3673405,6634169430,0,6956420892977535,14135447254530351120,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2709 5214 5214 = ![10457993,33511315418,0,35139115059316023,129498344729222622048,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 2709 5214 5215 = ![10460702,33525440144,0,35153925890213487,129575568401521999344,0,0,0]:=udB_s ufcStep1 (by decide +kernel)
private theorem ufcStep3:
  affineMoments 1048575 2709 5214 7923 = ![14130042,55972626240,3315247336,58691477423998647,275135203175847952515,22834841077170128931,21777028646028,4491329036124]:=udB_t ufcStep2 (by decide +kernel)
private theorem ufcStep4:
  affineMoments 1048575 2709 5214 7924 = ![14130043,55972634163,3315250045,58691485731855663,275135268998999090283,22834863583154785275,21777050109435,4491336374805]:=udB_s ufcStep3 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 2709 5214 7924 = ![14130043,55972634163,3315250045,58691485731855663,275135268998999090283,22834863583154785275,21777050109435,4491336374805]:=
 ufcStep4
private theorem ufaStep0:
  affineMoments 1048575 2708 5210 2709 = ![3670695,6626828040,0,6948722898628980,14114593387840115625,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2708 5210 5211 = ![10447362,33459041652,0,35084302112918616,129224305404669372063,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 2708 5210 7919 = ![14113994,55873775076,3311580704,58587824593495994,274471621351418751246,22793963822941239803,21738045011896,4484709544056]:=udB_t ufaStep1 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 2708 5210 7919 = ![14113994,55873775076,3311580704,58587824593495994,274471621351418751246,22793963822941239803,21738045011896,4484709544056]:=
 ufaStep2
private abbrev cfg : BP76Core.Cfg :=
 ⟨1631,2709,1078,976,156,5214,16050,17542749935,228155699,692265501,692379279,5939915999411919616,
  ⟨true,241,256507036,4377,1000,427085,8578504976,8832914860,0,0⟩,⟨true,241,256507036,4377,1000,427085,8578504976,13377659268,0,0⟩,
  14130043,55972634163,3315250045,58691485731855663,275135268998999090283,22834863583154785275,21777050109435,4491336374805,
  14113994,55873775076,3311580704,58587824593495994,274471621351418751246,22793963822941239803,21738045011896,4484709544056,
  3862474,54866229187,
  4317026475,9653082292065,4322769780,9668416953090,4328517424,9683768097976,4329848320,9688819735560,13235318858,38067051340607,13260997470,38163077999550,12165777536,34256685005796,12131016100,34131195475615,5280527816,12293361911211,5266061185,12251048479180,5272493464,12269081120191⟩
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
private theorem _aw : cfg.checkAW 8307859725 2709 8302616850 2708 9338324631 (-2156) (-204) 312 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2559206532781067737661) 9770575197289942 15104321241315632 7146560683127268 (-9494140269505182) (-805192428045852) 286565727605404 1237604573855520 (-2540135742180163) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2560178173959277123089) 9770574675072164 15104628737805264 7146868604942556 (-9493390788814918) (-804884081225994) 286375424938564 1237604573855520 (-2540258270666211) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2560575107528017654473) 9770452146586116 15104921448475516 7147161315612808 (-9493363092629050) (-804591370555742) 286333066066060 1237604573855520 (-2540013077928498) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5118413061865352025239) 19541150380465890 30208642460812528 14293121355931088 (-18988280525295668) (-1610384854928542) 573131454796784 2475209145923280 (-5080271480690985) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5120356344221770796095) 19541149336030334 30209257453791792 14293737199561664 (-18986781563915140) (-1609768161288826) 572750849463104 2475209145923280 (-5080516537663081) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5121150211359251858863) 19540904279058238 30209842875132296 14294322620902168 (-18986726171543404) (-1609182739948322) 572666131718096 2475209145923280 (-5080026152187655) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+308680<=t+4*n₀+2*n₁)
  (hn0:0<=n₀) (hn1:0<=n₁)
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
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hn0,hn1,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hn0,hn1,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn1,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn1,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn1,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn1,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn1,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hMark,hGlo,hn0,hn1,hn3,hE,hf,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2709:ℤ)*G_val f.WF f.k (Az z)+2*(156:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=228155699+1)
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
 ⟨1755,2740,1012,38,107,5557,16517,17866883035,237871999,664038181,664153261,5939915999411919616,
  ⟨true,251,252923675,4521,1000,427085,8943056574,9193883097,0,0⟩,⟨true,251,252923675,4521,1000,427085,8943056574,13917320560,0,0⟩,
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
private theorem _aw : cfg.checkAW 8700026775 2740 8694783900 2739 9427712247 (-2024) (-1948) 214 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2661506496989237582754) 10103399303697163 16209883301658318 7779509178299208 (-9002573232415224) (-644896605881520) 229890125458014 809141149377912 (-2492642237377890) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2662446528273993262580) 10103398740735392 16210175440976124 7779801787356804 (-9002254958980732) (-644603527416690) 229761699140294 809141149377912 (-2492769021330360) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2662813554910552584890) 10103271956782922 16210456555550524 7780082901931204 (-9001984400091932) (-644322412842290) 229731976551894 809141149377912 (-2492515314534820) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5323012989970492001056) 20206798592179143 32419766578905494 15559018344882944 (-18005146451273046) (-1289793210791830) 459780250569776 1618282297537308 (-4985284471001980) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5324893052540003360708) 20206797466255601 32420350857541106 15559603562998136 (-18004509904404062) (-1289207053862170) 459523397934336 1618282297537308 (-4985538038906920) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5325627105813122005328) 20206543898350661 32420913086689906 15560165792146936 (-18003968786626462) (-1288644824713370) 459463952757536 1618282297537308 (-4985030625315840) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+308680<=t+4*n₀+2*n₁)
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
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2740:ℤ)*G_val f.WF f.k (Az z)+2*(107:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=237871999+1)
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
