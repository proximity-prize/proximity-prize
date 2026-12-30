import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x1
import ProximityPrize.SubmissionBinaryLower.CrossPrelude76
local notation "OC" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund376
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (MG)
open udH (AOD)
open udj (three)
open udD (VJ)
open ucg (count)
open ucu (VF)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem Bcu:
  PU 1048575 2740 5001 2741=![3757911,6864450760,0,7197888023441620,14793459360178389505,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 2740 5001 5001=![9951441,30836509190,0,32334380708090870,114848480961654183905,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 2740 5001 5002=![9954181,30850211930,0,32348749054933940,114920337064216376975,0,0,0]:=AG9 Bcv (by decide+kernel)
private theorem D0m:
  PU 1048575 2740 5001 7742=![13707981,53053312840,3430347110,55630358734695400,254268894278598782490,22917227205895344055,21855598555020,4700432657910]:=AI6 Bcw (by decide+kernel)
theorem ufc:
  PU 1048575 2740 5001 7742=![13707981,53053312840,3430347110,55630358734695400,254268894278598782490,22917227205895344055,21855598555020,4700432657910]:=
 D0m
private theorem Bcq:
  PU 1048575 2739 4997 2740=![3755170,6856940420,0,7190012872431290,14771881446410085305,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 2739 4997 4998=![9940961,30786673468,0,32282124233343281,114596602769687704523,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 2739 4997 7736=![13692021,52957313598,3426593310,55529696358222471,253640701076951026608,22875980399242009655,21816262487560,4693575717490]:=AI6 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 2739 4997 7737=![13692021,52957313598,3426593310,55529696358222471,253640701076951026608,22875980399242009655,21816262487560,4693575717490]:=AG9 Bcs (by decide+kernel)
theorem ufa:
  PU 1048575 2739 4997 7737=![13692021,52957313598,3426593310,55529696358222471,253640701076951026608,22875980399242009655,21816262487560,4693575717490]:=
 Bct
private abbrev cfg:BP76Core.SG:=
 ⟨1546,2740,1194,7,133,5001,15961,17246107553,202147999,782645834,782760914,5939915999411919616,
  ⟨true,739,10715917342,103,161,427924,7587807050,18301627240,0,0⟩,⟨true,739,10715917342,103,161,427924,7587807050,32810432425,0,0⟩,
  13707981,53053312840,3430347110,55630358734695400,254268894278598782490,22917227205895344055,21855598555020,4700432657910,
  13692021,52957313598,3426593310,55529696358222471,253640701076951026608,22875980399242009655,21816262487560,4693575717490,
  4125270,58435391815,
  3881573540,8547553534950,3886999580,8561728845060,3892429905,8575919953965,3893625736,8580428236835,13695121429,39840605613567,13721391180,39939967466565,3931768925,8680255751230,3914194075,8632842579900,4654658120,10613658773620,4641233896,10575466497921,4647238619,10591832995932⟩
private theorem cert:BP76Core.Cert cfg:=
 ⟨ufc,ufa,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel)⟩
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (marks:Bool:=true):Prop:=
 cfg.Aek f MW marks
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 BP76Core.uzX cert hq f ACs height Kw d red pass
private theorem _aw:cfg.checkAW 8117019075 2740 8111776200 2739 9573831695 (-2388) (-2374) 266=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-2789758245792401229172) 10715950182608832 15876645389075010 7376631337703320 (-9586337022437018) (-1116675470502860) 286420591133334 1196224069464060 (-2937873732322090)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-2790844828631135718920) 10715949676004055 15876997455785510 7376983806257870 (-9585979473808220) (-1116322600421350) 286265015135582 1196224069464060 (-2938000516274560)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-2791313124174757050030) 10715822892051585 15877329126538310 7377315477010670 (-9585649747523820) (-1115990929668550) 286228070235982 1196224069464060 (-2937746809479020)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-5579516488020348909524) 21431900351525643 31753290757864120 14753262665981390 (-19172674032625338) (-2233350939578890) 572841181900652 2392448137399684 (-5875747460890380)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-5581689653697817889020) 21431899338316089 31753994891285120 14753967603090490 (-19171958935367742) (-2232645199415870) 572530029905148 2392448137399684 (-5876001028795320)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-5582626244785060551240) 21431645770411149 31754658232790720 14754630944596090 (-19171299482798942) (-2231981857910270) 572456140105948 2392448137399684 (-5875493615204240)=true:=by decide+kernel
theorem Cww (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BDv:Ts<=f)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (Dbl:f<=LG+E)
  (CEl:2*Lc+300680<=t+4*n₀+2*LG)
  (hG:t+4*n₀+2*LG<=2*Lc+308680)
  (Sf:0<=n₀)
  (hn3:0<=Lc)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=Ts)
  (DIa:E<=0+8000)
  (BNX:3936928*Lc+383376*E+1003588*MW+1048566601344<=4000146*t+6231389*n₀+3014636*LG+56791*f+224671*Ts)
  (Etx:3936928*Lc+283376*E+1003588*MW+1048566601344<=4002646*t+6253889*n₀+2947136*LG+136791*f+304671*Ts)
  (D7E:3936928*Lc+383376*E+1013588*MW+1048566601344<=4000146*t+6241389*n₀+3024636*LG+56791*f+224671*Ts)
  (CLz:6278625*Lc+38338*E+1665095*MW+1048583902848<=4000000*t+6775088*n₀+3406567*LG+107903*f+426875*Ts)
  (CL0:7480163*Lc+728414*E+100359*MW+1048584689280<=4000000*t+5302395*n₀+1968391*LG+107903*f+426875*Ts)
  (CL1:6071933*Lc+728414*E+1906817*MW+1048584164992<=4000000*t+7072859*n₀+3725355*LG+107903*f+426875*Ts)
  (CL2:393693*Lc+728414*E+1274872*MW+1048583378560<=4000000*t+6717445*n₀+3439292*LG+5679*f+22467*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (AFp:∀ z∈S,(2740:ℤ)*VJ f.WF f.k (Az z)+2*(133:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=202147999+1)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.Dmd cert hq f ACs ALl height den red Kw ev BIY S P Az native AFp AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund376
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund476
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (MG)
open udH (AOD)
open udj (three)
open udD (VJ)
open ucg (count)
open ucu (VF)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem Bcu:
  PU 1048575 2690 5409 2691=![3622086,6495607560,0,6811128449423220,13743154428823702155,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 2690 5409 5409=![10934865,36108706800,0,37862674151146320,144207017131069038000,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 2690 5409 5410=![10937555,36123257010,0,37877931133980365,144289542151218387405,0,0,0]:=AG9 Bcv (by decide+kernel)
private theorem D0m:
  PU 1048575 2690 5409 8100=![14555605,58939282870,3245993410,61802238961759750,296685337650020816575,22989214458343735705,21924250536900,4366672182210]:=AI6 Bcw (by decide+kernel)
theorem ufc:
  PU 1048575 2690 5409 8100=![14555605,58939282870,3245993410,61802238961759750,296685337650020816575,22989214458343735705,21924250536900,4366672182210]:=
 D0m
private theorem Bcq:
  PU 1048575 2689 5405 2690=![3619395,6488368770,0,6803538038818365,13722736224296642205,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 2689 5405 5406=![10924077,36054069844,0,37805383223168797,143911169162958083269,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 2689 5405 8094=![14539437,58837466004,3242375360,61695476370505437,295985413409355394149,22948290785042771680,21885222634240,4360183813440]:=AI6 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 2689 5405 8095=![14539437,58837466004,3242375360,61695476370505437,295985413409355394149,22948290785042771680,21885222634240,4360183813440]:=AG9 Bcs (by decide+kernel)
theorem ufa:
  PU 1048575 2689 5405 8095=![14539437,58837466004,3242375360,61695476370505437,295985413409355394149,22948290785042771680,21885222634240,4360183813440]:=
 Bct
private abbrev cfg:BP76Core.SG:=
 ⟨1698,2690,993,978,111,5409,16169,17649230075,206359999,766711922,766824902,5939915999411919616,
  ⟨true,754,10966435383,103,158,427927,7745476441,18709814672,0,0⟩,⟨true,754,10966435383,103,158,427927,7745476441,33547973362,0,0⟩,
  14555605,58939282870,3245993410,61802238961759750,296685337650020816575,22989214458343735705,21924250536900,4366672182210,
  14539437,58837466004,3242375360,61695476370505437,295985413409355394149,22948290785042771680,21885222634240,4360183813440,
  3684030,52571856491,
  4684127280,10612753786440,4690131266,10629074095081,4696139639,10645411469152,4697582090,10650923555240,12969504130,37048603760225,12994837206,37142695979025,12832488616,36561396364495,12796590114,36429934802877,5392209915,12573787117815,5377574176,12530833309436,5384071224,12549112477812⟩
private theorem cert:BP76Core.Cert cfg:=
 ⟨ufc,ufa,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel)⟩
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (marks:Bool:=true):Prop:=
 cfg.Aek f MW marks
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 BP76Core.uzX cert hq f ACs height Kw d red pass
private theorem _aw:cfg.checkAW 8492408925 2690 8487166050 2689 9179681231 (-1986) (-30) 222=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-2931685266145891819264) 11147500791444162 17664740919049996 8451391220019310 (-10923911373190692) (-755231382773704) 266855029906534 953516682767412 (-2773979256984290)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-2932583184892701144602) 11147500253484993 17665018104124496 8451668849713412 (-10923181373316778) (-754953308784638) 266726487040960 953516682767412 (-2774099224872610)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-2932926849573318610237) 11147380285596673 17665283965674596 8451934711263512 (-10923177357281278) (-754687447234538) 266696768378260 953516682767412 (-2773859155228120)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-5863370528468136461468) 22295001568348887 35329481815060330 16902782429015704 (-21847822732133552) (-1510462764562352) 533710059464972 1907033364291180 (-5547958510350530)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-5865166365961755112144) 22295000492430549 35330036185209330 16903337688403908 (-21846362732385724) (-1509906616584220) 533452973733824 1907033364291180 (-5548198446127170)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-5865853695322990043414) 22294760556653909 35330567908309530 16903869411504108 (-21846354700314724) (-1509374893484020) 533393536408424 1907033364291180 (-5547718306838190)=true:=by decide+kernel
theorem Cww (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BDv:Ts<=f)
  (BzL:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (Dbl:f<=LG+E)
  (CEl:2*Lc+300680<=t+4*n₀+2*LG)
  (Sf:0<=n₀)
  (hn3:0<=Lc)
  (hf:0<=f)
  (hr:0<=Ts)
  (EzR:0+8000<=E)
  (BNX:3936928*Lc+383376*E+1003588*MW+1048566601344<=4000146*t+6231389*n₀+3014636*LG+56791*f+224671*Ts)
  (Etx:3936928*Lc+283376*E+1003588*MW+1048566601344<=4002646*t+6253889*n₀+2947136*LG+136791*f+304671*Ts)
  (D7E:3936928*Lc+383376*E+1013588*MW+1048566601344<=4000146*t+6241389*n₀+3024636*LG+56791*f+224671*Ts)
  (CLz:6278625*Lc+38338*E+1665095*MW+1048583902848<=4000000*t+6775088*n₀+3406567*LG+107903*f+426875*Ts)
  (CL0:7480163*Lc+728414*E+100359*MW+1048584689280<=4000000*t+5302395*n₀+1968391*LG+107903*f+426875*Ts)
  (CL1:6071933*Lc+728414*E+1906817*MW+1048584164992<=4000000*t+7072859*n₀+3725355*LG+107903*f+426875*Ts)
  (CL2:393693*Lc+728414*E+1274872*MW+1048583378560<=4000000*t+6717445*n₀+3439292*LG+5679*f+22467*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (AFp:∀ z∈S,(2690:ℤ)*VJ f.WF f.k (Az z)+2*(111:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=206359999+1)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.Dmd cert hq f ACs ALl height den red Kw ev BIY S P Az native AFp AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund476
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund676
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (MG)
open udH (AOD)
open udj (three)
open udD (VJ)
open ucg (count)
open ucu (VF)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem Bcu:
  PU 1048575 2636 5063 2637=![3478203,6112362072,0,6409267003466364,12672723182603868219,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 2636 5063 5063=![9874352,30734338254,0,32227247249981366,115348453135787442909,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 2636 5063 5064=![9876988,30747684322,0,32241241599761536,115419306528724443619,0,0,0]:=AG9 Bcv (by decide+kernel)
private theorem D0m:
  PU 1048575 2636 5063 7700=![13351236,51392244540,3054442594,53888605224938628,245457847056564338496,20437938493568278081,19491161368352,4026518514930]:=AI6 Bcw (by decide+kernel)
theorem ufc:
  PU 1048575 2636 5063 7700=![13351236,51392244540,3054442594,53888605224938628,245457847056564338496,20437938493568278081,19491161368352,4026518514930]:=
 D0m
private theorem Bcq:
  PU 1048575 2635 5059 2636=![3475566,6105410940,0,6401978223705030,12653509959152991795,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 2635 5059 5060=![9864018,30684980616,0,32175492081528030,115097146263715530735,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 2635 5059 7694=![13335630,51298834070,3050968346,53790657368591000,244848562738294130550,20400295287327034585,19455261966404,4020413103990]:=AI6 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 2635 5059 7695=![13335630,51298834070,3050968346,53790657368591000,244848562738294130550,20400295287327034585,19455261966404,4020413103990]:=AG9 Bcs (by decide+kernel)
theorem ufa:
  PU 1048575 2635 5059 7695=![13335630,51298834070,3050968346,53790657368591000,244848562738294130550,20400295287327034585,19455261966404,4020413103990]:=
 Bct
private abbrev cfg:BP76Core.SG:=
 ⟨1587,2636,1049,9,116,5063,15607,16885260053,220628183,717249523,717360235,5939915999411919616,
  ⟨true,806,11027082011,98,148,427937,8279561365,19304546224,0,0⟩,⟨true,806,11027082011,98,148,427937,8279561365,34470392547,0,0⟩,
  13351236,51392244540,3054442594,53888605224938628,245457847056564338496,20437938493568278081,19491161368352,4026518514930,
  13335630,51298834070,3050968346,53790657368591000,244848562738294130550,20400295287327034585,19455261966404,4020413103990,
  3646324,50380304118,
  3976847420,8652461119510,3982285021,8666587784075,3987726844,8680730055263,3988986922,8685383943343,12193459865,34124730603865,12217773012,34213200030591,4038167812,8813428902691,4020466500,8765911983420,4649346676,10435311584074,4636023336,10397814322455,4641957359,10413819022438⟩
private theorem cert:BP76Core.Cert cfg:=
 ⟨ufc,ufa,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel)⟩
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (marks:Bool:=true):Prop:=
 cfg.Aek f MW marks
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 BP76Core.uzX cert hq f ACs height Kw d red pass
private theorem _aw:cfg.checkAW 8072978925 2636 8067736050 2635 9086743735 (-2098) (-2080) 232=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-2505858555742944612482) 9564922904227900 14816474749731234 7010213175807336 (-8566893724442144) (-789991974391372) 236922814786348 915876000182272 (-2491882079697734)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-2506751759181291201344) 9564922410809590 14816758048905144 7010496877676148 (-8566603966473198) (-789707870140086) 236795553033416 915876000182272 (-2491994965526536)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-2507118881860572309674) 9564809524980788 14817027740880392 7010766569651396 (-8566336588347118) (-789438178164838) 236765730088584 915876000182272 (-2491769065321756)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-5011717107992249033158) 19129845795120170 29632949478805070 14020426341840920 (-17133787436940126) (-1579983947681294) 473845629242328 1831751999087616 (-4983764155921220)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-5013503514868942210882) 19129844808283550 29633516077152890 14020993745578544 (-17133207921002234) (-1579415739178722) 473591105736464 1831751999087616 (-4983989927578824)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-5014237760227504427542) 19129619036625946 29634055461103386 14021533129529040 (-17132673164750074) (-1578876355228226) 473531459846800 1831751999087616 (-4983538127169264)=true:=by decide+kernel
theorem Cww (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BDv:Ts<=f)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (Dbl:f<=LG+E)
  (CEl:2*Lc+308680<=t+4*n₀+2*LG)
  (Sf:0<=n₀)
  (hn3:0<=Lc)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=Ts)
  (DIa:E<=0+8000)
  (BNX:3936928*Lc+383376*E+1003588*MW+1048566601344<=4000146*t+6231389*n₀+3014636*LG+56791*f+224671*Ts)
  (Etx:3936928*Lc+283376*E+1003588*MW+1048566601344<=4002646*t+6253889*n₀+2947136*LG+136791*f+304671*Ts)
  (D7E:3936928*Lc+383376*E+1013588*MW+1048566601344<=4000146*t+6241389*n₀+3024636*LG+56791*f+224671*Ts)
  (CLz:6278625*Lc+38338*E+1665095*MW+1048583902848<=4000000*t+6775088*n₀+3406567*LG+107903*f+426875*Ts)
  (CL0:7480163*Lc+728414*E+100359*MW+1048584689280<=4000000*t+5302395*n₀+1968391*LG+107903*f+426875*Ts)
  (CL1:6071933*Lc+728414*E+1906817*MW+1048584164992<=4000000*t+7072859*n₀+3725355*LG+107903*f+426875*Ts)
  (CL2:393693*Lc+728414*E+1274872*MW+1048583378560<=4000000*t+6717445*n₀+3439292*LG+5679*f+22467*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (AFp:∀ z∈S,(2636:ℤ)*VJ f.WF f.k (Az z)+2*(116:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=220628183+1)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.Dmd cert hq f ACs ALl height den red Kw ev BIY S P Az native AFp AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund676
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund776
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (MG)
open udH (AOD)
open udj (three)
open udD (VJ)
open ucg (count)
open ucu (VF)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem Bcu:
  PU 1048575 2740 5557 2741=![3757911,6864450760,0,7197888023441620,14793459360178389505,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 2740 5557 5557=![11475159,38879454792,0,40768010305595220,159406555150421458945,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 2740 5557 5558=![11477899,38894680972,0,40783976093536290,159495277034009984935,0,0,0]:=AG9 Bcv (by decide+kernel)
private theorem D0m:
  PU 1048575 2740 5557 8298=![15231699,63184894682,3430347110,66254080077557750,325949790857915329210,24917145984698091055,23762871548180,4700432657910]:=AI6 Bcw (by decide+kernel)
theorem ufc:
  PU 1048575 2740 5557 8298=![15231699,63184894682,3430347110,66254080077557750,325949790857915329210,24917145984698091055,23762871548180,4700432657910]:=
 D0m
private theorem Bcq:
  PU 1048575 2739 5553 2740=![3755170,6856940420,0,7190012872431290,14771881446410085305,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 2739 5553 5554=![11464123,38822114738,0,40707884977443893,159087848914086679433,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 2739 5553 8292=![15215183,63078344228,3426593310,66142353965485083,325199165888419904158,24873710683740496655,23721448367920,4693575717490]:=AI6 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 2739 5553 8293=![15215183,63078344228,3426593310,66142353965485083,325199165888419904158,24873710683740496655,23721448367920,4693575717490]:=AG9 Bcs (by decide+kernel)
theorem ufa:
  PU 1048575 2739 5553 8293=![15215183,63078344228,3426593310,66142353965485083,325199165888419904158,24873710683740496655,23721448367920,4693575717490]:=
 Bct
private abbrev cfg:BP76Core.SG:=
 ⟨1755,2740,1012,38,107,5557,16517,17866992635,237033559,667705552,667820632,5939915999411919616,
  ⟨true,866,11321630802,101,139,427946,8893673545,20213207195,0,0⟩,⟨true,866,11321630802,101,139,427946,8893673545,35980660272,0,0⟩,
  15231699,63184894682,3430347110,66254080077557750,325949790857915329210,24917145984698091055,23762871548180,4700432657910,
  15215183,63078344228,3426593310,66142353965485083,325199165888419904158,24873710683740496655,23721448367920,4693575717490,
  3820300,55718250214,
  5110254444,11868999487632,5116597785,11886701126625,5122945620,11904420743865,5124486510,11910444596505,14000917435,40960679959395,14027557788,41062080047127,5369111605,12597522702050,5347958835,12536017314120,5830074684,13913474389668,5814675890,13867177304805,5821505760,13886864135235⟩
private theorem cert:BP76Core.Cert cfg:=
 ⟨ufc,ufa,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel)⟩
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (marks:Bool:=true):Prop:=
 cfg.Aek f MW marks
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 BP76Core.uzX cert hq f ACs height Kw d red pass
private theorem _aw:cfg.checkAW 8700026775 2740 8694783900 2739 9427712247 (-2024) (-1948) 214=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-2676205258215037078446) 10159199024591056 16299408015906000 7822474160563320 (-9052293255345366) (-648458393270430) 231159960001506 813609899619348 (-2506408814637690)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-2677145289499792758272) 10159198461629285 16299700155223806 7822766769620916 (-9051974981910874) (-648165314805600) 231031533683786 813609899619348 (-2506535598590160)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-2677512316136352080582) 10159071677676815 16299981269798206 7823047884195316 (-9051704423022074) (-647884200231200) 231001811095386 813609899619348 (-2506281891794620)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-5352410512422090992440) 20318398033966929 32598816007400858 15644948309411168 (-18104586497133330) (-1296916785569650) 462319919656760 1627219798020180 (-5012817625521580)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-5354290574991602352092) 20318396908043387 32599400286036470 15645533527526360 (-18103949950264346) (-1296330628639990) 462063067021320 1627219798020180 (-5013071193426520)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-5355024628264720996712) 20318143340138447 32599962515185270 15646095756675160 (-18103408832486746) (-1295768399491190) 462003621844520 1627219798020180 (-5012563779835440)=true:=by decide+kernel
theorem Cww (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BDv:Ts<=f)
  (BzL:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (Dbl:f<=LG+E)
  (CEl:2*Lc+308680<=t+4*n₀+2*LG)
  (Sf:0<=n₀)
  (hn3:0<=Lc)
  (hf:0<=f)
  (hr:0<=Ts)
  (EzR:0+8000<=E)
  (BNX:3936928*Lc+383376*E+1003588*MW+1048566601344<=4000146*t+6231389*n₀+3014636*LG+56791*f+224671*Ts)
  (Etx:3936928*Lc+283376*E+1003588*MW+1048566601344<=4002646*t+6253889*n₀+2947136*LG+136791*f+304671*Ts)
  (D7E:3936928*Lc+383376*E+1013588*MW+1048566601344<=4000146*t+6241389*n₀+3024636*LG+56791*f+224671*Ts)
  (CLz:6278625*Lc+38338*E+1665095*MW+1048583902848<=4000000*t+6775088*n₀+3406567*LG+107903*f+426875*Ts)
  (CL0:7480163*Lc+728414*E+100359*MW+1048584689280<=4000000*t+5302395*n₀+1968391*LG+107903*f+426875*Ts)
  (CL1:6071933*Lc+728414*E+1906817*MW+1048584164992<=4000000*t+7072859*n₀+3725355*LG+107903*f+426875*Ts)
  (CL2:393693*Lc+728414*E+1274872*MW+1048583378560<=4000000*t+6717445*n₀+3439292*LG+5679*f+22467*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (AFp:∀ z∈S,(2740:ℤ)*VJ f.WF f.k (Az z)+2*(107:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=237033559+1)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.Dmd cert hq f ACs ALl height den red Kw ev BIY S P Az native AFp AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund776
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def CiT:SK:=⟨11839362,4862060,393693,1659760,107903,586210,426875⟩
theorem OaY (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:GUB H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=491960*H+3508040*a+107903*i+426875*m-1659760*x0+877009*xC+305746*y+8770100*ρ-4199992*τ+400001*φ+11839362:=by
 obtain ⟨⟨_,f4_1⟩,_,_,_,f9,MX,_,_,Mv,Qf,Rc,TZ,⟨MQ,_⟩,_,_,_,_,_,Z9,_,_,_,_,_,_,_⟩:=hh
 by_contra! lY
 have KG:0<=-491960*H-3508040*a-107903*i-426875*m+1659760*x0-877009*xC-305746*y-8770100*ρ+4199992*τ-400001*φ-11839363:=OC lY
 linarith
theorem ObH {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=438505*((8*a+20*ρ-8*τ))+491960*(H)+305746*(y)-691952*(τ)+877009*(SB 2 τ)+400001*(φ)+107903*(i)+426875*(m)-1659760*((a%2))+11839362:=by
 have hL:=OaY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Idv s dv info OA)
 linarith only[hL]
theorem OaZ (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:GUC H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=491960*H+3508040*a+107903*i+426875*m-1659760*x0+877009*xC+305746*y+8770100*ρ-4199992*τ+400001*φ+4862060:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,OO,⟨MQ,f19_1⟩,Ko,_,Uw,VQ,PA,_,⟨Rm,_⟩,⟨yQ,f32_1⟩,XJ,Zc,⟨Xc,f35_1⟩,⟨kG,f38_1⟩,XW,f44,Sc,f46,_,_,_,_,_,⟨_,g2_1⟩,_,⟨g4,_⟩,_⟩:=hh
 by_contra! lY
 have KG:0<=-491960*H-3508040*a-107903*i-426875*m+1659760*x0-877009*xC-305746*y-8770100*ρ+4199992*τ-400001*φ-4862061:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases VQ with VQ|VQ<;>[(rcases PA with PA|⟨PA,f26_1⟩<;>[(cases KO x3 0<;>[(cases KO a 2<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x5 1<;>[(cases KO ρ (-1)<;>linarith);(cases KO x7 2<;>[linarith;(cases KO x3 (-1)<;>[linarith;(cases KO x1 2<;>linarith)])])])])]);linarith]);linarith]);(rcases PA with PA|⟨PA,f26_1⟩<;>[(cases KO x7 0<;>[linarith;(cases KO x3 0<;>[(cases KO x5 1<;>[(cases KO H 1<;>linarith);linarith]);linarith])]);linarith])]);(rcases PA with PA|⟨PA,f26_1⟩<;>[(rcases Uw with Uw|Uw|Uw<;>[linarith;linarith;(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith);linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith)]);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x4 0<;>[(cases KO x6 0<;>[linarith;(cases KO xC 1<;>linarith)]);(cases KO x2 1<;>linarith)]);(cases KO x4 0<;>[(cases KO x6 0<;>[linarith;(cases KO xC 1<;>linarith)]);(cases KO x2 1<;>linarith)])]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x6 0<;>[(cases KO x4 (-1)<;>linarith);(cases KO x4 0<;>[(cases KO xC 1<;>linarith);(cases KO x2 1<;>linarith)])]);(cases KO x6 0<;>[(cases KO x4 (-1)<;>[(rcases OO with OO|OO|OO<;>linarith);linarith]);(cases KO x4 0<;>[(cases KO xC 1<;>linarith);(cases KO x2 1<;>linarith)])])])])])]);(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>linarith)])])]
theorem ObI {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=438505*((8*a+20*ρ-8*τ))+491960*(H)+305746*(y)-691952*(τ)+877009*(SB 2 τ)+400001*(φ)+107903*(i)+426875*(m)-1659760*((a%2))+4862060:=by
 have hL:=OaZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Idw s dv info OA)
 linarith only[hL]
theorem Oaa (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ) (hh:GUD H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ):
 0<=491960*H+3508040*a+107903*i+426875*m-1659760*x0-586210*xA+877009*xC+305746*y+8770100*ρ-4199992*τ+400001*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,Om,RF,PA,Vu,⟨Xc,f35_1⟩,ZC,kG,Oy,Sp,f50,⟨ALO,f111_1⟩,ADO,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-491960*H-3508040*a-107903*i-426875*m+1659760*x0+586210*xA-877009*xC-305746*y-8770100*ρ+4199992*τ-400001*φ-1:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(cases KO t 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO x3 0<;>linarith);linarith]);(cases KO x1 1<;>[(cases KO ρ 0<;>[linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith)]);(cases KO t 2<;>[(cases KO ρ 0<;>linarith);(cases KO x1 2<;>[(cases KO x3 1<;>linarith);(cases KO t 3<;>[linarith;(cases KO x1 3<;>linarith)])])])])])]);(rcases Om with Om|Om|Om|Om<;>[linarith;(rcases Oy with Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x3 0<;>[linarith;(cases KO x1 2<;>[linarith;(cases KO ρ (-1)<;>[linarith;(cases KO xC 1<;>linarith)])])])]);(cases KO x2 1<;>[linarith;(cases KO x3 0<;>[linarith;(cases KO x1 2<;>linarith)])]);(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith);(cases KO x2 1<;>[linarith;(cases KO x3 0<;>[linarith;(cases KO x1 2<;>linarith)])]);(cases KO x2 1<;>[linarith;(cases KO x3 0<;>[linarith;(cases KO x1 2<;>linarith)])])]);(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x1 2<;>[linarith;(cases KO x3 1<;>[(cases KO xC 1<;>linarith);linarith])])]);(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO ρ 1<;>[(cases KO x2 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO ρ 0<;>[(cases KO H 6<;>[linarith;(cases KO a 5<;>[linarith;(cases KO x3 1<;>[(cases KO xC 1<;>linarith);linarith])])]);(cases KO x2 2<;>linarith)])])]);(rcases ADO with ADO|ADO|ADO<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith);linarith;linarith])]);(cases KO ρ 1<;>[(cases KO x2 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO ρ 0<;>linarith)])]);(rcases ADO with ADO|ADO|ADO<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith);linarith;linarith])]);(cases KO x2 1<;>[linarith;(cases KO ρ 1<;>[(cases KO x1 1<;>[linarith;(cases KO ρ 0<;>linarith)]);linarith])]);(cases KO x2 1<;>[linarith;(cases KO ρ 1<;>linarith)]);(cases KO x2 1<;>[linarith;(cases KO ρ 1<;>[(cases KO x1 1<;>linarith);linarith])]);(cases KO ρ 1<;>[(cases KO x2 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO ρ 0<;>[(cases KO H 6<;>linarith);linarith])])]);(rcases ADO with ADO|ADO|ADO<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith);linarith;linarith])]);(cases KO ρ 1<;>[(cases KO x2 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO ρ 0<;>[(cases KO H 6<;>linarith);(cases KO x2 2<;>linarith)])])]);(rcases ADO with ADO|ADO|ADO<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[linarith;(cases KO x2 2<;>linarith)]);linarith;linarith])])]);(cases KO ρ 1<;>[(cases KO x2 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO ρ 0<;>[(cases KO H 6<;>linarith);(cases KO x2 2<;>linarith)])])]);(rcases ADO with ADO|ADO|ADO<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO x3 (-1)<;>linarith);(cases KO x2 2<;>linarith)]);(cases KO x2 3<;>linarith);linarith])])])]);linarith;linarith])]
theorem ObJ {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=438505*((8*a+20*ρ-8*τ))+491960*(H)+305746*(y)-691952*(τ)+877009*(SB 2 τ)+400001*(φ)+107903*(i)+426875*(m)-1659760*((a%2))-586210*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=Oaa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Idy s dv info OA)
 linarith only[hL]
theorem Oab (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:GUE H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ):
 0<=491960*H+3508040*a+107903*i+426875*m-1659760*x0+877009*xC+305746*y+8770100*ρ-4199992*τ+400001*φ-393693:=by
 obtain ⟨⟨_,f4_1⟩,_,f9,MX,Mv,Qf,Rc,TZ,⟨MQ,_⟩,_,Vu,_,_,_,_⟩:=hh
 by_contra! lY
 have KG:0<=-491960*H-3508040*a-107903*i-426875*m+1659760*x0-877009*xC-305746*y-8770100*ρ+4199992*τ-400001*φ+393692:=OC lY
 linarith
theorem ObK {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=438505*((8*a+20*ρ-8*τ))+491960*(H)+305746*(y)-691952*(τ)+877009*(SB 2 τ)+400001*(φ)+107903*(i)+426875*(m)-1659760*((a%2))-393693:=by
 have hL:=Oab _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Idz s dv info OA)
 linarith only[hL]
theorem Oac (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:GUF H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=491960*H+3508040*a+107903*i+426875*m-1659760*x0+877009*xC+305746*y+8770100*ρ-4199992*τ+400001*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,Qb,Rm,⟨XJ,f33_1⟩,Xc,WH,Sc,ZE,⟨ALO,_⟩,ADO,_,⟨gdv,_⟩,_,⟨_,g2_1⟩,⟨g3,_⟩,_⟩:=hh
 by_contra! lY
 have KG:0<=-491960*H-3508040*a-107903*i-426875*m+1659760*x0-877009*xC-305746*y-8770100*ρ+4199992*τ-400001*φ-1:=OC lY
 rcases Rm with Rm|Rm|Rm<;>[(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[(cases KO x3 0<;>[(cases KO t 3<;>[linarith;(cases KO x4 1<;>linarith)]);linarith]);(cases KO x4 0<;>linarith)]);linarith;(cases KO x4 0<;>linarith)]);linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(cases KO x4 0<;>[linarith;(cases KO x0 1<;>linarith)])]);linarith;(cases KO x4 0<;>linarith)]);linarith;linarith;linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO x4 0<;>[linarith;(cases KO τ 1<;>[(cases KO ρ 0<;>[(cases KO x3 0<;>[(cases KO t 3<;>[linarith;(cases KO x4 1<;>linarith)]);linarith]);linarith]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO x2 1<;>[linarith;(cases KO x3 0<;>[(cases KO a 6<;>linarith);linarith])])])])]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO x2 1<;>[linarith;(cases KO x4 0<;>[linarith;(cases KO x3 0<;>[(cases KO H 6<;>[(cases KO a 6<;>linarith);(cases KO x1 3<;>linarith)]);linarith])])])]);(cases KO x4 0<;>linarith)]);(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[(cases KO x3 0<;>[(cases KO t 3<;>[linarith;(cases KO x4 1<;>linarith)]);linarith]);(cases KO x4 0<;>linarith)]);linarith;(cases KO x4 0<;>linarith)]);linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(cases KO x4 0<;>[linarith;(cases KO x0 1<;>linarith)])]);linarith;(cases KO x4 0<;>linarith)]);linarith;linarith;linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO x4 0<;>[linarith;(cases KO τ 1<;>[(cases KO ρ 0<;>[(cases KO x3 0<;>[(cases KO t 3<;>[linarith;(cases KO x4 1<;>linarith)]);linarith]);linarith]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO x2 1<;>[linarith;(cases KO x3 0<;>[(cases KO a 6<;>linarith);linarith])])])])]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO x2 1<;>[linarith;(cases KO x4 0<;>[linarith;(cases KO x3 0<;>[(cases KO H 6<;>[(cases KO a 6<;>linarith);(cases KO x1 3<;>linarith)]);linarith])])])]);(cases KO x4 0<;>linarith)]);(cases KO ρ 1<;>[(cases KO x2 1<;>[(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[(cases KO x3 0<;>[(cases KO t 3<;>linarith);linarith]);linarith]);linarith;linarith]);(cases KO x1 1<;>[linarith;(cases KO ρ 0<;>[(cases KO x3 0<;>[(cases KO H 5<;>[linarith;(cases KO ρ (-1)<;>[linarith;(cases KO a 5<;>[linarith;(cases KO x4 0<;>linarith)])])]);linarith]);(cases KO x2 2<;>linarith)])])]);(rcases ADO with ADO|ADO|ADO<;>[(cases KO x2 2<;>linarith);linarith;linarith])])]);(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[(cases KO x3 0<;>[(cases KO t 3<;>linarith);linarith]);(cases KO x4 0<;>linarith)]);linarith;(cases KO x4 0<;>linarith)]);linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(cases KO x4 0<;>[linarith;(cases KO x0 1<;>linarith)])]);linarith;(cases KO x4 0<;>linarith)]);linarith;linarith;linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO x4 0<;>[linarith;(cases KO τ 1<;>[(cases KO ρ 0<;>[(cases KO x3 0<;>[(cases KO t 3<;>linarith);linarith]);linarith]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO x2 1<;>linarith)])])]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO x2 1<;>linarith)]);(cases KO x4 0<;>linarith)]);(cases KO ρ 1<;>[(cases KO x2 1<;>[(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[(cases KO x3 0<;>[(cases KO t 3<;>linarith);linarith]);linarith]);linarith;linarith]);(cases KO x1 1<;>[linarith;(cases KO ρ 0<;>[(cases KO x3 0<;>[(cases KO H 5<;>linarith);linarith]);(cases KO x2 2<;>linarith)])])]);(rcases ADO with ADO|ADO|ADO<;>[(cases KO x2 2<;>linarith);(cases KO x2 3<;>[linarith;(cases KO x4 (-4)<;>linarith)]);linarith])])])]);(rcases Qb with Qb|Qb|Qb<;>[(cases KO t 1<;>[(cases KO x4 0<;>linarith);(cases KO x1 1<;>[(rcases Ko with Ko|Ko<;>[(cases KO ρ 0<;>linarith);linarith]);(cases KO x3 0<;>[(cases KO y 1<;>[(cases KO t 2<;>[linarith;(cases KO x1 2<;>linarith)]);(rcases Ko with Ko|Ko<;>[(cases KO ρ (-1)<;>[(cases KO x4 2<;>[linarith;(cases KO a 6<;>[linarith;(cases KO x1 3<;>linarith)])]);(cases KO x0 1<;>linarith)]);linarith])]);linarith])])]);linarith;(cases KO x4 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO t 1<;>linarith);linarith])])]);(rcases Qb with Qb|Qb|Qb<;>[(cases KO y 1<;>[(cases KO t 1<;>[linarith;(cases KO ρ 0<;>linarith)]);(rcases Ko with Ko|Ko<;>[(cases KO x1 1<;>[(cases KO ρ 0<;>linarith);linarith]);linarith])]);linarith;(cases KO x4 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO t 1<;>linarith);linarith])])])]
theorem ObL {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=438505*((8*a+20*ρ-8*τ))+491960*(H)+305746*(y)-691952*(τ)+877009*(SB 2 τ)+400001*(φ)+107903*(i)+426875*(m)-1659760*((a%2))+0:=by
 have hL:=Oac _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id0 s dv info OA)
 linarith only[hL]
theorem OlV {j:ℕ} (OA:j=0):
 Brp ⟨438505,491960,0,305746,-691952,877009,400001⟩ CiT 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=ObH s div info OA
  norm_num [CiT,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=ObI s div info OA
  norm_num [CiT,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=ObJ s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [CiT,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=ObK s div info OA
  norm_num [CiT,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=ObL s div info OA
  norm_num [CiT,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem Olf {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:CiT.total
  ((⟨438505,491960,0,305746,-691952,877009,400001⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs CiT
   4199997 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[CiT,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def Dnr:SK:=⟨13816017,1850983,39369,611755,568,72841,42687⟩
theorem OnI (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:HZd H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=925496*H+3074504*a+568*i+42687*m-611755*x0+384310*y+7686260*ρ-4199994*τ+1850977*φ+13816017:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,_,Mv,Qf,_,_,⟨MQ,f19_1⟩,Ko,_,Uw,_,_,Z9,tH,_,AZL,_⟩:=hh
 by_contra! lY
 have KG:0<=-925496*H-3074504*a-568*i-42687*m+611755*x0-384310*y-7686260*ρ+4199994*τ-1850977*φ-13816018:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(rcases Uw with Uw|Uw|Uw<;>[linarith;(rcases tH with tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases AZL with AZL|AZL|AZL|AZL<;>linarith);linarith;linarith;linarith;linarith;(rcases AZL with AZL|AZL|AZL|AZL<;>linarith)]);(rcases tH with tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH<;>linarith)])]
theorem OnN {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125490*(τ)+1850977*(φ)+568*(i)+42687*(m)-611755*((a%2))+13816017:=by
 have hL:=OnI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV2 s dv info OA)
 linarith only[hL]
theorem OnJ (H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ) (hh:HZe H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ):
 0<=925496*H+3074504*a+568*i+42687*m-611755*x0+384310*y+7686260*ρ-4199994*τ+1850977*φ+1850983:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,_,TZ,⟨MQ,f19_1⟩,Ko,Om,Uw,VQ,PA,Vu,⟨Rm,f31_1⟩,⟨yQ,f32_1⟩,XJ,Zc,Sc,⟨ALO,_⟩,ADO,⟨gdv,_⟩,_,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,_⟩,⟨g5,_⟩,⟨_,g6_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-925496*H-3074504*a-568*i-42687*m+611755*x0-384310*y-7686260*ρ+4199994*τ-1850977*φ-1850984:=OC lY
 rcases PA with PA|⟨PA,f26_1⟩<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x5 0<;>[linarith;(cases KO ρ (-1)<;>[(rcases VQ with VQ|VQ<;>[(cases KO x1 2<;>[linarith;(cases KO x5 1<;>[linarith;(rcases Vu with Vu|Vu|Vu|Vu|Vu|Vu|Vu<;>[(cases KO x3 (-1)<;>[(cases KO a 8<;>[linarith;(cases KO x1 4<;>[linarith;(cases KO x5 2<;>[linarith;(cases KO ρ (-4)<;>[(cases KO x3 (-2)<;>[(cases KO x5 3<;>linarith);linarith]);(cases KO x1 5<;>[(cases KO x4 3<;>linarith);(cases KO t 5<;>linarith)])])])])]);(cases KO x0 1<;>linarith)]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO t 3<;>[linarith;(cases KO ρ (-2)<;>linarith)])]);linarith;linarith;(cases KO x1 4<;>[linarith;(cases KO x5 2<;>[linarith;(cases KO ρ (-4)<;>[(cases KO x3 (-2)<;>[(cases KO x5 3<;>linarith);linarith]);(cases KO x1 5<;>[(cases KO x4 3<;>linarith);(cases KO t 5<;>linarith)])])])]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO t 3<;>[linarith;(cases KO ρ (-2)<;>linarith)])]);linarith])])]);(cases KO t 4<;>[linarith;(cases KO x5 2<;>linarith)])]);(cases KO x3 0<;>[(cases KO a 2<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x4 1<;>linarith)])]);linarith])])]);(rcases Uw with Uw|Uw|Uw<;>[linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO t 2<;>[(cases KO x1 1<;>[(cases KO t 1<;>[linarith;(cases KO x2 1<;>linarith)]);(cases KO τ 2<;>[(cases KO x2 1<;>linarith);linarith])]);(cases KO x5 1<;>[linarith;(cases KO xC 1<;>[(cases KO H 1<;>[(cases KO x1 2<;>linarith);(cases KO x1 2<;>linarith)]);(cases KO τ 3<;>[(cases KO H 1<;>[(cases KO x1 2<;>linarith);(cases KO x1 2<;>linarith)]);(cases KO x2 2<;>linarith)])])])]);(cases KO x2 1<;>linarith);linarith]);(cases KO x2 1<;>linarith);linarith;(rcases Om with Om|Om|Om|Om<;>linarith);linarith;(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO x4 1<;>[(cases KO t 2<;>[(cases KO x1 1<;>[(cases KO t 1<;>linarith);linarith]);linarith]);linarith]);(cases KO x2 1<;>linarith);linarith])]);(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x5 2<;>[(cases KO x1 2<;>[(cases KO t 2<;>linarith);(cases KO x3 0<;>linarith)]);(cases KO ρ (-1)<;>[(rcases ADO with ADO|ADO|ADO<;>[(cases KO x2 2<;>[(cases KO x5 3<;>linarith);linarith]);linarith;(cases KO x2 2<;>[(cases KO x5 3<;>linarith);linarith])]);linarith])])]);(cases KO x2 1<;>[linarith;(cases KO x5 0<;>[linarith;(cases KO φ 2<;>[(cases KO t 1<;>[linarith;(cases KO ρ 1<;>[(cases KO t 2<;>[linarith;(cases KO x5 1<;>[linarith;(cases KO φ 1<;>[(cases KO t 3<;>[linarith;(cases KO φ 0<;>[(cases KO t 4<;>[linarith;(cases KO x5 2<;>linarith)]);(cases KO x5 2<;>[(cases KO H 4<;>linarith);linarith])])]);(cases KO H 2<;>linarith)])])]);linarith])]);(cases KO ρ 1<;>linarith)])])]);(cases KO x2 1<;>linarith);linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x4 1<;>[(cases KO x5 2<;>[(cases KO x3 0<;>linarith);(cases KO x1 2<;>[linarith;(cases KO ρ (-1)<;>linarith)])]);linarith])])])])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x3 0<;>[(cases KO x1 2<;>[linarith;(cases KO x5 3<;>linarith)]);linarith])]);(cases KO x2 1<;>[linarith;(cases KO ρ 1<;>[(cases KO x5 1<;>[linarith;(cases KO φ 1<;>[(cases KO t 3<;>[linarith;(cases KO φ 0<;>[(cases KO t 4<;>[linarith;(cases KO x5 2<;>linarith)]);(cases KO x5 2<;>[(cases KO H 4<;>linarith);linarith])])]);(cases KO t 3<;>linarith)])]);linarith])]);(cases KO x2 1<;>linarith);linarith;linarith;(cases KO x2 1<;>linarith)])])]
theorem OnO {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125490*(τ)+1850977*(φ)+568*(i)+42687*(m)-611755*((a%2))+1850983:=by
 have hL:=OnJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV3 s dv info OA)
 linarith only[hL]
theorem OnK (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ) (hh:HZf H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ):
 0<=925496*H+3074504*a+568*i+42687*m-611755*x0-72841*xA+384310*y+7686260*ρ-4199994*τ+1850977*φ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,Mv,Qf,_,_,⟨MQ,f19_1⟩,Ko,Om,RF,PA,Vu,Z9,⟨Xc,f35_1⟩,⟨WH,f36_1⟩,ZC,kG,⟨tH,f39_1⟩,⟨qG,_⟩,ZE,Sp,⟨ALO,_⟩,_,⟨g1,_⟩,⟨g2,g2_1⟩,⟨_,g5_1⟩,⟨_,g7_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-925496*H-3074504*a-568*i-42687*m+611755*x0+72841*xA-384310*y-7686260*ρ+4199994*τ-1850977*φ-1:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(cases KO t 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO x4 0<;>linarith);linarith]);(cases KO x1 1<;>[(cases KO ρ 0<;>[linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith)]);(cases KO t 2<;>[(cases KO x3 1<;>linarith);(cases KO x1 2<;>[(cases KO x4 1<;>linarith);(cases KO t 3<;>[(cases KO x4 1<;>linarith);(cases KO x1 3<;>linarith)])])])])])]);(rcases Z9 with Z9|Z9|Z9<;>[(rcases Om with Om|Om|Om|Om<;>[linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x5 0<;>[linarith;(cases KO ρ 1<;>linarith)]);(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO ρ 1<;>linarith);linarith;linarith;linarith;linarith])]);(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO t 5<;>linarith)]);(cases KO x4 1<;>[(cases KO x2 1<;>linarith);(cases KO x6 2<;>[(cases KO x5 1<;>[(cases KO x3 0<;>linarith);linarith]);(cases KO x1 1<;>[linarith;(cases KO x2 1<;>linarith)])])]);linarith;linarith;linarith;linarith]);(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO t 5<;>linarith)]);(cases KO x4 1<;>[(cases KO x2 1<;>linarith);(cases KO x1 1<;>[(cases KO ρ 1<;>linarith);(cases KO x5 2<;>linarith)])]);linarith;linarith;linarith;linarith])])]);linarith;linarith]);linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>[(cases KO x4 1<;>linarith);linarith]);(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>[(cases KO x5 0<;>[linarith;(cases KO x4 1<;>linarith)]);linarith]);linarith;linarith;linarith;linarith])]);(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x1 2<;>linarith)]);(cases KO x4 1<;>[linarith;(cases KO x1 1<;>[(cases KO ρ 1<;>linarith);(cases KO τ 2<;>linarith)])]);linarith;linarith;linarith;linarith]);(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x1 2<;>linarith)]);(cases KO x4 1<;>[linarith;(cases KO x1 1<;>[(cases KO ρ 1<;>linarith);(cases KO x5 2<;>[linarith;(cases KO ρ 0<;>linarith)])])]);linarith;linarith;linarith;linarith])])])])]
theorem OnP {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125490*(τ)+1850977*(φ)+568*(i)+42687*(m)-611755*((a%2))-72841*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=OnK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV4 s dv info OA)
 linarith only[hL]
theorem OnL (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:HZg H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ):
 0<=925496*H+3074504*a+568*i+42687*m-611755*x0+384310*y+7686260*ρ-4199994*τ+1850977*φ-39369:=by
 obtain ⟨⟨f6,f6_1⟩,f9,MX,Mv,Qf,_,_,⟨MQ,f19_1⟩,⟨RF,f22_1⟩,Vu,kG,ANa,⟨g1,_⟩,⟨_,g5_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-925496*H-3074504*a-568*i-42687*m+611755*x0-384310*y-7686260*ρ+4199994*τ-1850977*φ+39368:=OC lY
 rcases kG with kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG<;>linarith
theorem OnQ {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125490*(τ)+1850977*(φ)+568*(i)+42687*(m)-611755*((a%2))-39369:=by
 have hL:=OnL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV5 s dv info OA)
 linarith only[hL]
theorem OnM (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:HZh H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ):
 0<=925496*H+3074504*a+568*i+42687*m-611755*x0+384310*y+7686260*ρ-4199994*τ+1850977*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,_,⟨MQ,f19_1⟩,Ko,_,VQ,Qb,Rm,⟨XJ,f33_1⟩,⟨Zc,f34_1⟩,Xc,WH,⟨ZC,f37_1⟩,Oy,⟨_,f111_1⟩,⟨AT7,f113_1⟩,_,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,_,⟨g5,_⟩,⟨_,g6_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! lY
 have KG:0<=-925496*H-3074504*a-568*i-42687*m+611755*x0-384310*y-7686260*ρ+4199994*τ-1850977*φ-1:=OC lY
 rcases Rm with Rm|Rm|Rm<;>[(rcases Oy with Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy<;>[(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(cases KO x4 1<;>linarith)]);linarith;(cases KO x4 1<;>linarith)])]);linarith;(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO x6 0<;>[linarith;(cases KO x0 1<;>linarith)])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO τ 1<;>linarith)])])]);linarith;linarith;linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO τ 1<;>[(cases KO x5 0<;>[linarith;(cases KO ρ 0<;>[linarith;(cases KO x4 1<;>linarith)])]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO x2 1<;>linarith)])]);(rcases Ko with Ko|Ko<;>[linarith;(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[linarith;(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith);linarith])]);(cases KO x5 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);linarith])])]);(rcases Ko with Ko|Ko<;>[(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(cases KO x4 1<;>linarith)]);linarith;(cases KO x4 1<;>linarith)])]);(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(cases KO x0 1<;>[(cases KO a 1<;>[(cases KO x4 0<;>linarith);linarith]);linarith])]);(cases KO x2 1<;>linarith);(cases KO x4 0<;>linarith)])])]);(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO x6 0<;>[linarith;(cases KO x0 1<;>[(cases KO a 1<;>[(cases KO t 1<;>[linarith;(cases KO τ 1<;>linarith)]);linarith]);linarith])])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO τ 1<;>linarith)])])]);(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO x6 0<;>[linarith;(cases KO x0 1<;>[(cases KO a 1<;>linarith);linarith])])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO τ 1<;>linarith)])])]);(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO x6 0<;>[linarith;(cases KO x0 1<;>[(cases KO a 1<;>linarith);linarith])])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO τ 1<;>linarith)])])]);(rcases Qb with Qb|Qb|Qb<;>[(cases KO x4 1<;>linarith);linarith;(cases KO x4 1<;>linarith)])]);(rcases Qb with Qb|Qb|Qb<;>[(cases KO t 1<;>[(cases KO x5 0<;>linarith);(cases KO x1 1<;>[(rcases Ko with Ko|Ko<;>[(cases KO ρ 0<;>[linarith;(cases KO x4 1<;>linarith)]);linarith]);(cases KO x3 0<;>[(cases KO x5 1<;>[linarith;(cases KO ρ (-1)<;>[(cases KO a 6<;>[linarith;(cases KO x1 3<;>[linarith;(cases KO x5 2<;>linarith)])]);linarith])]);linarith])])]);linarith;(cases KO x5 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);linarith])])]);(rcases Qb with Qb|Qb|Qb<;>[(cases KO x4 1<;>[(cases KO x5 0<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x3 0<;>[(cases KO x4 2<;>linarith);linarith])])])]);linarith;(cases KO x5 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);linarith])])])]
theorem OnR {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125490*(τ)+1850977*(φ)+568*(i)+42687*(m)-611755*((a%2))+0:=by
 have hL:=OnM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV6 s dv info OA)
 linarith only[hL]
theorem O0n {j:ℕ} (OA:j=1):
 Brp ⟨384313,925496,0,384310,-1125490,0,1850977⟩ Dnr 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=OnN s div info OA
  norm_num [Dnr,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=OnO s div info OA
  norm_num [Dnr,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=OnP s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [Dnr,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=OnQ s div info OA
  norm_num [Dnr,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=OnR s div info OA
  norm_num [Dnr,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem O0o {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:Dnr.total
  ((⟨384313,925496,0,384310,-1125490,0,1850977⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs Dnr
   4199997 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[Dnr,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
