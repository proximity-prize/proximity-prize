import ProximityPrize.SubmissionBinaryLower.BPFix77a
import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x0
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x5
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OB" => (by clear * - ;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfOldcapcommon076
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
  PU 1048575 2576 5774 2577=![3321753,5704557152,0,5981653163379824,11558049324940664924,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 2576 5774 5775=![11561400,40109204000,0,42057495121415600,169556221502031158900,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 2576 5774 8351=![14879288,62117308944,2850619632,65134638065150312,323913330779723902056,21109685920568516068,20131789740944,3672311985776]:=AI6 Bcv (by decide+kernel)
theorem ufc:
  PU 1048575 2576 5774 8351=![14879288,62117308944,2850619632,65134638065150312,323913330779723902056,21109685920568516068,20131789740944,3672311985776]:=
 Bcw
private theorem Bcq:
  PU 1048575 2575 5770 2576=![3319176,5697918800,0,5974692356750600,11540118287063783900,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 2575 5770 5770=![11545323,40021517956,0,41965549752645175,169045021797956007200,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 2575 5770 5771=![11547898,40036375706,0,41981129214537400,169134915293074145450,0,0,0]:=AG9 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 2575 5770 8345=![14863210,62013025115,2847299169,65025288677293975,323171373594354407300,21071658201174824100,20095523638905,3666607433775]:=AI6 Bcs (by decide+kernel)
private theorem CCs:
  PU 1048575 2575 5770 8346=![14863211,62013033460,2847301744,65025297427649775,323171446616073558300,21071680733341009100,20095545127280,3666614064400]:=AG9 Bct (by decide+kernel)
theorem ufa:
  PU 1048575 2575 5770 8346=![14863211,62013033460,2847301744,65025297427649775,323171446616073558300,21071680733341009100,20095545127280,3666614064400]:=
 CCs
private abbrev cfg:BP76Core.SG:=
 ⟨1820,2576,953,268,239,5774,16078,17357047031,235302543,672616158,672724350,5939915999411919616,
  ⟨true,859,10998378699,101,140,427945,8828876102,19825157649,0,0⟩,⟨true,859,10998378699,101,140,427945,8828876102,35236958929,0,0⟩,
  14879288,62117308944,2850619632,65134638065150312,323913330779723902056,21109685920568516068,20131789740944,3672311985776,
  14863211,62013033460,2847301744,65025297427649775,323171446616073558300,21071680733341009100,20095545127280,3666614064400,
  3580421,50697724496,
  5260793565,12008363451135,5267132780,12025921039405,5273476390,12043496277995,5275133500,12049774515415,13438305706,38372185610780,13464100455,38468420807292,7137411096,17433606040014,7112571620,17356922621185,6920072510,16783418551025,6903110984,16730856451078,6910529045,16752940965355⟩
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
private theorem _aw:cfg.checkAW 8755601250 2576 8750358375 2575 9372214111 (-1906) (-1370) 478=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-2654203043217907006380) 9997173805877034 16676362899914540 8142768929039840 (-8713082296135026) (-384912781141840) 378337609189012 1810104250131260 (-2231643074447248)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-2654974534753573864278) 9997173255938227 16676601428090486 8143007926642926 (-8712685093805548) (-384673314436844) 378014361654118 1810104250131260 (-2231748424611776)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-2655271230758524027278) 9997067905773699 16676835412188022 8143241910740462 (-8712516910062828) (-384439330339308) 377955681486950 1810104250131260 (-2231537601520864)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-5308406082489797404370) 19994347596890857 33352725775035722 16285537845973542 (-17426164579315950) (-769825561711388) 756675217815418 3620208497571380 (-4463286145576608)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-5309949065561131120166) 19994346497013243 33353202831387614 16286015841179714 (-17425370174656994) (-769346628301396) 756028722745630 3620208497571380 (-4463496845905664)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-5310542457571031446166) 19994135796684187 33353670799582686 16286483809374786 (-17425033807171554) (-768878660106324) 755911362411294 3620208497571380 (-4463075199723840)=true:=by decide+kernel
theorem ONU (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BzL:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (Fov:2*E<=t+MW)
  (Dbl:f<=LG+E)
  (C1K:16*Lc+E+2097176<=8*t+12*n₀+7*LG)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hr:0<=Ts)
  (Bmi:0<=MW)
  (DeM:0+45000<=f)
  (C5z:Ts<=LG)
  (GWU:3936928*Lc+283376*E+1003588*MW+1047959475840<=4000000*t+6291243*n₀+3002490*LG+113582*f+449342*Ts)
  (K2:265681<=t+4*n₀+2*LG-2*Lc)
  (hE:0<=E)
  (ht0:0<=t)
  (hX0:3936928*Lc+383376*E+1003588*MW+1048566601344<=4000146*t+6231389*n₀+3014636*LG+113582*f+449342*Ts)
  (hX1:3936928*Lc+283376*E+1003588*MW+1048566601344<=4002646*t+6253889*n₀+2947136*LG+273582*f+609342*Ts)
  (hX2:3936928*Lc+383376*E+1013588*MW+1048566601344<=4000146*t+6241389*n₀+3024636*LG+113582*f+449342*Ts)
  (hB0:6278625*Lc+38338*E+1665095*MW+1048583902848<=4000000*t+6775088*n₀+3406567*LG+215806*f+853750*Ts)
  (hB1:7480163*Lc+728414*E+100359*MW+1048584689280<=4000000*t+5302395*n₀+1968391*LG+215806*f+853750*Ts)
  (hB2:6071933*Lc+728414*E+1906817*MW+1048584164992<=4000000*t+7072859*n₀+3725355*LG+215806*f+853750*Ts)
  (hB3:393693*Lc+728414*E+1274872*MW+1048583378560<=4000000*t+6717445*n₀+3439292*LG+11358*f+44934*Ts):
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
theorem OR5 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BzL:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (Fov:2*E<=t+MW)
  (Dbl:f<=LG+E)
  (C1K:16*Lc+E+2097176<=8*t+12*n₀+7*LG)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hr:0<=Ts)
  (Bmi:0<=MW)
  (DeM:0+45000<=f)
  (C5z:Ts<=LG)
  (GWU:3936928*Lc+283376*E+1003588*MW+1047959475840<=4000000*t+6291243*n₀+3002490*LG+113582*f+449342*Ts)
  (K2:265681<=t+4*n₀+2*LG-2*Lc)
  (hE:0<=E)
  (ht0:0<=t)
  (hX0:3936928*Lc+279000*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+113582*f+449342*Ts)
  (hX1:3936928*Lc+271000*E+979588*MW+1053202355840<=4000250*t+6291493*n₀+3014740*LG+113582*f+449342*Ts)
  (hF0:393693*Lc+38338*E+1250056*MW+1101013489280<=4000000*t+11839362*n₀+5727531*LG+11358*f+853750*Ts)
  (hF1:393693*Lc+728414*E+700141*MW+1101014800000<=4000000*t+11839362*n₀+3071589*LG+11358*f+853750*Ts):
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
theorem ONV (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BzL:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (Fov:2*E<=t+MW)
  (Dbl:f<=LG+E)
  (C1K:16*Lc+E+2097176<=8*t+12*n₀+7*LG)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hr:0<=Ts)
  (Bmi:0<=MW)
  (DeM:0+45000<=f)
  (C5z:Ts<=LG)
  (GWU:3936928*Lc+283376*E+1003588*MW+1047959475840<=4000000*t+6291243*n₀+3002490*LG+113582*f+449342*Ts)
  (K2:265681<=t+4*n₀+2*LG-2*Lc)
  (hE:0<=E)
  (ht0:0<=t)
  (hX0:3936928*Lc+283376*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+113582*f+449342*Ts)
  (hX1:3936928*Lc+280376*E+989188*MW+1050266343040<=4000250*t+6291493*n₀+3014740*LG+113582*f+449342*Ts)
  (hB0:393693*Lc+586210*E+1659760*MW+1101014013568<=4000000*t+11839362*n₀+4862060*LG+215806*f+853750*Ts)
  (hB1:393693*Lc+38338*E+763068*MW+1101014013568<=4000000*t+6350769*n₀+2779489*LG+11358*f+44934*Ts)
  (hB2:393693*Lc+38338*E+1689698*MW+1101014800000<=4000000*t+7440737*n₀+5727531*LG+215806*f+853750*Ts):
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
theorem OUI (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BzL:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (Fov:2*E<=t+MW)
  (Dbl:f<=LG+E)
  (C1K:16*Lc+E+2097176<=8*t+12*n₀+7*LG)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hr:0<=Ts)
  (Bmi:0<=MW)
  (DeM:0+45000<=f)
  (C5z:Ts<=LG)
  (GWU:3936928*Lc+283376*E+1003588*MW+1047959475840<=4000000*t+6291243*n₀+3002490*LG+113582*f+449342*Ts)
  (K2:265681<=t+4*n₀+2*LG-2*Lc)
  (hE:0<=E)
  (ht0:0<=t)
  (hX0:3936928*Lc+274000*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+113582*f+449342*Ts)
  (hX1:3936928*Lc+344000*E+913588*MW+1049008051840<=4000250*t+6291493*n₀+2984740*LG+153582*f+489342*Ts)
  (hX2:3936928*Lc+271000*E+979588*MW+1051105203840<=4000250*t+6291493*n₀+3014740*LG+113582*f+449342*Ts)
  (hX3:3856928*Lc+194000*E+1083588*MW+1049008051840<=4000250*t+6371493*n₀+3094740*LG+113582*f+449342*Ts)
  (hB0:393693*Lc+728414*E+1782685*MW+1101015586432<=4000000*t+7271588*n₀+4827139*LG+11358*f+44934*Ts)
  (hF0:39369*Lc+72841*E+611755*MW+1101014013568<=4000000*t+13816017*n₀+1850983*LG+1136*f+85374*Ts):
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
theorem ONT (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BzL:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (Fov:2*E<=t+MW)
  (Dbl:f<=LG+E)
  (C1K:16*Lc+E+2097176<=8*t+12*n₀+7*LG)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hr:0<=Ts)
  (Bmi:0<=MW)
  (DeM:0+45000<=f)
  (C5z:Ts<=LG)
  (GWU:3936928*Lc+283376*E+1003588*MW+1047959475840<=4000000*t+6291243*n₀+3002490*LG+113582*f+449342*Ts)
  (K2:265681<=t+4*n₀+2*LG-2*Lc)
  (hE:0<=E)
  (ht0:0<=t)
  (hX0:3936928*Lc+283376*E+1003588*MW+1048483763840<=4000125*t+6226368*n₀+3014615*LG+113582*f+449342*Ts)
  (hX1:3936928*Lc+348376*E+933588*MW+1048483763840<=4000125*t+6226368*n₀+2964615*LG+153582*f+489342*Ts)
  (hX2:3936928*Lc+383376*E+954588*MW+1048483763840<=4000125*t+6226368*n₀+2925615*LG+153582*f+489342*Ts)
  (hX3:3936928*Lc+158376*E+1173588*MW+1048483763840<=4000125*t+6226368*n₀+3144615*LG+113582*f+449342*Ts)
  (hB0:4364467*Lc+38338*E+1088896*MW+1048580494976<=4000000*t+5816317*n₀+2909609*LG+215806*f+853750*Ts)
  (hB1:393693*Lc+728414*E+1906817*MW+1048580757120<=4000000*t+6939399*n₀+4130273*LG+215806*f+44934*Ts)
  (hF0:39369*Lc+1383987*E+190682*MW+1048583640704<=4000000*t+13184858*n₀+2103729*LG+21580*f+85374*Ts)
  (hF1:39369*Lc+1383987*E+190682*MW+1048583640704<=4000000*t+5059036*n₀+2103729*LG+21580*f+85374*Ts):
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
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.DPj cert 82995 (by decide) hq f ACs ALl height den red Kw ev BIY S P Az native O1 AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfOldcapcommon076
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstronghigh076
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
  PU 1048575 2708 5516 2709=![3670695,6626828040,0,6948722898628980,14114593387840115625,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 2708 5516 5517=![11276163,37904315892,0,39745504427137224,154231445650044361209,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 2708 5516 8225=![14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056]:=AI6 Bcv (by decide+kernel)
theorem ufc:
  PU 1048575 2708 5516 8225=![14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056]:=
 Bcw
private theorem Bcq:
  PU 1048575 2707 5512 2708=![3667986,6619492068,0,6941030585457066,14093762603770572513,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 2707 5512 5512=![11259816,37818118154,0,39655119659940218,153748111805605708575,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 2707 5512 5513=![11262523,37833039138,0,39670765427075447,153834351274055090823,0,0,0]:=AG9 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 2707 5512 8219=![14926447,61336499591,3307911365,64315899859418410,313492816634747611650,23814484369618108771,22711290165311,4478082721431]:=AI6 Bcs (by decide+kernel)
private theorem CCs:
  PU 1048575 2707 5512 8220=![14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280]:=AG9 Bct (by decide+kernel)
theorem ufa:
  PU 1048575 2707 5512 8220=![14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280]:=
 CCs
private abbrev cfg:BP76Core.SG:=
 ⟨1743,2708,972,866,103,5516,16348,17843013539,234017751,676293728,676407464,5939915999411919616,
  ⟨true,855,10980203914,104,141,427944,8780790636,19758897398,0,0⟩,⟨true,855,10980203914,104,141,427944,8780790636,35128482086,0,0⟩,
  14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056,
  14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280,
  3660552,52798660110,
  4985959368,11469530788833,4992193115,11486768656636,4998431312,11504024175364,4999951208,11509905159620,13297726057,38289145493579,13323480534,38385579743231,12183312525,34315292209830,12148521803,34189652055988,5666692044,13384603863696,5651588010,13339646970585,5658285360,13358759321895⟩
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
private theorem _aw:cfg.checkAW 8623480800 2708 8618237925 2707 9224500247 (-1944) (-212) 206=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-2660355549770016296288) 10094601767504542 16238914319877592 7801241870563792 (-9614764357712194) (-630411599908258) 225242379796784 783237408954228 (-2479696691427912)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-2661245660225031196028) 10094601215225966 16239188383473362 7801516395786140 (-9614062854319126) (-630136613388632) 225121784710956 783237408954228 (-2479819084248576)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-2661583945008221520810) 10094478822405302 16239452116979858 7801780129292636 (-9614034093257718) (-629872879882136) 225093837641852 783237408954228 (-2479574162941864)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-5320711095606378779546) 20189203520082636 32477828615743486 15602483729592280 (-19229528701207438) (-1260823198884326) 450484759260466 1566474816750324 (-4959393379189192)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-5322491316516408579026) 20189202415525484 32478376742935026 15603032780036976 (-19228125694421302) (-1260273225845074) 450243569088810 1566474816750324 (-4959638164830520)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-5323167886082789228590) 20188957629884156 32478904209948018 15603560247049968 (-19228068172298486) (-1259745758832082) 450187674950602 1566474816750324 (-4959148322217096)=true:=by decide+kernel
theorem Cww (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BDv:Ts<=f)
  (BzL:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (Dbl:f<=LG+E)
  (CEl:2*Lc+318674<=t+4*n₀+2*LG)
  (Sf:0<=n₀)
  (hn3:0<=Lc)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=Ts)
  (Bmi:0<=MW)
  (BNX:3936928*Lc+383376*E+1003588*MW+1048566601344<=4000146*t+6231389*n₀+3014636*LG+56791*f+224671*Ts)
  (Etx:3936928*Lc+283376*E+1003588*MW+1048566601344<=4002646*t+6253889*n₀+2947136*LG+136791*f+304671*Ts)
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
theorem OJ2 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BDv:Ts<=f)
  (BzL:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (C1K:16*Lc+E+2097176<=8*t+12*n₀+7*LG)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hf:0<=f)
  (hr:0<=Ts)
  (EzR:0+45000<=E)
  (BNX:3936928*Lc+383376*E+1003588*MW+1048566601344<=4000146*t+6231389*n₀+3014636*LG+56791*f+224671*Ts)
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
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.DPj cert 82995 (by decide) hq f ACs ALl height den red Kw ev BIY S P Az native O1 AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstronghigh076
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund076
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
  PU 1048575 2834 4536 2835=![4020030,7595176680,0,7964108589642660,16929703834432884495,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 2834 4536 4537=![8844349,25375204780,0,26607794719746004,86862172571262827440,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 2834 4536 7371=![12860127,47386354239,3795580451,49688128176573222,215248200574088261034,23693635442657172746,22596040826541,5379287900805]:=AI6 Bcv (by decide+kernel)
theorem ufc:
  PU 1048575 2834 4536 7371=![12860127,47386354239,3795580451,49688128176573222,215248200574088261034,23693635442657172746,22596040826541,5379287900805]:=
 Bcw
private theorem Bcq:
  PU 1048575 2833 4532 2834=![4017195,7587142290,0,7955683933165605,16905828357976910625,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 2833 4532 4532=![8828478,25304692362,0,26533857185933244,86532097449861488784,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 2833 4532 4533=![8831311,25317531518,0,26547319999924416,86593110922869480288,0,0,0]:=AG9 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 2833 4532 7365=![12844255,47295755566,3791561840,49593128701942448,214687370495215621652,23650654534800420340,22555050988672,5371692729792]:=AI6 Bcs (by decide+kernel)
private theorem CCs:
  PU 1048575 2833 4532 7366=![12844256,47295762931,3791564673,49593136424694490,214687427373284410982,23650676413356955326,22555071853717,5371700755681]:=AG9 Bct (by decide+kernel)
theorem ufa:
  PU 1048575 2833 4532 7366=![12844256,47295762931,3791564673,49593136424694490,214687427373284410982,23650676413356955326,22555071853717,5371700755681]:=
 CCs
private abbrev cfg:BP76Core.SG:=
 ⟨1376,2834,1436,5,133,4536,15872,17178217013,186337999,848860794,848979822,5939915999411919616,
  ⟨true,681,11104991791,99,173,427912,6995983210,18098877849,0,0⟩,⟨true,681,11104991791,99,173,427912,6995983210,32700845433,0,0⟩,
  12860127,47386354239,3795580451,49688128176573222,215248200574088261034,23693635442657172746,22596040826541,5379287900805,
  12844256,47295762931,3791564673,49593136424694490,214687427373284410982,23650676413356955326,22555071853717,5371700755681,
  4569352,64763672518,
  3109390625,6687767725375,3114232000,6699939521000,3119077584,6712125959736,3120024960,6715679251320,14890761835,44606537611130,14918554216,44714725613161,3144322945,6776860476310,3128781383,6736542805720,3802586945,8471748250550,3790623408,8438945243157,3796033358,8453151694195⟩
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
private theorem _aw:cfg.checkAW 7727997750 2834 7722754875 2833 10086788863 (-2872) (-2862) 266=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-2800000942615379370397) 10902937999359309 14640457751478266 6414029599853018 (-10001611044403282) (-1805252870928232) 282432690830402 1339879228702980 (-3408814494474051)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-2801365276292060398719) 10902937524121837 14640922240317288 6414494447265256 (-10001142521270666) (-1804787665254244) 282277758194348 1339879228702980 (-3408954782366952)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-2802010037091865657856) 10902797236228936 14641348972950680 6414921179898648 (-10000717274475134) (-1804360932620852) 282238234907272 1339879228702980 (-3408674057997364)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-5600001881932289741262) 21805875985874362 29280915485709330 12828059192150002 (-20003222077024104) (-3610505739729748) 564865381328038 2679758455827516 (-6817628984932324)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-5602730549285651797906) 21805875035399418 29281844463387374 12828988886974478 (-20002285030758872) (-3609575328381772) 564555516055930 2679758455827516 (-6817909560718126)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-5604020070885262316180) 21805594459613616 29282697928654158 12829842352241262 (-20001434537167808) (-3608721863114988) 564476469481778 2679758455827516 (-6817348111978950)=true:=by decide+kernel
theorem Cww (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BDv:Ts<=f)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (Dbl:f<=LG+E)
  (CEl:2*Lc+293680<=t+4*n₀+2*LG)
  (hG:t+4*n₀+2*LG<=2*Lc+300680)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hE:0<=E)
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
  (AFp:∀ z∈S,(2834:ℤ)*VJ f.WF f.k (Az z)+2*(133:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=186337999+1)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.Dmd cert hq f ACs ALl height den red Kw ev BIY S P Az native AFp AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund076
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund176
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
  PU 1048575 2718 5307 2719=![3697840,6700486080,0,7025958841092960,14324173587278272200,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 2718 5307 5307=![10733318,34930342202,0,36627070664763054,137216201343939960354,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 2718 5307 5308=![10736036,34944766628,0,36642195753563601,137296470190204463283,0,0,0]:=AG9 Bcv (by decide+kernel)
private theorem D0m:
  PU 1048575 2718 5307 8026=![14429798,57895956362,3348394800,60708232835795454,288420412590604273674,23405483604995366520,22321236373440,4551305169840]:=AI6 Bcw (by decide+kernel)
theorem ufc:
  PU 1048575 2718 5307 8026=![14429798,57895956362,3348394800,60708232835795454,288420412590604273674,23405483604995366520,22321236373440,4551305169840]:=
 D0m
private theorem Bcq:
  PU 1048575 2717 5303 2718=![3695121,6693095838,0,7018209621782931,14303111209193613378,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 2717 5303 5304=![10722576,34876704762,0,36570827804225154,136930403098827989079,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 2717 5303 8020=![14413620,57795012132,3344701038,60602385269011872,287733634056395186088,23363881721803231455,22281561678516,4544612074002]:=AI6 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 2717 5303 8021=![14413620,57795012132,3344701038,60602385269011872,287733634056395186088,23363881721803231455,22281561678516,4544612074002]:=AG9 Bcs (by decide+kernel)
theorem ufa:
  PU 1048575 2717 5303 8021=![14413620,57795012132,3344701038,60602385269011872,287733634056395186088,23363881721803231455,22281561678516,4544612074002]:=
 Bct
private abbrev cfg:BP76Core.SG:=
 ⟨1654,2718,1066,901,79,5307,16179,17630990789,183779999,860644836,860758992,5939915999411919616,
  ⟨true,672,10746366089,105,176,427909,6900243996,17644512933,0,0⟩,⟨true,672,10746366089,105,176,427909,6900243996,31839986071,0,0⟩,
  14429798,57895956362,3348394800,60708232835795454,288420412590604273674,23405483604995366520,22321236373440,4551305169840,
  14413620,57795012132,3344701038,60602385269011872,287733634056395186088,23363881721803231455,22281561678516,4544612074002,
  3891966,55663387559,
  4462510430,10056832065371,4468368662,10072613406794,4474231265,10088411524115,4475599950,10093639900815,13389886797,38655975012369,13415763519,38753109895241,11658173730,32507965205415,11624302580,32387102483846,4952777093,11396185332360,4938856888,11356071192313,4945063510,11373210096991⟩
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
private theorem _aw:cfg.checkAW 8414814375 2718 8409571500 2717 9355919343 (-2132) (-330) 158=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-3251267950644482860760) 12404949768399708 19199665316975768 9108458965175018 (-11656215398159542) (-975223663056184) 228697666939708 760682660472124 (-3178994243217060)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-3252243101048910564764) 12404949235095768 19199970870390568 9108764952422440 (-11655477936322172) (-974917242299594) 228610268082200 760682660472124 (-3179117997155466)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-3252631323508987536533) 12404825481157362 19200262249112176 9109056331144048 (-11655432835488152) (-974625863577986) 228588674349548 760682660472124 (-3178870352609460)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-6502535897511314062278) 24809899522385796 38399330611643026 18216917919766732 (-23312430782775420) (-1950447324979208) 457395333613660 1521365320060396 (-6357988482740358)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-6504486198320169470286) 24809898455777916 38399941718472626 18217529894261576 (-23310955859100680) (-1949834483466028) 457220535898644 1521365320060396 (-6358235990617170)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-6505262643240323413824) 24809650947901104 38400524475915842 18218112651704792 (-23310865657432640) (-1949251726022812) 457177348433340 1521365320060396 (-6357740701525158)=true:=by decide+kernel
theorem Cww (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BDv:Ts<=f)
  (BzL:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (CEl:2*Lc+293680<=t+4*n₀+2*LG)
  (hG:t+4*n₀+2*LG<=2*Lc+300680)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hr:0<=Ts)
  (EzR:0+8000<=E)
  (DIa:E<=0+45000)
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
  (AFp:∀ z∈S,(2718:ℤ)*VJ f.WF f.k (Az z)+2*(79:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=183779999+1)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.Dmd cert hq f ACs ALl height den red Kw ev BIY S P Az native AFp AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund176
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def HWo (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ):Prop:=
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=a))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x1+τ/\0<=2*x1-τ+1))/\
  ((0<=H+1))/\
  ((0<=8*a+20*ρ-8*τ+12))/\
  ((0<=xC))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
  ((0<=2*x1-xC/\0<=-2*x1+xC))
theorem LPy {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
  HWo H a i m t (a%2) (τ/2) (ρ/2) (a/2) (SB 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f7:0<=a:=OC ha
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have Mv:0<=H+1:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)+12:=OC d
 have Rc:0<=(SB 1 τ):=by unfold SB W5;split_ifs<;>omega
 have W8 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=OC OJ
 have RF:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=OC OJ
 have gC : (SB 1 τ) = 2*(τ/2):=by have gq:=s.ht; clear * - gq; unfold SB W5; split_ifs <;> omega
 unfold HWo
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f4
 .exact OC f5
 .exact OC f7
 .exact OC f9
 .exact OC MX
 .exact OC Pt
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC W8
 .exact OC MQ
 .exact OC Om
 .exact OC RF
 .exact OC gC
def HWp (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ):Prop:=
  ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=τ))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
  ((0<=H+1))/\
  ((0<=8*a+20*ρ-8*τ+8))/\
  ((0<=xC))/\
  ((0<=xC-τ+1))/\
  ((0<=-τ+1)\/(0<=τ-3)\/(0<=xC-τ))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
  ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+11))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
  ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1))/\
  ((0<=8*a+20*ρ-8*τ+3)\/(0<=-8*a-20*ρ+8*τ-5)\/(0<=τ-1)\/(0<=-τ-1)\/(0<=a-8)\/(0<=-a+6)\/(0<=H-5))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=2*x2-xC/\0<=-2*x2+xC))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))
theorem LPz {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
  HWp H a i m t (a%2) (a/2) (τ/2) (SB 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f8:0<=τ:=OC ht
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have Mv:0<=H+1:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)+8:=OC d
 have Rc:0<=(SB 1 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 1 τ)-τ+1:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=1-τ\/0<=τ-3\/0<=(SB 1 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have W8 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Ko:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=OC hp
 have Om:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=OC OJ
 have RF:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=OC OJ
 have Xt : 0<=(8*a+20*ρ-8*τ)+7\/0<= H-a-1/\0<= τ-1:=by clear * - d pos;omega
 have PA:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ\/0<=a-(8)\/0<=(6)-a\/0<=H-5:=OC first
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have gC : (SB 1 τ) = 2*(τ/2):=by have gq:=s.ht; clear * - gq; unfold SB W5; split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold HWp
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f3
 .exact OC f4
 .exact OC f5
 .exact OC f6
 .exact OC f7
 .exact OC f8
 .exact OC f9
 .exact OC MX
 .exact OC Pt
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC OO
 .exact OC W8
 .exact OC MQ
 .exact OC Ko
 .exact OC Om
 .exact OC RF
 .exact OC Xt
 .exact OC PA
 .exact OC ALO
 .exact OC gC
 .exact OC g1
 .exact OC g2
def HWq (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ):Prop:=
  ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=a))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<=xC))/\
  ((0<=xC-τ+1))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
  ((0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ-4))/\
  ((0<=-a/\0<=-xA)\/(0<=a-1/\0<=xA-1/\0<=-xA+1))/\
  ((0<=-xA+1))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=τ))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))
theorem LP0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
  HWq H a i m t (a%2) (a/2) (τ/2) (if (1:ℤ)<=a then (1:ℤ) else 0) (SB 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f7:0<=a:=OC ha
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OC d
 have Rc:0<=(SB 1 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 1 τ)-τ+1:=by unfold SB W5;split_ifs<;>omega
 have W8 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Ko:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=OC hp
 have Uw:0<=(8*a+20*ρ-8*τ)-a+0\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=OC OJ
 have Xt:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have PA:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold HWq
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f3
 .exact OC f4
 .exact OC f5
 .exact OC f7
 .exact OC f9
 .exact OC MX
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC W8
 .exact OC MQ
 .exact OC Ko
 .exact OC Uw
 .exact OC Xt
 .exact OC PA
 .exact OC ALO
 .exact OC ANa
 .exact OC g1
 .exact OC g2
def HWr (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ):Prop:=
  ((0<=i))/\
  ((0<=m))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ-16))/\
  ((0<=xC))/\
  ((0<=xC-τ+1))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=a-1/\0<=-a+1))/\
  ((0<=a-x0-2*x2/\0<=-a+x0+2*x2))/\
  ((0<=a-2*x2/\0<=-a+2*x2+1))
theorem LP1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
  HWr H a i m t (a%2) (τ/2) (a/2) (SB 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)-16:=OC d
 have Rc:0<=(SB 1 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 1 τ)-τ+1:=by unfold SB W5;split_ifs<;>omega
 have W8 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=a-1/\0<=-(a-1):=OC sim
 have g1:(a%2)=a-2*(a/2):=OB
 have g3:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold HWr
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f9
 .exact OC MX
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC W8
 .exact OC Om
 .exact OC g1
 .exact OC g3
def HWs (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ):Prop:=
  ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<=xC))/\
  ((0<=xC-τ+1))/\
  ((0<=-τ+1)\/(0<=τ-3)\/(0<=xC-τ))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ)\/(0<=-y))/\
  ((0<=τ-1)\/(0<=-x0)\/(0<=8*a+20*ρ-8*τ-1))/\
  ((0<=7*a+3*y+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ))/\
  ((0<=-τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0<=-x0)\/(0<=-ρ-2/\0<=3*a-8*τ))/\
  ((0<=8*a+20*ρ-8*τ-1)\/(0<=τ-1)\/(0<=-a))/\
  ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=τ))/\
  ((0<=2*x2-xC/\0<=-2*x2+xC))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))
theorem LP2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
  HWs H a i m t (a%2) (a/2) (τ/2) (ρ/2) (SB 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have AwT:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have ZO:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OC d
 have Rc:0<=(SB 1 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 1 τ)-τ+1:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=1-τ\/0<=τ-3\/0<=(SB 1 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have W8 : 0<= y/\0<=1-y:=by clear * - yl yh;omega
 have MQ:0<=-τ\/0<=-y:=OC yu
 have Ko : 0<= τ-1\/0<=-(a%2)\/0<=(8*a+20*ρ-8*τ)-1:=by have BZX:=s.ht;clear * - do0 BZX;omega
 have Om:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=OC OJ
 have Uw : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=by clear * - pos d;omega
 have f29 : 0<=(8*a+20*ρ-8*τ)-1\/0<= τ-1\/0<=-a:=by have BZX:=s.ht;clear * - d e0 BZX;omega
 have Qb:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=OC AwT
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have gC : (SB 1 τ) = 2*(τ/2):=by have gq:=s.ht; clear * - gq; unfold SB W5; split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 unfold HWs
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f3
 .exact OC f4
 .exact OC f5
 .exact OC f6
 .exact OC f7
 .exact OC f9
 .exact OC MX
 .exact OC Pt
 .exact OC ZO
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC OO
 .exact OC W8
 .exact OC MQ
 .exact OC Ko
 .exact OC Om
 .exact OC Uw
 .exact OC f29
 .exact OC Qb
 .exact OC ALO
 .exact OC ANa
 .exact OC gC
 .exact OC g1
 .exact OC g2
 .exact OC g4
def DnV:SK:=⟨11839362,5727531,393693,1250056,5679,38338,426875⟩
theorem OiM (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:HWo H a i m t x0 x1 x2 x3 xC y ρ τ φ):
 0<=1492232*H+2507768*a+5679*i+426875*m-1250056*x0+2115290*xC-3824*y+6269420*ρ-4199995*τ+11839362:=by
 obtain ⟨⟨_,f4_1⟩,_,_,f9,MX,⟨_,f11_1⟩,Mv,Qf,Rc,⟨_,f18_1⟩,_,_,_,⟨_,gC_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1492232*H-2507768*a-5679*i-426875*m+1250056*x0-2115290*xC+3824*y-6269420*ρ+4199995*τ-11839363:=OC lY
 linarith
theorem OiW {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3824*(y)-1692227*(τ)+2115290*(SB 1 τ)+5679*(i)+426875*(m)-1250056*((a%2))+11839362:=by
 have hL:=OiM _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LPy s dv info OA)
 linarith only[hL]
theorem OiN (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:HWp H a i m t x0 x1 x2 xC y ρ τ φ):
 0<=1492232*H+2507768*a+5679*i+426875*m-1250056*x0+2115290*xC-3824*y+6269420*ρ-4199995*τ+5727531:=by
 obtain ⟨_,⟨_,f4_1⟩,f5,_,f7,_,f9,MX,⟨_,f11_1⟩,Mv,Qf,Rc,_,_,⟨_,f18_1⟩,_,_,_,RF,Xt,_,_,⟨_,gC_1⟩,_,_⟩:=hh
 by_contra! lY
 have KG:0<=-1492232*H-2507768*a-5679*i-426875*m+1250056*x0-2115290*xC+3824*y-6269420*ρ+4199995*τ-5727532:=OC lY
 rcases Xt with Xt|⟨Xt,f25_1⟩<;>[(rcases RF with RF|RF|RF<;>linarith);linarith]
theorem OiX {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3824*(y)-1692227*(τ)+2115290*(SB 1 τ)+5679*(i)+426875*(m)-1250056*((a%2))+5727531:=by
 have hL:=OiN _ _ _ _ _ _ _ _ _ _ _ _ _ (LPz s dv info OA)
 linarith only[hL]
theorem OiO (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ) (hh:HWq H a i m t x0 x1 x2 xA xC y ρ τ φ):
 0<=1492232*H+2507768*a+5679*i+426875*m-1250056*x0-38338*xA+2115290*xC-3824*y+6269420*ρ-4199995*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,f7,f9,MX,Mv,Qf,Rc,TZ,⟨W8,f18_1⟩,MQ,Ko,Uw,Xt,PA,⟨ALO,f111_1⟩,ANa,⟨g1,_⟩,⟨_,g2_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1492232*H-2507768*a-5679*i-426875*m+1250056*x0+38338*xA-2115290*xC+3824*y-6269420*ρ+4199995*τ-1:=OC lY
 rcases Uw with Uw|Uw<;>[(rcases Ko with Ko|Ko|Ko|Ko<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO t 1<;>[(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x1 2<;>linarith)])])]);linarith]);(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>[(cases KO t 1<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>linarith);(cases KO ρ 1<;>linarith)]);(cases KO ρ 1<;>linarith)]);(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO t 1<;>[(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x1 2<;>linarith)])])]);linarith]);(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO t 1<;>[(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>linarith)])]);linarith])]);(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>[(cases KO t 1<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>linarith);(cases KO ρ 1<;>linarith)]);(cases KO ρ 1<;>linarith)])]
theorem OiY {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3824*(y)-1692227*(τ)+2115290*(SB 1 τ)+5679*(i)+426875*(m)-1250056*((a%2))-38338*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=OiO _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LP0 s dv info OA)
 linarith only[hL]
theorem OiP (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:HWr H a i m t x0 x1 x2 xC y ρ τ φ):
 0<=1492232*H+2507768*a+5679*i+426875*m-1250056*x0+2115290*xC-3824*y+6269420*ρ-4199995*τ-393693:=by
 obtain ⟨f9,MX,Mv,Qf,Rc,TZ,⟨_,f18_1⟩,_,⟨g1,_⟩,⟨_,g3_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1492232*H-2507768*a-5679*i-426875*m+1250056*x0-2115290*xC+3824*y-6269420*ρ+4199995*τ+393692:=OC lY
 linarith
theorem OiZ {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3824*(y)-1692227*(τ)+2115290*(SB 1 τ)+5679*(i)+426875*(m)-1250056*((a%2))-393693:=by
 have hL:=OiP _ _ _ _ _ _ _ _ _ _ _ _ _ (LP1 s dv info OA)
 linarith only[hL]
theorem OiQ (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:HWs H a i m t x0 x1 x2 x3 xC y ρ τ φ):
 0<=1492232*H+2507768*a+5679*i+426875*m-1250056*x0+2115290*xC-3824*y+6269420*ρ-4199995*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,OO,⟨W8,f18_1⟩,MQ,Ko,_,Uw,f29,Qb,⟨ALO,_⟩,ANa,⟨gC,gC_1⟩,⟨g1,g1_1⟩,⟨_,g2_1⟩,⟨_,g4_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1492232*H-2507768*a-5679*i-426875*m+1250056*x0-2115290*xC+3824*y-6269420*ρ+4199995*τ-1:=OC lY
 rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 1<;>[(rcases Uw with Uw|Uw|Uw|⟨Uw,f23_1⟩<;>[linarith;(cases KO H 1<;>[(cases KO t 1<;>[linarith;(cases KO x1 1<;>linarith)]);(rcases MQ with MQ|MQ<;>[linarith;(cases KO a 2<;>[(cases KO τ 1<;>linarith);(cases KO x1 1<;>linarith)])])]);(cases KO x1 1<;>linarith);linarith]);(rcases OO with OO|OO|OO<;>[linarith;(cases KO x3 1<;>[(cases KO t 1<;>[linarith;(rcases Uw with Uw|Uw|Uw|⟨Uw,f23_1⟩<;>[linarith;(rcases MQ with MQ|MQ<;>[linarith;(cases KO xC 3<;>linarith)]);linarith;linarith])]);linarith]);linarith])]);(rcases Ko with Ko|Ko|Ko<;>[linarith;(rcases MQ with MQ|MQ<;>[(cases KO t 1<;>[linarith;(rcases f29 with f29|f29|f29<;>linarith)]);linarith]);(rcases MQ with MQ|MQ<;>[(cases KO ρ 0<;>[(cases KO x3 0<;>[(cases KO a 3<;>[linarith;(cases KO ρ (-1)<;>[(cases KO a 6<;>[linarith;(cases KO x1 3<;>linarith)]);linarith])]);linarith]);linarith]);(cases KO t 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO t 2<;>linarith)])])])]);(rcases Ko with Ko|Ko|Ko<;>[linarith;(rcases MQ with MQ|MQ<;>[(cases KO t 1<;>[linarith;(rcases f29 with f29|f29|f29<;>linarith)]);linarith]);(rcases MQ with MQ|MQ<;>[(cases KO ρ 0<;>linarith);(cases KO t 1<;>linarith)])])]
theorem Oia {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3824*(y)-1692227*(τ)+2115290*(SB 1 τ)+5679*(i)+426875*(m)-1250056*((a%2))+0:=by
 have hL:=OiQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LP2 s dv info OA)
 linarith only[hL]
theorem OsN {j:ℕ} (OA:True):
 Brp ⟨313471,1492232,0,-3824,-1692227,2115290,0⟩ DnV 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=OiW s div info OA
  norm_num [DnV,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=OiX s div info OA
  norm_num [DnV,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=OiY s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [DnV,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=OiZ s div info OA
  norm_num [DnV,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Oia s div info OA
  norm_num [DnV,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem OsP {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:DnV.total
  ((⟨313471,1492232,0,-3824,-1692227,2115290,0⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs DnV
   4199995 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[DnV,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
def DnW:SK:=⟨11839362,3071589,393693,700141,5679,728414,426875⟩
theorem OiR (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:HWo H a i m t x0 x1 x2 x3 xC y ρ τ φ):
 0<=1899995*H+2100005*a+5679*i+426875*m-700141*x0+3185706*xC-271428*y+5328440*ρ-4200002*τ+11839362:=by
 obtain ⟨⟨_,f4_1⟩,f5,f7,f9,MX,⟨_,f11_1⟩,Mv,Qf,Rc,⟨_,f18_1⟩,MQ,Om,RF,⟨_,gC_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1899995*H-2100005*a-5679*i-426875*m+700141*x0-3185706*xC+271428*y-5328440*ρ+4200002*τ-11839363:=OC lY
 rcases RF with RF|RF|RF<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(rcases Om with Om|Om<;>linarith);linarith]);linarith;linarith]
theorem Oib {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-271428*(y)-2068626*(τ)+3185706*(SB 1 τ)+5679*(i)+426875*(m)-700141*((a%2))+11839362:=by
 have hL:=OiR _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LPy s dv info OA)
 linarith only[hL]
theorem OiS (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:HWp H a i m t x0 x1 x2 xC y ρ τ φ):
 0<=1899995*H+2100005*a+5679*i+426875*m-700141*x0+3185706*xC-271428*y+5328440*ρ-4200002*τ+3071589:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨_,f11_1⟩,Mv,Qf,Rc,TZ,OO,⟨W8,f18_1⟩,MQ,Ko,Om,RF,Xt,PA,⟨ALO,f111_1⟩,⟨_,gC_1⟩,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1899995*H-2100005*a-5679*i-426875*m+700141*x0-3185706*xC+271428*y-5328440*ρ+4200002*τ-3071590:=OC lY
 rcases Xt with Xt|⟨Xt,f25_1⟩<;>[(rcases RF with RF|RF|RF<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(rcases Om with Om|Om<;>[linarith;(cases KO x1 2<;>[(cases KO ρ (-1)<;>[linarith;(cases KO a 2<;>[(cases KO ρ 0<;>linarith);(cases KO x1 1<;>linarith)])]);(cases KO ρ (-2)<;>[(rcases PA with PA|PA|PA|PA|PA|PA|PA<;>[(cases KO x1 4<;>[linarith;(cases KO ρ (-3)<;>[(cases KO x1 5<;>linarith);linarith])]);linarith;linarith;linarith;(cases KO x1 4<;>[linarith;(cases KO ρ (-3)<;>[(cases KO x1 5<;>linarith);linarith])]);linarith;linarith]);(cases KO t 2<;>linarith)])])]);linarith]);(cases KO t 1<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[linarith;(cases KO ρ 1<;>linarith)]);(cases KO x1 1<;>[linarith;(rcases Ko with Ko|Ko|Ko|Ko<;>[linarith;(cases KO ρ 0<;>linarith);(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[linarith;(cases KO t 2<;>[(cases KO ρ 0<;>linarith);(cases KO x1 2<;>[linarith;(cases KO t 3<;>linarith)])])]);linarith])])]);(cases KO x0 1<;>[(cases KO a 1<;>[(cases KO ρ 1<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO t 0<;>linarith);linarith]);(cases KO xC 3<;>linarith)]);(cases KO x1 1<;>[linarith;(cases KO ρ 0<;>[linarith;(rcases OO with OO|OO|OO<;>linarith)])])]);(cases KO t 1<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);(cases KO ρ 0<;>[linarith;(rcases OO with OO|OO|OO<;>linarith)])])])]);linarith]
theorem Oic {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-271428*(y)-2068626*(τ)+3185706*(SB 1 τ)+5679*(i)+426875*(m)-700141*((a%2))+3071589:=by
 have hL:=OiS _ _ _ _ _ _ _ _ _ _ _ _ _ (LPz s dv info OA)
 linarith only[hL]
theorem OiT (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ) (hh:HWq H a i m t x0 x1 x2 xA xC y ρ τ φ):
 0<=1899995*H+2100005*a+5679*i+426875*m-700141*x0-728414*xA+3185706*xC-271428*y+5328440*ρ-4200002*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,f7,f9,MX,Mv,Qf,Rc,TZ,⟨W8,f18_1⟩,MQ,Ko,Uw,Xt,PA,⟨ALO,f111_1⟩,ANa,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1899995*H-2100005*a-5679*i-426875*m+700141*x0+728414*xA-3185706*xC+271428*y-5328440*ρ+4200002*τ-1:=OC lY
 rcases Uw with Uw|Uw<;>[(rcases Ko with Ko|Ko|Ko|Ko<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO t 1<;>[(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[(cases KO ρ 0<;>linarith);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[linarith;(cases KO x1 3<;>linarith)])])])])]);linarith]);(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>[(cases KO t 1<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>linarith);(cases KO ρ 1<;>linarith)]);(cases KO ρ 1<;>linarith)]);(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO t 1<;>[(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[(cases KO ρ 0<;>linarith);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[linarith;(cases KO x1 3<;>linarith)])])])])]);(cases KO ρ 1<;>linarith)]);(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO t 1<;>[(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO x0 1<;>[(cases KO ρ 0<;>linarith);(cases KO t 2<;>linarith)])])]);linarith])]);(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>[(cases KO t 1<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>linarith);(cases KO ρ 1<;>linarith)]);(cases KO ρ 1<;>linarith)])]
theorem Oid {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-271428*(y)-2068626*(τ)+3185706*(SB 1 τ)+5679*(i)+426875*(m)-700141*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=OiT _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LP0 s dv info OA)
 linarith only[hL]
theorem OiU (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:HWr H a i m t x0 x1 x2 xC y ρ τ φ):
 0<=1899995*H+2100005*a+5679*i+426875*m-700141*x0+3185706*xC-271428*y+5328440*ρ-4200002*τ-393693:=by
 obtain ⟨f9,MX,Mv,Qf,Rc,TZ,⟨_,f18_1⟩,⟨_,f21_1⟩,⟨g1,_⟩,⟨_,g3_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1899995*H-2100005*a-5679*i-426875*m+700141*x0-3185706*xC+271428*y-5328440*ρ+4200002*τ+393692:=OC lY
 linarith
theorem Oie {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-271428*(y)-2068626*(τ)+3185706*(SB 1 τ)+5679*(i)+426875*(m)-700141*((a%2))-393693:=by
 have hL:=OiU _ _ _ _ _ _ _ _ _ _ _ _ _ (LP1 s dv info OA)
 linarith only[hL]
theorem OiV (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:HWs H a i m t x0 x1 x2 x3 xC y ρ τ φ):
 0<=1899995*H+2100005*a+5679*i+426875*m-700141*x0+3185706*xC-271428*y+5328440*ρ-4200002*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,_,OO,⟨W8,f18_1⟩,MQ,Ko,Om,Uw,f29,Qb,⟨ALO,f111_1⟩,ANa,⟨gC,gC_1⟩,⟨_,g1_1⟩,⟨g2,g2_1⟩,_⟩:=hh
 by_contra! lY
 have KG:0<=-1899995*H-2100005*a-5679*i-426875*m+700141*x0-3185706*xC+271428*y-5328440*ρ+4200002*τ-1:=OC lY
 rcases Om with Om|Om<;>[(rcases MQ with MQ|MQ<;>[(rcases Ko with Ko|Ko|Ko<;>[linarith;(rcases f29 with f29|f29|f29<;>[(cases KO t 3<;>[(cases KO x1 2<;>[(cases KO t 2<;>[(cases KO x1 1<;>[(cases KO t 1<;>linarith);linarith]);linarith]);linarith]);linarith]);linarith;(cases KO t 1<;>linarith)]);(cases KO x1 2<;>[(cases KO x3 0<;>[(cases KO ρ (-1)<;>[linarith;(cases KO a 3<;>linarith)]);(cases KO t 1<;>linarith)]);(cases KO ρ (-1)<;>[(cases KO a 6<;>[linarith;(cases KO x1 3<;>[linarith;(cases KO ρ (-2)<;>linarith)])]);linarith])])]);(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 1<;>[(cases KO H 1<;>[(cases KO t 1<;>[linarith;(cases KO x1 1<;>linarith)]);(cases KO a 2<;>[(cases KO τ 1<;>linarith);linarith])]);(rcases OO with OO|OO|OO<;>linarith)]);(cases KO t 1<;>[linarith;(cases KO x1 1<;>linarith)]);linarith])]);(rcases MQ with MQ|MQ<;>[(cases KO t 1<;>linarith);(cases KO ρ 1<;>[(rcases Uw with Uw|Uw|Uw|⟨Uw,f23_1⟩<;>[linarith;(cases KO H 1<;>[(cases KO t 1<;>[linarith;(cases KO x1 1<;>linarith)]);(cases KO a 2<;>[(cases KO τ 1<;>linarith);linarith])]);(cases KO x1 1<;>linarith);linarith]);(rcases OO with OO|OO|OO<;>linarith)])])]
theorem Oif {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-271428*(y)-2068626*(τ)+3185706*(SB 1 τ)+5679*(i)+426875*(m)-700141*((a%2))+0:=by
 have hL:=OiV _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LP2 s dv info OA)
 linarith only[hL]
theorem OsO {j:ℕ} (OA:True):
 Brp ⟨266422,1899995,-31371,-271428,-2068626,3185706,0⟩ DnW 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=Oib s div info OA
  norm_num [DnW,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Oic s div info OA
  norm_num [DnW,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Oid s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [DnW,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=Oie s div info OA
  norm_num [DnW,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Oif s div info OA
  norm_num [DnW,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem OsQ {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:DnW.total
  ((⟨266422,1899995,-31371,-271428,-2068626,3185706,0⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs DnW
   4200000 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[DnW,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def Cpy:SK:=⟨5419336,3014291,7480163,100359,107903,38338,426875⟩
theorem Obm (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:GUH H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=1362072*H+2637928*a+107903*i+426875*m-100359*x0+1414217*xC+152961*y+6594820*ρ-4199996*τ+1371561*φ+5419336:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,RF,Uw,⟨Xt,f25_1⟩,Vu,Z9,ZC,f40,⟨_,f111_1⟩,ANa,ADO,_,⟨g1,g1_1⟩,⟨g3,_⟩,⟨g6,g6_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1362072*H-2637928*a-107903*i-426875*m+100359*x0-1414217*xC-152961*y-6594820*ρ+4199996*τ-1371561*φ-5419337:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x2 0<;>[(cases KO x3 0<;>[linarith;(rcases RF with RF|RF<;>[linarith;(cases KO a 3<;>[(cases KO x5 1<;>[linarith;(cases KO t 1<;>linarith)]);(cases KO x2 (-1)<;>[linarith;(cases KO ρ (-1)<;>[(cases KO x3 1<;>linarith);linarith])])])])]);linarith]);(rcases Uw with Uw|Uw|Uw<;>[linarith;(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40<;>linarith)]);(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x1 1<;>linarith);(rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x1 1<;>[linarith;(cases KO x3 (-1)<;>[linarith;(cases KO t 1<;>[linarith;(cases KO x5 1<;>linarith)])])]);(cases KO x3 (-1)<;>[(cases KO ρ 1<;>[linarith;(rcases ADO with ADO|ADO|ADO<;>linarith)]);(cases KO τ 2<;>[(cases KO x1 1<;>linarith);(cases KO t 1<;>[linarith;(cases KO φ 1<;>linarith)])])])])])])]
theorem Ob6 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=329741*((8*a+20*ρ-8*τ))+1362072*(H)+152961*(y)-1562068*(τ)+1414217*(SB 2 τ)+1371561*(φ)+107903*(i)+426875*(m)-100359*((a%2))+5419336:=by
 have hL:=Obm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id2 s dv info OA)
 linarith only[hL]
theorem Obn (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:GUI H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=1362072*H+2637928*a+107903*i+426875*m-100359*x0+1414217*xC+152961*y+6594820*ρ-4199996*τ+1371561*φ+3014291:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,OO,⟨MQ,f19_1⟩,Ko,Om,Uw,VQ,PA,Vu,⟨Rm,f31_1⟩,⟨yQ,f32_1⟩,XJ,Zc,⟨Xc,f35_1⟩,⟨kG,f38_1⟩,XW,f44,Sc,f46,⟨ALO,_⟩,_,_,_,⟨g1,g1_1⟩,⟨g2,g2_1⟩,_,⟨g4,g4_1⟩,⟨_,g6_1⟩,⟨g7,_⟩,⟨g8,_⟩,_⟩:=hh
 by_contra! lY
 have KG:0<=-1362072*H-2637928*a-107903*i-426875*m+100359*x0-1414217*xC-152961*y-6594820*ρ+4199996*τ-1371561*φ-3014292:=OC lY
 rcases PA with PA|⟨PA,f26_1⟩<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x3 0<;>[(cases KO a 2<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x5 1<;>[(cases KO ρ (-1)<;>[linarith;(cases KO t 1<;>linarith)]);(rcases VQ with VQ|VQ<;>[(cases KO x7 2<;>[linarith;(cases KO x3 (-1)<;>[(rcases Vu with Vu|Vu|Vu|Vu|Vu|Vu|Vu<;>[(cases KO x4 2<;>[linarith;(cases KO a 9<;>[(cases KO x1 4<;>[linarith;(cases KO t 4<;>linarith)]);(cases KO x5 2<;>[linarith;(cases KO x7 4<;>[linarith;(cases KO x3 (-2)<;>[linarith;(cases KO ρ (-3)<;>[(cases KO x1 5<;>linarith);linarith])])])])])]);linarith;linarith;linarith;(cases KO x1 4<;>[linarith;(cases KO t 4<;>[linarith;(cases KO x7 4<;>[linarith;(cases KO x3 (-2)<;>[linarith;(cases KO ρ (-3)<;>[(cases KO x1 5<;>linarith);linarith])])])])]);linarith;linarith]);(cases KO x1 2<;>[linarith;(cases KO x4 1<;>linarith)])])]);linarith])])])]);linarith]);(rcases Uw with Uw|Uw|Uw<;>[linarith;(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Om with Om|Om|Om|Om<;>[linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x7 1<;>[linarith;(cases KO ρ 0<;>linarith)]);linarith;linarith;linarith;linarith;(cases KO x6 1<;>[(cases KO x2 1<;>linarith);(cases KO ρ 0<;>linarith)]);(cases KO x4 0<;>[linarith;(cases KO x6 1<;>[linarith;(cases KO ρ 0<;>linarith)])])]);(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith)]);linarith]);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x6 0<;>[linarith;(cases KO x5 1<;>[(cases KO x7 1<;>[(cases KO x4 0<;>linarith);linarith]);(rcases OO with OO|OO|OO<;>[(rcases Om with Om|Om|Om|Om<;>linarith);linarith;linarith])])]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO x7 1<;>[linarith;(cases KO x6 1<;>linarith)]);linarith;linarith]);(cases KO x4 0<;>[linarith;(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO x7 1<;>[linarith;(cases KO x6 1<;>linarith)]);linarith;linarith])]);(cases KO x3 1<;>[(cases KO ρ 1<;>[(cases KO x5 1<;>[(cases KO x1 1<;>[linarith;(cases KO x7 1<;>linarith)]);(rcases Om with Om|Om|Om|Om<;>linarith)]);(cases KO x4 (-1)<;>linarith)]);linarith])])])]);(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith);linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x4 0<;>linarith)]);(cases KO x2 1<;>[linarith;(cases KO x4 0<;>linarith)])]);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x4 0<;>[linarith;(cases KO x2 1<;>linarith)]);(cases KO x4 0<;>[linarith;(cases KO x2 1<;>linarith)])]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x4 0<;>[(cases KO x0 1<;>[(cases KO τ 2<;>[linarith;(cases KO φ 2<;>[(cases KO x1 1<;>[linarith;(cases KO x5 1<;>[(cases KO x6 0<;>linarith);linarith])]);(cases KO x4 (-1)<;>[linarith;(cases KO x1 1<;>linarith)])])]);(cases KO t 1<;>[linarith;(cases KO x5 1<;>[(cases KO x6 0<;>linarith);linarith])])]);(cases KO x2 1<;>linarith)]);(cases KO ρ 1<;>[(cases KO x6 0<;>[linarith;(cases KO x4 0<;>[linarith;(cases KO x2 1<;>linarith)])]);(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>linarith);(cases KO x2 3<;>linarith);linarith])])])])])])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x5 1<;>[(cases KO ρ 1<;>linarith);linarith])])])])])]
theorem Ob7 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=329741*((8*a+20*ρ-8*τ))+1362072*(H)+152961*(y)-1562068*(τ)+1414217*(SB 2 τ)+1371561*(φ)+107903*(i)+426875*(m)-100359*((a%2))+3014291:=by
 have hL:=Obn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id3 s dv info OA)
 linarith only[hL]
theorem Obo (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ) (hh:GUJ H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ):
 0<=1362072*H+2637928*a+107903*i+426875*m-100359*x0-38338*xA+1414217*xC+152961*y+6594820*ρ-4199996*τ+1371561*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,Om,RF,PA,Vu,⟨Xc,f35_1⟩,ZC,kG,Oy,Sp,f50,⟨_,f111_1⟩,_,⟨_,g2_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1362072*H-2637928*a-107903*i-426875*m+100359*x0+38338*xA-1414217*xC-152961*y-6594820*ρ+4199996*τ-1371561*φ-1:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO x3 0<;>linarith);(cases KO t 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO ρ 0<;>[(cases KO x3 1<;>linarith);linarith])])])])]);(rcases Om with Om|Om|Om|Om<;>[linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases Oy with Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>[(cases KO t 1<;>[linarith;(cases KO ρ 1<;>linarith)]);linarith]);(cases KO t 1<;>[linarith;(cases KO φ 1<;>[(cases KO x3 0<;>linarith);(cases KO x3 (-1)<;>[linarith;(cases KO ρ 1<;>linarith)])])])])]);(rcases Oy with Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);linarith]);(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>linarith);(cases KO x3 0<;>linarith)])])]);linarith;linarith])]
theorem Ob8 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=329741*((8*a+20*ρ-8*τ))+1362072*(H)+152961*(y)-1562068*(τ)+1414217*(SB 2 τ)+1371561*(φ)+107903*(i)+426875*(m)-100359*((a%2))-38338*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=Obo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id4 s dv info OA)
 linarith only[hL]
theorem Obp (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:GUK H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ):
 0<=1362072*H+2637928*a+107903*i+426875*m-100359*x0+1414217*xC+152961*y+6594820*ρ-4199996*τ+1371561*φ-7480163:=by
 obtain ⟨⟨_,f4_1⟩,⟨f6,_⟩,f9,MX,⟨Pt,f11_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,⟨RF,f22_1⟩,PA,Vu,WH,kG,⟨_,f111_1⟩,ANa,COf,ADO,⟨g1,_⟩,⟨_,g3_1⟩,⟨_,g5_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1362072*H-2637928*a-107903*i-426875*m+100359*x0-1414217*xC-152961*y-6594820*ρ+4199996*τ-1371561*φ+7480162:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO t 1<;>[linarith;(cases KO ρ 1<;>linarith)]);(rcases WH with WH|WH|WH|WH|WH|WH|WH|WH<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases kG with kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x1 1<;>linarith);(cases KO x1 1<;>[linarith;(cases KO x2 0<;>linarith)]);(cases KO x1 1<;>linarith);(cases KO x1 1<;>linarith);(cases KO x1 1<;>linarith);(cases KO x1 1<;>[linarith;(cases KO x2 0<;>linarith)]);(cases KO x2 0<;>[linarith;(cases KO x1 1<;>linarith)])]);(rcases kG with kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO τ 2<;>[(cases KO x1 1<;>linarith);(cases KO x2 0<;>[(cases KO ρ 2<;>[linarith;(rcases ADO with ADO|ADO|ADO<;>[(cases KO x1 2<;>linarith);linarith;linarith])]);linarith])]);(cases KO τ 2<;>[(cases KO x1 1<;>linarith);(cases KO φ 1<;>[(cases KO ρ 2<;>[linarith;(cases KO x2 0<;>linarith)]);(cases KO x2 0<;>[(cases KO ρ 2<;>[linarith;(rcases ADO with ADO|ADO|ADO<;>[(cases KO x1 2<;>linarith);linarith;linarith])]);linarith])])]);(cases KO x1 1<;>[linarith;(cases KO x2 0<;>linarith)]);(cases KO x1 1<;>[linarith;(cases KO x2 0<;>linarith)]);(cases KO x1 1<;>[linarith;(cases KO x2 0<;>linarith)]);(cases KO x2 0<;>[(cases KO ρ 2<;>[linarith;(rcases ADO with ADO|ADO|ADO<;>[(cases KO x1 2<;>linarith);linarith;linarith])]);(cases KO τ 2<;>[(cases KO x1 1<;>linarith);linarith])]);(cases KO x2 0<;>[(cases KO ρ 2<;>[linarith;(rcases ADO with ADO|ADO|ADO<;>[(cases KO x1 2<;>linarith);(cases KO x1 3<;>[linarith;(cases KO x2 (-3)<;>[(cases KO xC 5<;>[linarith;(cases KO x1 4<;>linarith)]);linarith])]);(cases KO φ 2<;>[linarith;(cases KO x2 (-2)<;>linarith)])])]);(cases KO τ 2<;>[(cases KO x1 1<;>linarith);linarith])])])])]
theorem Ob9 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=329741*((8*a+20*ρ-8*τ))+1362072*(H)+152961*(y)-1562068*(τ)+1414217*(SB 2 τ)+1371561*(φ)+107903*(i)+426875*(m)-100359*((a%2))-7480163:=by
 have hL:=Obp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id5 s dv info OA)
 linarith only[hL]
theorem Obq (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:GUL H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=1362072*H+2637928*a+107903*i+426875*m-100359*x0+1414217*xC+152961*y+6594820*ρ-4199996*τ+1371561*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,Qb,Rm,⟨XJ,f33_1⟩,Xc,WH,Sc,ZE,⟨ALO,_⟩,_,_,⟨gdv,_⟩,_,_,⟨g2,g2_1⟩,_,_⟩:=hh
 by_contra! lY
 have KG:0<=-1362072*H-2637928*a-107903*i-426875*m+100359*x0-1414217*xC-152961*y-6594820*ρ+4199996*τ-1371561*φ-1:=OC lY
 rcases Rm with Rm|Rm|Rm<;>[(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)]);linarith;(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)]);linarith;linarith;linarith;(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)]);(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;(cases KO τ 1<;>linarith);linarith;linarith;linarith;linarith;(cases KO x4 0<;>[(cases KO ρ 1<;>[linarith;(rcases Ko with Ko|Ko<;>linarith)]);linarith]);(cases KO x3 1<;>[(cases KO x4 (-1)<;>[(cases KO xC 1<;>[linarith;(cases KO τ 3<;>[linarith;(cases KO x2 2<;>linarith)])]);(cases KO ρ 1<;>[(cases KO x2 1<;>linarith);(rcases Ko with Ko|Ko<;>linarith)])]);linarith])])]);(rcases Qb with Qb|Qb|Qb<;>[(rcases Ko with Ko|Ko<;>[(cases KO t 1<;>[(cases KO x4 0<;>linarith);(cases KO x1 1<;>[(cases KO ρ 0<;>linarith);(cases KO x3 0<;>[(cases KO y 1<;>[(cases KO x4 1<;>linarith);(cases KO ρ (-1)<;>[(cases KO x4 2<;>[linarith;(cases KO a 7<;>linarith)]);(cases KO x0 1<;>[(cases KO a 3<;>linarith);linarith])])]);linarith])])]);(cases KO t 1<;>[(cases KO x4 0<;>linarith);(cases KO x1 1<;>[linarith;(cases KO x3 0<;>[(cases KO x4 1<;>linarith);linarith])])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)]);(cases KO x4 0<;>linarith)])]);(rcases Ko with Ko|Ko<;>[(rcases Qb with Qb|Qb|Qb<;>[(cases KO y 1<;>[(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)]);(cases KO x1 1<;>[(cases KO ρ 0<;>[linarith;(cases KO t 1<;>linarith)]);(cases KO t 2<;>linarith)])]);linarith;(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)])]);(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)])])]
theorem OcA {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=329741*((8*a+20*ρ-8*τ))+1362072*(H)+152961*(y)-1562068*(τ)+1414217*(SB 2 τ)+1371561*(φ)+107903*(i)+426875*(m)-100359*((a%2))+0:=by
 have hL:=Obq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id6 s dv info OA)
 linarith only[hL]
theorem Olv {j:ℕ} (OA:j=0):
 Brp ⟨329741,1362072,0,152961,-1562068,1414217,1371561⟩ Cpy 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=Ob6 s div info OA
  norm_num [Cpy,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Ob7 s div info OA
  norm_num [Cpy,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Ob8 s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [Cpy,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=Ob9 s div info OA
  norm_num [Cpy,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=OcA s div info OA
  norm_num [Cpy,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem Olz {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:Cpy.total
  ((⟨329741,1362072,0,152961,-1562068,1414217,1371561⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs Cpy
   4199997 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[Cpy,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
