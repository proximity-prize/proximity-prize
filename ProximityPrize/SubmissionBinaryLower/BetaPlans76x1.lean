import ProximityPrize.SubmissionBinaryLower.BetaPlans76x0
import ProximityPrize.SubmissionBinaryLower.BetaLocal9bStep63
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x5
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfOldcapcommon076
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
  affineMoments 1048575 2576 5774 2577 = ![3321753,5704557152,0,5981653163379824,11558049324940664924,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2576 5774 5775 = ![11561400,40109204000,0,42057495121415600,169556221502031158900,0,0,0]:=by
 apply udB 1048575 2576 5774 2577 1599 0 2576 0 2577 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2576 5774 8351 = ![14879288,62117308944,2850619632,65134638065150312,323913330779723902056,21109685920568516068,20131789740944,3672311985776]:=by
 apply udB 1048575 2576 5774 5775 1288 1 2575 2 2575 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2576 5774 8351 = ![14879288,62117308944,2850619632,65134638065150312,323913330779723902056,21109685920568516068,20131789740944,3672311985776]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2575 5770 2576 = ![3319176,5697918800,0,5974692356750600,11540118287063783900,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2575 5770 5770 = ![11545323,40021517956,0,41965549752645175,169045021797956007200,0,0,0]:=by
 apply udB 1048575 2575 5770 2576 1597 0 2575 0 2576 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2575 5770 5771 = ![11547898,40036375706,0,41981129214537400,169134915293074145450,0,0,0]:=by
 rw[show (5771:ℕ)=5770+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2575 5770 8345 = ![14863210,62013025115,2847299169,65025288677293975,323171373594354407300,21071658201174824100,20095523638905,3666607433775]:=by
 apply udB 1048575 2575 5770 5771 1287 1 2575 2 2573 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 2575 5770 8346 = ![14863211,62013033460,2847301744,65025297427649775,323171446616073558300,21071680733341009100,20095545127280,3666614064400]:=by
 rw[show (8346:ℕ)=8345+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2575 5770 8346 = ![14863211,62013033460,2847301744,65025297427649775,323171446616073558300,21071680733341009100,20095545127280,3666614064400]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1820,2576,952,268,239,5774,16078,17356902135,236106879,679022707,679130899,5939915999411919616,⟨true,842,11571210923,96,142,427943,8645440602,19376183407,0,0⟩,⟨true,842,11571210923,96,142,427943,8645440602,34849913678,0,0⟩,14879288,62117308944,2850619632,65134638065150312,323913330779723902056,21109685920568516068,20131789740944,3672311985776,14863211,62013033460,2847301744,65025297427649775,323171446616073558300,21071680733341009100,20095545127280,3666614064400,3577616,50656558316,5260793565,12008363451135,5267132780,12025921039405,5273476390,12043496277995,5275133500,12049774515415,13427348885,38332644918010,13453130362,38428807634448,7137411096,17433606040014,7112571620,17356922621185,6920072510,16783418551025,6903110984,16730856451078,6910529045,16752940965355⟩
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
private theorem _aw : cfg.checkAW 8755601250 2576 8750358375 2575 9368019807 (-1904) (-1368) 478 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2679483361667672825770) 10092395695445873 16835202748364722 8220327480886242 (-8796073399800384) (-388579212333508) 381941972095706 1827345170407120 (-2252899286495760) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2680254338085220689748) 10092395145507066 16835441030913208 8220566232861868 (-8795676443098366) (-388339991255972) 381618724560812 1827345170407120 (-2253004636660288) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2680550519189627184524) 10092289795342538 16835674769487032 8220799971435692 (-8795508504879358) (-388106252682148) 381560044393644 1827345170407120 (-2252793813569376) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5358966719389329043150) 20184791376028535 33670405471936086 16440654949666346 (-17592146786646666) (-777158424094724) 763883943628806 3654690338123100 (-4505798569673632) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5360508672224424771106) 20184790276150921 33670882037033058 16441132453617598 (-17591352873242630) (-776679981939652) 763237448559018 3654690338123100 (-4506009270002688) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5361101034433237760658) 20184579575821865 33671349514180706 16441599930765246 (-17591016996804614) (-776212504792004) 763120088224682 3654690338123100 (-4505587623820864) = true := by decide +kernel
theorem paidCell76Four (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hSites:2*E≤t+tau)
  (hMark:f≤n₁+E)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hr:0≤r₄)
  (htau0:0≤tau)
  (hCap:0+45000≤f)
  (hFourthCount:r₄≤n₁)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840≤4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄)
  (hGeoLo:265681≤t+4*n₀+2*n₁-2*n₃)
  (hE:0≤E)
  (ht0:0≤t)
  (hB2:7480163*n₃+728414*E+100359*tau+1048584689280≤4000000*t+5302395*n₀+1968391*n₁+215806*f+853750*r₄)
  (hB3:6071933*n₃+728414*E+1906817*tau+1048584164992≤4000000*t+7072859*n₀+3725355*n₁+215806*f+853750*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
theorem paidCell76One (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hSites:2*E≤t+tau)
  (hMark:f≤n₁+E)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hr:0≤r₄)
  (htau0:0≤tau)
  (hCap:0+45000≤f)
  (hFourthCount:r₄≤n₁)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840≤4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄)
  (hGeoLo:265681≤t+4*n₀+2*n₁-2*n₃)
  (hE:0≤E)
  (ht0:0≤t)
  (new1hX1:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*(n₁+E)+449342*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1]
theorem paidCell76Zero (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hSites:2*E≤t+tau)
  (hMark:f≤n₁+E)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hr:0≤r₄)
  (htau0:0≤tau)
  (hCap:0+45000≤f)
  (hFourthCount:r₄≤n₁)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840≤4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄)
  (hGeoLo:265681≤t+4*n₀+2*n₁-2*n₃)
  (hE:0≤E)
  (ht0:0≤t)
  (hB0:393693*n₃+38338*E+763068*tau+1101014013568≤4000000*t+6350769*n₀+2779489*n₁+11358*f+44934*r₄)
  (hB1:393693*n₃+38338*E+1689698*tau+1101014800000≤4000000*t+7440737*n₀+5727531*n₁+215806*f+853750*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
theorem paidCell76J1 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hSites:2*E≤t+tau)
  (hMark:f≤n₁+E)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hr:0≤r₄)
  (htau0:0≤tau)
  (hCap:0+45000≤f)
  (hFourthCount:r₄≤n₁)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840≤4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄)
  (hGeoLo:265681≤t+4*n₀+2*n₁-2*n₃)
  (hE:0≤E)
  (ht0:0≤t)
  (hB0:393693*n₃+728414*E+1782685*tau+1101015586432≤4000000*t+7271588*n₀+4827139*n₁+11358*f+44934*r₄)
  (new1hX2:3936928*n₃+271000*E+979588*tau+1051105203840≤4000250*t+6291493*n₀+3014740*n₁+56791*(n₁+E)+449342*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,new1hX2])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,new1hX2])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,new1hX2]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,new1hX2]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,new1hX2]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,new1hX2]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,new1hX2]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,new1hX2]
theorem paidCell76Deep (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hSites:2*E≤t+tau)
  (hMark:f≤n₁+E)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hr:0≤r₄)
  (htau0:0≤tau)
  (hCap:0+45000≤f)
  (hFourthCount:r₄≤n₁)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840≤4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄)
  (hGeoLo:265681≤t+4*n₀+2*n₁-2*n₃)
  (hE:0≤E)
  (ht0:0≤t)
  (hB0:7092643*n₃+728414*E+1038170*tau+1048580232832≤4000000*t+6220307*n₀+3110141*n₁+215806*f+853750*r₄)
  (hB3:393693*n₃+728414*E+314632*tau+1048580494976≤4000000*t+5093669*n₀+2177929*n₁+11358*f+853750*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 83001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfOldcapcommon076


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstronghigh076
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
  affineMoments 1048575 2708 5516 2709 = ![3670695,6626828040,0,6948722898628980,14114593387840115625,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2708 5516 5517 = ![11276163,37904315892,0,39745504427137224,154231445650044361209,0,0,0]:=by
 apply udB 1048575 2708 5516 2709 1404 0 2708 0 2709 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2708 5516 8225 = ![14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056]:=by
 apply udB 1048575 2708 5516 5517 1354 1 2707 2 2707 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2708 5516 8225 = ![14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2707 5512 2708 = ![3667986,6619492068,0,6941030585457066,14093762603770572513,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2707 5512 5512 = ![11259816,37818118154,0,39655119659940218,153748111805605708575,0,0,0]:=by
 apply udB 1048575 2707 5512 2708 1402 0 2707 0 2708 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2707 5512 5513 = ![11262523,37833039138,0,39670765427075447,153834351274055090823,0,0,0]:=by
 rw[show (5513:ℕ)=5512+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2707 5512 8219 = ![14926447,61336499591,3307911365,64315899859418410,313492816634747611650,23814484369618108771,22711290165311,4478082721431]:=by
 apply udB 1048575 2707 5512 5513 1353 1 2707 2 2705 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 2707 5512 8220 = ![14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280]:=by
 rw[show (8220:ℕ)=8219+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2707 5512 8220 = ![14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1743,2708,972,866,103,5516,16348,17842854207,234689854,683104545,683218281,5939915999411919616,
  ⟨true,830,10875630544,105,145,427940,8522157259,18633903025,0,0⟩,⟨true,830,10875630544,105,145,427940,8522157259,33388703842,0,0⟩,
  14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056,
  14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280,
  3660552,52798660110,
  4985959368,11469530788833,4992193115,11486768656636,4998431312,11504024175364,4999951208,11509905159620,13297726057,38289145493579,13323480534,38385579743231,12183312525,34315292209830,12148521803,34189652055988,5666692044,13384603863696,5651588010,13339646970585,5658285360,13358759321895⟩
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
private theorem _aw : cfg.checkAW 8623480800 2708 8618237925 2707 9224500247 (-1944) (-212) 206 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2687146946031915841798) 10196263073292558 16402453600814858 7879806715147160 (-9711593402460344) (-636760575407488) 227511076561118 791125234068072 (-2504669450986256) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2688037056486930741538) 10196262521013982 16402727664410628 7880081240369508 (-9710891899067276) (-636485588887862) 227390481475290 791125234068072 (-2504791843806920) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2688375341270121066320) 10196140128193318 16402991397917124 7880344973876004 (-9710863138005868) (-636221855381366) 227362534406186 791125234068072 (-2504546922500208) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5374293888130177870566) 20392526131658668 32804907177618018 15759613418759016 (-19423186790703738) (-1273521149882786) 455022152789134 1582250466978012 (-5009338898305880) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5376074109040207670046) 20392525027101516 32805455304809558 15760162469203712 (-19421783783917602) (-1272971176843534) 454780962617478 1582250466978012 (-5009583683947208) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5376750678606588319610) 20392280241460188 32805982771822550 15760689936216704 (-19421726261794786) (-1272443709830542) 454725068479270 1582250466978012 (-5009093841333784) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+316980≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (htau0:0≤tau)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hBPfour0:6519689*n₃+38338*E+1414614*tau+1048584951424≤4000000*t+6509541*n₀+3641981*n₁+5679*f+22467*r₄)
  (hBPfour1:6278625*n₃+38338*E+1665095*tau+1048583902848≤4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour2:7480163*n₃+728414*E+100359*tau+1048584689280≤4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour3:6071933*n₃+728414*E+1906817*tau+1048584164992≤4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour4:393693*n₃+728414*E+1274872*tau+1048583378560≤4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
theorem paidExceptional76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hBPfour0:6519689*n₃+38338*E+1414614*tau+1048584951424≤4000000*t+6509541*n₀+3641981*n₁+5679*f+22467*r₄)
  (hBPfour1:6278625*n₃+38338*E+1665095*tau+1048583902848≤4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour2:7480163*n₃+728414*E+100359*tau+1048584689280≤4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour3:6071933*n₃+728414*E+1906817*tau+1048584164992≤4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour4:393693*n₃+728414*E+1274872*tau+1048583378560≤4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 83001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstronghigh076


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund076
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
  affineMoments 1048575 2834 5064 2835 = ![4020030,7595176680,0,7964108589642660,16929703834432884495,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2834 5064 5065 = ![10340965,32559710020,0,34141285181448220,123063152372021040760,0,0,0]:=by
 apply udB 1048575 2834 5064 2835 1115 0 2834 0 2835 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2834 5064 7899 = ![14356743,56691190263,3795580451,59444944490108238,276995932561035612258,25795049449960240346,24600107304669,5379287900805]:=by
 apply udB 1048575 2834 5064 5065 1417 1 2833 2 2833 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2834 5064 7899 = ![14356743,56691190263,3795580451,59444944490108238,276995932561035612258,25795049449960240346,24600107304669,5379287900805]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2833 5060 2834 = ![4017195,7587142290,0,7955683933165605,16905828357976910625,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2833 5060 5060 = ![10324566,32479182498,0,34056846061454748,122645036578794621360,0,0,0]:=by
 apply udB 1048575 2833 5060 2834 1113 0 2833 0 2834 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2833 5060 5061 = ![10327399,32493517478,0,34071877359096720,122721094944862999680,0,0,0]:=by
 rw[show (5061:ℕ)=5060+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2833 5060 7893 = ![14340343,56590575958,3791561840,59339442875649152,276324820106386309940,25749843647768004340,24556995640192,5371692729792]:=by
 apply udB 1048575 2833 5060 5061 1416 1 2833 2 2831 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 2833 5060 7894 = ![14340344,56590583851,3791564673,59339451152048794,276324885432008684246,25749867094808190126,24557018001061,5371700755681]:=by
 rw[show (7894:ℕ)=7893+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2833 5060 7894 = ![14340344,56590583851,3791564673,59339451152048794,276324885432008684246,25749867094808190126,24557018001061,5371700755681]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1558,2834,1276,417,133,5064,16400,17795052483,188760393,848855626,848974654,5939915999411919616,
  ⟨true,678,10545101635,108,175,427910,6960544591,16788309583,0,0⟩,⟨true,678,10545101635,108,175,427910,6960544591,30455049133,0,0⟩,
  14356743,56691190263,3795580451,59444944490108238,276995932561035612258,25795049449960240346,24600107304669,5379287900805,
  14340344,56590583851,3791564673,59339451152048794,276324885432008684246,25749867094808190126,24557018001061,5371700755681,
  4473656,65181617710,
  4060835574,9154032902751,4066459458,9169034026332,4072087733,9184051624945,4073302194,9188754017937,15154215608,45598797415732,15182318970,45708742743300,6815890900,17019996680050,6791314598,16943486600647,4861608090,11338053311715,4847739650,11297800926295,4853956315,11315085143570⟩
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
private theorem _aw : cfg.checkAW 8281645350 2834 8276402475 2833 9953204463 (-2552) (-1718) 266 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3161242570487510282693) 12172825035230117 17719717987330184 8164562270703310 (-10332250297675104) (-1383138828801224) 319458416947278 1339871071304388 (-3408791620602563) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3162479127647580810399) 12172824504637389 17720122189392774 8164966889258250 (-10331604804065372) (-1382733794078868) 319294969101402 1339871071304388 (-3408931908495464) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3163021776914965717536) 12172684216744488 17720501375214646 8165346075080122 (-10331349537121024) (-1382354608256996) 319255445814326 1339871071304388 (-3408651184125876) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6322485137250967973918) 24345650056119890 35439435953785502 16329124531788304 (-20664500583178158) (-2766277655972996) 638916833518166 2679742141030332 (-6817583237189348) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6324958251571109029330) 24345648994934434 35440244357910682 16329933768898184 (-20663209595958694) (-2765467586528284) 638589937826414 2679742141030332 (-6817863812975150) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6326043550105878843604) 24345368419148632 35441002729554426 16330692140541928 (-20662699062069998) (-2764709214884540) 638510891252262 2679742141030332 (-6817302364235974) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+293680≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+300680)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hE:0≤E)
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
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2834:ℤ)*G_val f.WF f.k (Az z)+2*(133:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤188760393+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund076


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund176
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
  affineMoments 1048575 2718 5307 2719 = ![3697840,6700486080,0,7025958841092960,14324173587278272200,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2718 5307 5307 = ![10733318,34930342202,0,36627070664763054,137216201343939960354,0,0,0]:=by
 apply udB 1048575 2718 5307 2719 1294 0 2718 0 2719 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2718 5307 5308 = ![10736036,34944766628,0,36642195753563601,137296470190204463283,0,0,0]:=by
 rw[show (5308:ℕ)=5307+1 by decide,momentsNext,ufcStep1]
 decide +kernel
private theorem ufcStep3:
  affineMoments 1048575 2718 5307 8026 = ![14429798,57895956362,3348394800,60708232835795454,288420412590604273674,23405483604995366520,22321236373440,4551305169840]:=by
 apply udB 1048575 2718 5307 5308 1359 1 2718 2 2716 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2718 5307 8026 = ![14429798,57895956362,3348394800,60708232835795454,288420412590604273674,23405483604995366520,22321236373440,4551305169840]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2717 5303 2718 = ![3695121,6693095838,0,7018209621782931,14303111209193613378,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2717 5303 5304 = ![10722576,34876704762,0,36570827804225154,136930403098827989079,0,0,0]:=by
 apply udB 1048575 2717 5303 2718 1293 0 2717 0 2718 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2717 5303 8020 = ![14413620,57795012132,3344701038,60602385269011872,287733634056395186088,23363881721803231455,22281561678516,4544612074002]:=by
 apply udB 1048575 2717 5303 5304 1358 1 2716 2 2716 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2717 5303 8021 = ![14413620,57795012132,3344701038,60602385269011872,287733634056395186088,23363881721803231455,22281561678516,4544612074002]:=by
 rw[show (8021:ℕ)=8020+1 by decide,momentsNext,ufaStep2]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2717 5303 8021 = ![14413620,57795012132,3344701038,60602385269011872,287733634056395186088,23363881721803231455,22281561678516,4544612074002]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1654,2718,1066,901,79,5307,16179,17630830487,186169139,860643081,860757237,5939915999411919616,
  ⟨true,668,10644985277,106,177,427908,6857806301,16802713604,0,0⟩,⟨true,668,10644985277,106,177,427908,6857806301,30526596673,0,0⟩,
  14429798,57895956362,3348394800,60708232835795454,288420412590604273674,23405483604995366520,22321236373440,4551305169840,
  14413620,57795012132,3344701038,60602385269011872,287733634056395186088,23363881721803231455,22281561678516,4544612074002,
  3891966,55663387559,
  4462510430,10056832065371,4468368662,10072613406794,4474231265,10088411524115,4475599950,10093639900815,13389886797,38655975012369,13415763519,38753109895241,11658173730,32507965205415,11624302580,32387102483846,4952777093,11396185332360,4938856888,11356071192313,4945063510,11373210096991⟩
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
private theorem _aw : cfg.checkAW 8414814375 2718 8409571500 2717 9355919343 (-2132) (-330) 158 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3251261320865820891050) 12404924472496608 19199626165540718 9108440391476498 (-11656191629029222) (-975221674360384) 228697200537928 760681109311864 (-3178987760664750) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3252236471270248595054) 12404923939192668 19199931718955518 9108746378723920 (-11655454167191852) (-974915253603794) 228609801680420 760681109311864 (-3179111514603156) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3252624693730325566823) 12404800185254262 19200223097677126 9109037757445528 (-11655409066357832) (-974623874882186) 228588207947768 760681109311864 (-3178863870057150) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6502522637953990122858) 24809848930579596 38399252308772926 18216880772369692 (-23312383244514780) (-1950443347587608) 457394400810100 1521362217739876 (-6357975517635738) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6504472938762845530866) 24809847863971716 38399863415602526 18217492746864536 (-23310908320840040) (-1949830506074428) 457219603095084 1521362217739876 (-6358223025512550) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6505249383682999474404) 24809600356094904 38400446173045742 18218075504307752 (-23310818119172000) (-1949247748631212) 457176415629780 1521362217739876 (-6357727736420538) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+293680≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+300680)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hr:0≤r₄)
  (hElo:0+8000≤E)
  (hEhi:E≤0+45000)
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
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3,hBPfour4]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2718:ℤ)*G_val f.WF f.k (Az z)+2*(79:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤186169139+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund176

