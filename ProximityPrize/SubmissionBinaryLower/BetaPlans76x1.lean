import ProximityPrize.SubmissionBinaryLower.BPFix77a
import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x0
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
private theorem ufcStep0: affineMoments 1048575 2576 5746 2577 = ![3321753,5704557152,0,5981653163379824,11558049324940664924,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufcStep1: affineMoments 1048575 2576 5746 5747 = ![11489258,39693630002,0,41621734709363614,167046018670202575904,0,0,0]:=
 udB_m ufcStep0 (by decide +kernel)
theorem ufc: affineMoments 1048575 2576 5746 8323 = ![14807146,61608834082,2850619632,64601464129629526,320113535362161539124,21025991443111032868,20051972391248,3672311985776]:=
 udB_t ufcStep1 (by decide +kernel)
private theorem ufaStep0: affineMoments 1048575 2575 5742 2576 = ![3319176,5697918800,0,5974692356750600,11540118287063783900,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1: affineMoments 1048575 2575 5742 5742 = ![11473209,39606465822,0,41530336554064875,166540147257276419550,0,0,0]:=
 udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2: affineMoments 1048575 2575 5742 5743 = ![11475784,39621251472,0,41545840413699600,166629170419299010500,0,0,0]:=
 udB_s ufaStep1 (by decide +kernel)
private theorem ufaStep3: affineMoments 1048575 2575 5742 8317 = ![14791096,61505072145,2847299169,64492661984604975,319377881092280740950,20988061212843067200,20015799262173,3666607433775]:=
 udB_t ufaStep2 (by decide +kernel)
theorem ufa: affineMoments 1048575 2575 5742 8318 = ![14791097,61505080462,2847301744,64492670705600675,319377953624801977850,20988083669406994700,20015820678448,3666614064400]:=
 udB_s ufaStep3 (by decide +kernel)
private abbrev cfg : BP76Core.Cfg :=
 ⟨1820,2576,949,268,239,5746,16050,17356943991,236090799,670375271,670483463,5939915999411919616,
  ⟨true,862,10681117775,104,140,427945,8858391611,19537412234,0,0⟩,⟨true,862,10681117775,104,140,427945,8858391611,34646710343,0,0⟩,
  14807146,61608834082,2850619632,64601464129629526,320113535362161539124,21025991443111032868,20051972391248,3672311985776,14791097,61505080462,2847301744,64492670705600675,319377953624801977850,20988083669406994700,20015820678448,3666614064400,3542617,50106034628,5260793565,12008363451135,5267132780,12025921039405,5273476390,12043496277995,5275133500,12049774515415,13394509328,38214194017732,13420251001,38310139484084,7137411096,17433606040014,7112571620,17356922621185,6920072510,16783418551025,6903110984,16730856451078,6910529045,16752940965355⟩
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
private theorem _aw : cfg.checkAW 8726241150 2576 8720998275 2575 9355436895 (-1898) (-1362) 478 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2632872587835662553144) 9915524095517437 16620803591519786 8115640247009226 (-8694114717761352) (-383630534205044) 368104835555374 1804073709490080 (-2224208155261456) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2633636637443116467132) 9915523548246848 16621041136202284 8115878261118864 (-8693719929090170) (-383392050993496) 367781706622796 1804073709490080 (-2224313505425984) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2633934878146260302836) 9915418198082320 16621274138204972 8116111263121552 (-8693552727442298) (-383159048990808) 367723026455628 1804073709490080 (-2224102682335072) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5265745171743936238862) 19831048176243777 33241607158246214 16231280481912314 (-17388229422553594) (-767261067837796) 736209670561526 3608147416289020 (-4448416307205024) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5267273270958844066838) 19831047081702599 33242082247611210 16231756510131590 (-17387439845211230) (-766784101414700) 735563412696370 3608147416289020 (-4448627007534080) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5267869752365131738246) 19830836381373543 33242548251616586 16232222514136966 (-17387105441915486) (-766318097409324) 735446052362034 3608147416289020 (-4448205361352256) = true := by decide +kernel
theorem paidCell76Four (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hSites:2*E<=t+tau)
  (hMark:f<=n₁+E)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hr:0<=r₄)
  (htau0:0<=tau)
  (hCap:0+45000<=f)
  (hFourthCount:r₄<=n₁)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840<=4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄)
  (hGeoLo:265681<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (hX0:3936928*n₃+383376*E+1003588*tau+1048566601344<=4000146*t+6231389*n₀+3014636*n₁+113582*f+449342*r₄)
  (hX1:3936928*n₃+283376*E+1003588*tau+1048566601344<=4002646*t+6253889*n₀+2947136*n₁+273582*f+609342*r₄)
  (hX2:3936928*n₃+383376*E+1013588*tau+1048566601344<=4000146*t+6241389*n₀+3024636*n₁+113582*f+449342*r₄)
  (hB0:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+215806*f+853750*r₄)
  (hB1:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+215806*f+853750*r₄)
  (hB2:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+215806*f+853750*r₄)
  (hB3:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+11358*f+44934*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hB0,hB1,hB2,hB3])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hB0,hB1,hB2,hB3])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hB0,hB1,hB2,hB3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hB0,hB1,hB2,hB3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hB0,hB1,hB2,hB3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hB0,hB1,hB2,hB3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hB0,hB1,hB2,hB3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hB0,hB1,hB2,hB3]
theorem paidCell76One (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hSites:2*E<=t+tau)
  (hMark:f<=n₁+E)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hr:0<=r₄)
  (htau0:0<=tau)
  (hCap:0+45000<=f)
  (hFourthCount:r₄<=n₁)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840<=4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄)
  (hGeoLo:265681<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (hX0:3936928*n₃+279000*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄)
  (hX1:3936928*n₃+271000*E+979588*tau+1053202355840<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄)
  (hF0:393693*n₃+38338*E+1250056*tau+1101013489280<=4000000*t+11839362*n₀+5727531*n₁+11358*f+853750*r₄)
  (hF1:393693*n₃+728414*E+700141*tau+1101014800000<=4000000*t+11839362*n₀+3071589*n₁+11358*f+853750*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hF0,hF1])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hF0,hF1])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hF0,hF1]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hF0,hF1]
theorem paidCell76Zero (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hSites:2*E<=t+tau)
  (hMark:f<=n₁+E)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hr:0<=r₄)
  (htau0:0<=tau)
  (hCap:0+45000<=f)
  (hFourthCount:r₄<=n₁)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840<=4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄)
  (hGeoLo:265681<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (hX0:3936928*n₃+283376*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄)
  (hX1:3936928*n₃+280376*E+989188*tau+1050266343040<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄)
  (hB0:393693*n₃+586210*E+1659760*tau+1101014013568<=4000000*t+11839362*n₀+4862060*n₁+215806*f+853750*r₄)
  (hB1:393693*n₃+38338*E+763068*tau+1101014013568<=4000000*t+6350769*n₀+2779489*n₁+11358*f+44934*r₄)
  (hB2:393693*n₃+38338*E+1689698*tau+1101014800000<=4000000*t+7440737*n₀+5727531*n₁+215806*f+853750*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hB0,hB1,hB2])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hB0,hB1,hB2])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hB0,hB1,hB2]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hB0,hB1,hB2]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hB0,hB1,hB2]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hB0,hB1,hB2]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hB0,hB1,hB2]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hB0,hB1,hB2]
theorem paidCell76J1 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hSites:2*E<=t+tau)
  (hMark:f<=n₁+E)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hr:0<=r₄)
  (htau0:0<=tau)
  (hCap:0+45000<=f)
  (hFourthCount:r₄<=n₁)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840<=4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄)
  (hGeoLo:265681<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (hX0:3936928*n₃+274000*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄)
  (hX1:3936928*n₃+344000*E+913588*tau+1049008051840<=4000250*t+6291493*n₀+2984740*n₁+153582*f+489342*r₄)
  (hX2:3936928*n₃+271000*E+979588*tau+1051105203840<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄)
  (hX3:3856928*n₃+194000*E+1083588*tau+1049008051840<=4000250*t+6371493*n₀+3094740*n₁+113582*f+449342*r₄)
  (hB0:393693*n₃+728414*E+1782685*tau+1101015586432<=4000000*t+7271588*n₀+4827139*n₁+11358*f+44934*r₄)
  (hF0:39369*n₃+72841*E+611755*tau+1101014013568<=4000000*t+13816017*n₀+1850983*n₁+1136*f+85374*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hF0])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hF0])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hF0]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hF0]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hF0]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hF0]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hF0]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hF0]
theorem paidCell76Deep (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hSites:2*E<=t+tau)
  (hMark:f<=n₁+E)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hr:0<=r₄)
  (htau0:0<=tau)
  (hCap:0+45000<=f)
  (hFourthCount:r₄<=n₁)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840<=4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄)
  (hGeoLo:265681<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (hX0:3936928*n₃+283376*E+1003588*tau+1048483763840<=4000125*t+6226368*n₀+3014615*n₁+113582*f+449342*r₄)
  (hX1:3936928*n₃+348376*E+933588*tau+1048483763840<=4000125*t+6226368*n₀+2964615*n₁+153582*f+489342*r₄)
  (hX2:3936928*n₃+383376*E+954588*tau+1048483763840<=4000125*t+6226368*n₀+2925615*n₁+153582*f+489342*r₄)
  (hX3:3936928*n₃+158376*E+1173588*tau+1048483763840<=4000125*t+6226368*n₀+3144615*n₁+113582*f+449342*r₄)
  (hB0:4364467*n₃+38338*E+1088896*tau+1048580494976<=4000000*t+5816317*n₀+2909609*n₁+215806*f+853750*r₄)
  (hB1:393693*n₃+728414*E+1906817*tau+1048580757120<=4000000*t+6939399*n₀+4130273*n₁+215806*f+44934*r₄)
  (hF0:39369*n₃+1383987*E+190682*tau+1048583640704<=4000000*t+13184858*n₀+2103729*n₁+21580*f+85374*r₄)
  (hF1:39369*n₃+1383987*E+190682*tau+1048583640704<=4000000*t+5059036*n₀+2103729*n₁+21580*f+85374*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 83301 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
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
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2708 5516 5517 = ![11276163,37904315892,0,39745504427137224,154231445650044361209,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 2708 5516 8225 = ![14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056]:=udB_t ufcStep1 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 2708 5516 8225 = ![14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2707 5512 2708 = ![3667986,6619492068,0,6941030585457066,14093762603770572513,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2707 5512 5512 = ![11259816,37818118154,0,39655119659940218,153748111805605708575,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 2707 5512 5513 = ![11262523,37833039138,0,39670765427075447,153834351274055090823,0,0,0]:=udB_s ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 2707 5512 8219 = ![14926447,61336499591,3307911365,64315899859418410,313492816634747611650,23814484369618108771,22711290165311,4478082721431]:=udB_t ufaStep2 (by decide +kernel)
private theorem ufaStep4:
  affineMoments 1048575 2707 5512 8220 = ![14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280]:=udB_s ufaStep3 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 2707 5512 8220 = ![14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1743,2708,972,866,103,5516,16348,17842905219,234846399,673912453,674026189,5939915999411919616,
  ⟨true,858,10672347730,107,141,427944,8811818657,19482069235,0,0⟩,⟨true,858,10672347730,107,141,427944,8811818657,34559311750,0,0⟩,
  14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056,
  14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280,
  3660552,52798660110,
  4985959368,11469530788833,4992193115,11486768656636,4998431312,11504024175364,4999951208,11509905159620,13297726057,38289145493579,13323480534,38385579743231,12183312525,34315292209830,12148521803,34189652055988,5666692044,13384603863696,5651588010,13339646970585,5658285360,13358759321895⟩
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
private theorem _aw : cfg.checkAW 8623480800 2708 8618237925 2707 9224500247 (-1944) (-212) 206 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2650988438286393283038) 10059057790043342 16181735863722642 7773773139531192 (-9580909890100944) (-628191799166008) 224449172331734 780479578175928 (-2470965432312112) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2651878548741408182778) 10059057237764766 16182009927318412 7774047664753540 (-9580208386707876) (-627916812646382) 224328577245906 780479578175928 (-2471087825132776) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2652216833524598507560) 10058934844944102 16182273660824908 7774311398260036 (-9580179625646468) (-627653079139886) 224300630176802 780479578175928 (-2470842903826064) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5301976872639132753046) 20118115565160236 32363471703433586 15547546267527080 (-19161819765984938) (-1256383597399826) 448898344330366 1560959155193724 (-4941930860957592) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5303757093549162552526) 20118114460603084 32364019830625126 15548095317971776 (-19160416759198802) (-1255833624360574) 448657154158710 1560959155193724 (-4942175646598920) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5304433663115543202090) 20117869674961756 32364547297638118 15548622784984768 (-19160359237075986) (-1255306157347582) 448601260020502 1560959155193724 (-4941685803985496) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+318980<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (htau0:0<=tau)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344<=4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344<=4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hBPfour0:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour1:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour2:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour3:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hE,hf,hr,htau0,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
theorem paidExceptional76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hElo:0+45000<=E)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344<=4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hBPfour0:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour1:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour2:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour3:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 83301 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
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
  affineMoments 1048575 3077 5419 3078 = ![4738581,9720409158,0,10192573172645271,23524458882465285468,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 3077 5419 5420 = ![11946086,40341494736,0,42301066895651762,163391831137956659373,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 3077 5419 8496 = ![16680050,70852681710,4857836058,74294325065975660,372204710163978687720,35441413001036825085,33799608240804,7474994642502]:=udB_t ufcStep1 (by decide +kernel)
private theorem ufcStep3:
  affineMoments 1048575 3077 5419 8497 = ![16680050,70852681710,4857836058,74294325065975660,372204710163978687720,35441413001036825085,33799608240804,7474994642502]:=udB_s ufcStep2 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 3077 5419 8497 = ![16680050,70852681710,4857836058,74294325065975660,372204710163978687720,35441413001036825085,33799608240804,7474994642502]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 3076 5415 3077 = ![4735503,9710938152,0,10182642117264324,23493901025058111549,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 3076 5415 5415 = ![11928360,40248213130,0,42203254166504530,162873059700809060875,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 3076 5415 5416 = ![11931436,40264869670,0,42220719793205680,162967636069395788125,0,0,0]:=udB_s ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 3076 5415 8492 = ![16662324,70735730284,4853102094,74171692760055892,371366130224968209136,35383975540078523031,33744831543360,7465283704350]:=udB_t ufaStep2 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 3076 5415 8492 = ![16662324,70735730284,4853102094,74171692760055892,371366130224968209136,35383975540078523031,33744831543360,7465283704350]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1663,3077,1414,705,166,5419,17727,19287109341,202660999,779140915,779270149,5939915999411919616,
  ⟨true,217,310298364,3978,1000,427085,7621964168,7930165380,0,0⟩,⟨true,217,310298364,3978,1000,427085,7621964168,12050434039,0,0⟩,
  16680050,70852681710,4857836058,74294325065975660,372204710163978687720,35441413001036825085,33799608240804,7474994642502,
  16662324,70735730284,4853102094,74171692760055892,371366130224968209136,35383975540078523031,33744831543360,7465283704350,
  5310984,83705250153,
  5010916427,12183383743201,5017410692,12202036009378,5023909696,12220707378464,5025293312,12226497811424,19398217250,63377309159275,19431347310,63518037320466,10846532832,30835502163024,10813477675,30717268286705,6170881390,15600872896090,6154613682,15549706612083,6161908316,15571684783129⟩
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
private theorem _aw : cfg.checkAW 8908693200 3077 8903450325 3076 10842117015 (-2828) (-1418) 332 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3365899551338561491964) 12982227565006880 18688227094314668 8560984642747552 (-11191257131755416) (-1558873149470924) 369325074342874 1677764649750432 (-3688394536084050) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3367509387743398618148) 12982226948500892 18688756614574432 8561514643933612 (-11190286766083018) (-1558342667709254) 369079822673670 1677764649750432 (-3688574100861528) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3368224706102120519132) 12982047383723414 18689251957631536 8562009986990716 (-11190038393927794) (-1557847324652150) 369021670659894 1677764649750432 (-3688214796149904) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6731799098357207293252) 25964455113351436 37376454164643608 17121969274507384 (-22382514249147138) (-3117746296941038) 738650148211652 3355529297347512 (-7376789067434136) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6735018771166881545620) 25964453880339460 37377513205163136 17123029276879504 (-22380573517802342) (-3116685333417698) 738159644873244 3355529297347512 (-7377148196989092) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6736449407884325347588) 25964094750784504 37378503891277344 17124019962993712 (-22380076773491894) (-3115694647303490) 738043340845692 3355529297347512 (-7376429587565844) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+293680<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+300680)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hE:0<=E)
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
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hMark,hGlo,hG,hn0,hn1,hn3,hE,hr,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(3077:ℤ)*G_val f.WF f.k (Az z)+2*(166:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=202660999+1)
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
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2718 5307 5307 = ![10733318,34930342202,0,36627070664763054,137216201343939960354,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 2718 5307 5308 = ![10736036,34944766628,0,36642195753563601,137296470190204463283,0,0,0]:=udB_s ufcStep1 (by decide +kernel)
private theorem ufcStep3:
  affineMoments 1048575 2718 5307 8026 = ![14429798,57895956362,3348394800,60708232835795454,288420412590604273674,23405483604995366520,22321236373440,4551305169840]:=udB_t ufcStep2 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 2718 5307 8026 = ![14429798,57895956362,3348394800,60708232835795454,288420412590604273674,23405483604995366520,22321236373440,4551305169840]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2717 5303 2718 = ![3695121,6693095838,0,7018209621782931,14303111209193613378,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2717 5303 5304 = ![10722576,34876704762,0,36570827804225154,136930403098827989079,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 2717 5303 8020 = ![14413620,57795012132,3344701038,60602385269011872,287733634056395186088,23363881721803231455,22281561678516,4544612074002]:=udB_t ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 2717 5303 8021 = ![14413620,57795012132,3344701038,60602385269011872,287733634056395186088,23363881721803231455,22281561678516,4544612074002]:=udB_s ufaStep2 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 2717 5303 8021 = ![14413620,57795012132,3344701038,60602385269011872,287733634056395186088,23363881721803231455,22281561678516,4544612074002]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1654,2718,1066,901,79,5307,16179,17630882069,183779999,859012216,859126372,5939915999411919616,
  ⟨true,199,312135115,3615,1000,427085,6913552863,7223590826,0,0⟩,⟨true,199,312135115,3615,1000,427085,6913552863,10991487424,0,0⟩,
  14429798,57895956362,3348394800,60708232835795454,288420412590604273674,23405483604995366520,22321236373440,4551305169840,
  14413620,57795012132,3344701038,60602385269011872,287733634056395186088,23363881721803231455,22281561678516,4544612074002,
  3891966,55663387559,
  4462510430,10056832065371,4468368662,10072613406794,4474231265,10088411524115,4475599950,10093639900815,13389886797,38655975012369,13415763519,38753109895241,11658173730,32507965205415,11624302580,32387102483846,4952777093,11396185332360,4938856888,11356071192313,4945063510,11373210096991⟩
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
private theorem _aw : cfg.checkAW 8414814375 2718 8409571500 2717 9355919343 (-2132) (-330) 158 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3245100480992571186720) 12381417804115308 19163243997379568 9091180451398538 (-11634103741439862) (-973373643376984) 228263788378988 759239666019884 (-3172963733500620) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3246075631396998890724) 12381417270811368 19163549550794368 9091486438645960 (-11633366279602492) (-973067222620394) 228176389521480 759239666019884 (-3173087487439026) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3246463853857075862493) 12381293516872962 19163840929515976 9091777817367568 (-11633321178768472) (-972775843898786) 228154795788828 759239666019884 (-3172839842893020) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6490200958207490714198) 24762835593816996 38326487972450626 18182360892213772 (-23268207469336060) (-1946747285620808) 456527576492220 1518479331155916 (-6345927463307478) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6492151259016346122206) 24762834527209116 38327099079280226 18182972866708616 (-23266732545661320) (-1946134444107628) 456352778777204 1518479331155916 (-6346174971184290) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6492927703936500065744) 24762587019332304 38327681836723442 18183555624151832 (-23266642343993280) (-1945551686664412) 456309591311900 1518479331155916 (-6345679682092278) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGlo:2*n₃+293680<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+300680)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hr:0<=r₄)
  (hElo:0+8000<=E)
  (hEhi:E<=0+45000)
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
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hfhi,hNo,hGlo,hG,hn0,hn1,hn3,hr,hElo,hEhi,hInvoice,hTilt,hDen,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2718:ℤ)*G_val f.WF f.k (Az z)+2*(79:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=183779999+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund176
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bpHone0 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) : Prop:=
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<= a))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x1+τ/\0<=2*x1-τ+1))/\
  ((0<= H+1))/\
  ((0<=8*a+20*ρ-8*τ+12))/\
  ((0<= xC))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
  ((0<=2*x1-xC/\0<=-2*x1+xC))
theorem bpFone0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  bpHone0 H a i m t (a%2) (τ/2) (ρ/2) (a/2) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f11 : 0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have f13 : 0<= H+1:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15 : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f22 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have gC : (ucQ76 1 τ) = 2*(τ/2):=by have gq:=s.ht; clear * - gq; unfold ucQ76 ucQ; split_ifs <;> omega
 unfold bpHone0
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f4;omega
 .clear * - f5;omega
 .clear * - f7;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f11;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f18;omega
 .clear * - f19;omega
 .clear * - f21;omega
 .clear * - f22;omega
 .clear * - gC;omega
def bpHone1 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) : Prop:=
  ((0<=-a+x0+2*x1/\0<= a-x0-2*x1))/\
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= a))/\
  ((0<= τ))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
  ((0<= H+1))/\
  ((0<=8*a+20*ρ-8*τ+8))/\
  ((0<= xC))/\
  ((0<= xC-τ+1))/\
  ((0<=-τ+1)\/(0<= τ-3)\/(0<= xC-τ))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
  ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+11))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
  ((0<=8*a+20*ρ-8*τ+7)\/(0<= H-a-1/\0<= τ-1))/\
  ((0<=8*a+20*ρ-8*τ+3)\/(0<=-8*a-20*ρ+8*τ-5)\/(0<= τ-1)\/(0<=-τ-1)\/(0<= a-8)\/(0<=-a+6)\/(0<= H-5))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<=2*x2-xC/\0<=-2*x2+xC))/\
  ((0<= a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))
theorem bpFone1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  bpHone1 H a i m t (a%2) (a/2) (τ/2) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f3 : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f8 : 0<= τ:=by clear * - ht;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f11 : 0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have f13 : 0<= H+1:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15 : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 1 τ)-τ+1:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0<=1-τ\/0<= τ-3\/0<=(ucQ76 1 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f21 : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=by clear * - pol;omega
 have f22 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f25 : 0<=(8*a+20*ρ-8*τ)+7\/0<= H-a-1/\0<= τ-1:=by clear * - d pos;omega
 have f26 : 0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<= τ-(1)\/0<=(-1)-τ\/0<= a-(8)\/0<=(6)-a\/0<= H-5:=by clear * - first;omega
 have f111 : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have gC : (ucQ76 1 τ) = 2*(τ/2):=by have gq:=s.ht; clear * - gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 unfold bpHone1
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f3;omega
 .clear * - f4;omega
 .clear * - f5;omega
 .clear * - f6;omega
 .clear * - f7;omega
 .clear * - f8;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f11;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f16;omega
 .clear * - f17;omega
 .clear * - f18;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f21;omega
 .clear * - f22;omega
 .clear * - f25;omega
 .clear * - f26;omega
 .clear * - f111;omega
 .clear * - gC;omega
 .clear * - g1;omega
 .clear * - g2;omega
def bpHone2 (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ) : Prop:=
  ((0<=-a+x0+2*x1/\0<= a-x0-2*x1))/\
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<= a))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<= H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<= xC))/\
  ((0<= xC-τ+1))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
  ((0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ-4))/\
  ((0<=-a/\0<=-xA)\/(0<= a-1/\0<= xA-1/\0<=-xA+1))/\
  ((0<=-xA+1))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= τ))/\
  ((0<= a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))
theorem bpFone2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  bpHone2 H a i m t (a%2) (a/2) (τ/2) (if (1:ℤ)<= a then (1:ℤ) else 0) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f3 : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f13 : 0<= H:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 1 τ)-τ+1:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f23 : 0<=(8*a+20*ρ-8*τ)-a+0\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=by clear * - pol;omega
 have f25 : 0<=-a/\0<=-(if (1:ℤ)<= a then (1:ℤ) else 0)\/0<= a-1/\0<=(if (1:ℤ)<= a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f26 : 0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f111 : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112 : 0<= τ:=by exact s.ht
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 unfold bpHone2
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f3;omega
 .clear * - f4;omega
 .clear * - f5;omega
 .clear * - f7;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f16;omega
 .clear * - f18;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f23;omega
 .clear * - f25;omega
 .clear * - f26;omega
 .clear * - f111;omega
 .clear * - f112;omega
 .clear * - g1;omega
 .clear * - g2;omega
def bpHone3 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) : Prop:=
  ((0<= i))/\
  ((0<= m))/\
  ((0<= H))/\
  ((0<=8*a+20*ρ-8*τ-16))/\
  ((0<= xC))/\
  ((0<= xC-τ+1))/\
  ((0<= y/\0<=-y+1))/\
  ((0<= a-1/\0<=-a+1))/\
  ((0<= a-x0-2*x2/\0<=-a+x0+2*x2))/\
  ((0<= a-2*x2/\0<=-a+2*x2+1))
theorem bpFone3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  bpHone3 H a i m t (a%2) (τ/2) (a/2) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f13 : 0<= H:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ)-16:=by clear * - d;omega
 have f15 : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 1 τ)-τ+1:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0<= a-1/\0<=-(a-1):=by clear * - sim;omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g3 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 unfold bpHone3
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f16;omega
 .clear * - f18;omega
 .clear * - f21;omega
 .clear * - g1;omega
 .clear * - g3;omega
def bpHone4 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) : Prop:=
  ((0<=-a+x0+2*x1/\0<= a-x0-2*x1))/\
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= a))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<= H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<= xC))/\
  ((0<= xC-τ+1))/\
  ((0<=-τ+1)\/(0<= τ-3)\/(0<= xC-τ))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ)\/(0<=-y))/\
  ((0<= τ-1)\/(0<=-x0)\/(0<=8*a+20*ρ-8*τ-1))/\
  ((0<=7*a+3*y+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ))/\
  ((0<=-τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0<=-x0)\/(0<=-ρ-2/\0<=3*a-8*τ))/\
  ((0<=8*a+20*ρ-8*τ-1)\/(0<= τ-1)\/(0<=-a))/\
  ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= τ))/\
  ((0<=2*x2-xC/\0<=-2*x2+xC))/\
  ((0<= a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))
theorem bpFone4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  bpHone4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f3 : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f11 : 0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have f12 : 0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13 : 0<= H:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 1 τ)-τ+1:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0<=1-τ\/0<= τ-3\/0<=(ucQ76 1 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0<= y/\0<=1-y:=by clear * - yl yh;omega
 have f19 : 0<=-τ\/0<=-y:=by clear * - yu;omega
 have f20 : 0<= τ-1\/0<=-(a%2)\/0<=(8*a+20*ρ-8*τ)-1:=by have hn70:=s.ht;clear * - do0 hn70;omega
 have f21 : 0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=by clear * - pol;omega
 have f23 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=by clear * - pos d;omega
 have f29 : 0<=(8*a+20*ρ-8*τ)-1\/0<= τ-1\/0<=-a:=by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f30 : 0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear * - ext0;omega
 have f111 : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112 : 0<= τ:=by exact s.ht
 have gC : (ucQ76 1 τ) = 2*(τ/2):=by have gq:=s.ht; clear * - gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 have g4 : 0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear * -;omega
 unfold bpHone4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f3;omega
 .clear * - f4;omega
 .clear * - f5;omega
 .clear * - f6;omega
 .clear * - f7;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f11;omega
 .clear * - f12;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f16;omega
 .clear * - f17;omega
 .clear * - f18;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f21;omega
 .clear * - f23;omega
 .clear * - f29;omega
 .clear * - f30;omega
 .clear * - f111;omega
 .clear * - f112;omega
 .clear * - gC;omega
 .clear * - g1;omega
 .clear * - g2;omega
 .clear * - g4;omega
def f4Rone0 : Rate:=⟨11839362,5727531,393693,1250056,5679,38338,426875⟩
theorem f4Lone0k0 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:bpHone0 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1492232*H+2507768*a+5679*i+426875*m-1250056*x0+2115290*xC-3824*y+6269420*ρ-4199995*τ+11839362:=by
 obtain ⟨⟨_,f4_1⟩,_,_,f9,f10,⟨_,f11_1⟩,f13,f14,f15,⟨_,f18_1⟩,_,_,_,⟨_,gC_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-5679*i-426875*m+1250056*x0-2115290*xC+3824*y-6269420*ρ+4199995*τ-11839363:=by clear * - bad0;omega
 linarith
theorem f4Sone0k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3824*(y)-1692227*(τ)+2115290*(ucQ76 1 τ)+5679*(i)+426875*(m)-1250056*((a%2))+11839362:=by
 have hL:=f4Lone0k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFone0 s dv info lev)
 linarith only[hL]
theorem f4Lone0k1 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:bpHone1 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1492232*H+2507768*a+5679*i+426875*m-1250056*x0+2115290*xC-3824*y+6269420*ρ-4199995*τ+5727531:=by
 obtain ⟨_,⟨_,f4_1⟩,f5,_,f7,_,f9,f10,⟨_,f11_1⟩,f13,f14,f15,_,_,⟨_,f18_1⟩,_,_,_,f22,f25,_,_,⟨_,gC_1⟩,_,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-5679*i-426875*m+1250056*x0-2115290*xC+3824*y-6269420*ρ+4199995*τ-5727532:=by clear * - bad0;omega
 rcases f25 with f25|⟨f25,f25_1⟩<;>[(rcases f22 with f22|f22|f22<;>linarith);linarith]
theorem f4Sone0k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3824*(y)-1692227*(τ)+2115290*(ucQ76 1 τ)+5679*(i)+426875*(m)-1250056*((a%2))+5727531:=by
 have hL:=f4Lone0k1 _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFone1 s dv info lev)
 linarith only[hL]
theorem f4Lone0k2 (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ) (hh:bpHone2 H a i m t x0 x1 x2 xA xC y ρ τ φ) :
 0<=1492232*H+2507768*a+5679*i+426875*m-1250056*x0-38338*xA+2115290*xC-3824*y+6269420*ρ-4199995*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,f7,f9,f10,f13,f14,f15,f16,⟨f18,f18_1⟩,f19,f20,f23,f25,f26,⟨f111,f111_1⟩,f112,⟨g1,_⟩,⟨_,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-5679*i-426875*m+1250056*x0+38338*xA-2115290*xC+3824*y-6269420*ρ+4199995*τ-1:=by clear * - bad0;omega
 rcases f23 with f23|f23<;>[(rcases f20 with f20|f20|f20|f20<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>linarith)])])]);linarith]);(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>[(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT ρ 1<;>linarith)]);(cases bpT ρ 1<;>linarith)]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>linarith)])])]);linarith]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>linarith)])]);linarith])]);(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>[(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT ρ 1<;>linarith)]);(cases bpT ρ 1<;>linarith)])]
theorem f4Sone0k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3824*(y)-1692227*(τ)+2115290*(ucQ76 1 τ)+5679*(i)+426875*(m)-1250056*((a%2))-38338*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=f4Lone0k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFone2 s dv info lev)
 linarith only[hL]
theorem f4Lone0k3 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:bpHone3 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1492232*H+2507768*a+5679*i+426875*m-1250056*x0+2115290*xC-3824*y+6269420*ρ-4199995*τ-393693:=by
 obtain ⟨f9,f10,f13,f14,f15,f16,⟨_,f18_1⟩,_,⟨g1,_⟩,⟨_,g3_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-5679*i-426875*m+1250056*x0-2115290*xC+3824*y-6269420*ρ+4199995*τ+393692:=by clear * - bad0;omega
 linarith
theorem f4Sone0k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3824*(y)-1692227*(τ)+2115290*(ucQ76 1 τ)+5679*(i)+426875*(m)-1250056*((a%2))-393693:=by
 have hL:=f4Lone0k3 _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFone3 s dv info lev)
 linarith only[hL]
theorem f4Lone0k4 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:bpHone4 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1492232*H+2507768*a+5679*i+426875*m-1250056*x0+2115290*xC-3824*y+6269420*ρ-4199995*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,_,f23,f29,f30,⟨f111,_⟩,f112,⟨gC,gC_1⟩,⟨g1,g1_1⟩,⟨_,g2_1⟩,⟨_,g4_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-5679*i-426875*m+1250056*x0-2115290*xC+3824*y-6269420*ρ+4199995*τ-1:=by clear * - bad0;omega
 rcases f30 with f30|f30|f30<;>[(cases bpT ρ 1<;>[(rcases f23 with f23|f23|f23|⟨f23,f23_1⟩<;>[linarith;(cases bpT H 1<;>[(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>linarith)]);(rcases f19 with f19|f19<;>[linarith;(cases bpT a 2<;>[(cases bpT τ 1<;>linarith);(cases bpT x1 1<;>linarith)])])]);(cases bpT x1 1<;>linarith);linarith]);(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 1<;>[(cases bpT t 1<;>[linarith;(rcases f23 with f23|f23|f23|⟨f23,f23_1⟩<;>[linarith;(rcases f19 with f19|f19<;>[linarith;(cases bpT xC 3<;>linarith)]);linarith;linarith])]);linarith]);linarith])]);(rcases f20 with f20|f20|f20<;>[linarith;(rcases f19 with f19|f19<;>[(cases bpT t 1<;>[linarith;(rcases f29 with f29|f29|f29<;>linarith)]);linarith]);(rcases f19 with f19|f19<;>[(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT a 3<;>[linarith;(cases bpT ρ (-1)<;>[(cases bpT a 6<;>[linarith;(cases bpT x1 3<;>linarith)]);linarith])]);linarith]);linarith]);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>linarith)])])])]);(rcases f20 with f20|f20|f20<;>[linarith;(rcases f19 with f19|f19<;>[(cases bpT t 1<;>[linarith;(rcases f29 with f29|f29|f29<;>linarith)]);linarith]);(rcases f19 with f19|f19<;>[(cases bpT ρ 0<;>linarith);(cases bpT t 1<;>linarith)])])]
theorem f4Sone0k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3824*(y)-1692227*(τ)+2115290*(ucQ76 1 τ)+5679*(i)+426875*(m)-1250056*((a%2))+0:=by
 have hL:=f4Lone0k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFone4 s dv info lev)
 linarith only[hL]
theorem f4Cone0 {j:ℕ} (lev:True) :
 uAC676 ⟨313471,1492232,0,-3824,-1692227,2115290,0⟩ f4Rone0 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=f4Sone0k0 s div info lev
  norm_num [f4Rone0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sone0k1 s div info lev
  norm_num [f4Rone0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sone0k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [f4Rone0,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=f4Sone0k3 s div info lev
  norm_num [f4Rone0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sone0k4 s div info lev
  norm_num [f4Rone0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem f4Eone0 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:f4Rone0.total
  ((⟨313471,1492232,0,-3824,-1692227,2115290,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 f4Rone0
   4199995 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[f4Rone0,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def f4Rone1 : Rate:=⟨11839362,3071589,393693,700141,5679,728414,426875⟩
theorem f4Lone1k0 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:bpHone0 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1899995*H+2100005*a+5679*i+426875*m-700141*x0+3185706*xC-271428*y+5328440*ρ-4200002*τ+11839362:=by
 obtain ⟨⟨_,f4_1⟩,f5,f7,f9,f10,⟨_,f11_1⟩,f13,f14,f15,⟨_,f18_1⟩,f19,f21,f22,⟨_,gC_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-5679*i-426875*m+700141*x0-3185706*xC+271428*y-5328440*ρ+4200002*τ-11839363:=by clear * - bad0;omega
 rcases f22 with f22|f22|f22<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>linarith);linarith]);linarith;linarith]
theorem f4Sone1k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-271428*(y)-2068626*(τ)+3185706*(ucQ76 1 τ)+5679*(i)+426875*(m)-700141*((a%2))+11839362:=by
 have hL:=f4Lone1k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFone0 s dv info lev)
 linarith only[hL]
theorem f4Lone1k1 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:bpHone1 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1899995*H+2100005*a+5679*i+426875*m-700141*x0+3185706*xC-271428*y+5328440*ρ-4200002*τ+3071589:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨_,f11_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f22,f25,f26,⟨f111,f111_1⟩,⟨_,gC_1⟩,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-5679*i-426875*m+700141*x0-3185706*xC+271428*y-5328440*ρ+4200002*τ-3071590:=by clear * - bad0;omega
 rcases f25 with f25|⟨f25,f25_1⟩<;>[(rcases f22 with f22|f22|f22<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>[linarith;(cases bpT x1 2<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT a 2<;>[(cases bpT ρ 0<;>linarith);(cases bpT x1 1<;>linarith)])]);(cases bpT ρ (-2)<;>[(rcases f26 with f26|f26|f26|f26|f26|f26|f26<;>[(cases bpT x1 4<;>[linarith;(cases bpT ρ (-3)<;>[(cases bpT x1 5<;>linarith);linarith])]);linarith;linarith;linarith;(cases bpT x1 4<;>[linarith;(cases bpT ρ (-3)<;>[(cases bpT x1 5<;>linarith);linarith])]);linarith;linarith]);(cases bpT t 2<;>linarith)])])]);linarith]);(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[linarith;(cases bpT ρ 1<;>linarith)]);(cases bpT x1 1<;>[linarith;(rcases f20 with f20|f20|f20|f20<;>[linarith;(cases bpT ρ 0<;>linarith);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[linarith;(cases bpT t 2<;>[(cases bpT ρ 0<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>linarith)])])]);linarith])])]);(cases bpT x0 1<;>[(cases bpT a 1<;>[(cases bpT ρ 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 0<;>linarith);linarith]);(cases bpT xC 3<;>linarith)]);(cases bpT x1 1<;>[linarith;(cases bpT ρ 0<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])])]);(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);(cases bpT ρ 0<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])])])]);linarith]
theorem f4Sone1k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-271428*(y)-2068626*(τ)+3185706*(ucQ76 1 τ)+5679*(i)+426875*(m)-700141*((a%2))+3071589:=by
 have hL:=f4Lone1k1 _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFone1 s dv info lev)
 linarith only[hL]
theorem f4Lone1k2 (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ) (hh:bpHone2 H a i m t x0 x1 x2 xA xC y ρ τ φ) :
 0<=1899995*H+2100005*a+5679*i+426875*m-700141*x0-728414*xA+3185706*xC-271428*y+5328440*ρ-4200002*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,f7,f9,f10,f13,f14,f15,f16,⟨f18,f18_1⟩,f19,f20,f23,f25,f26,⟨f111,f111_1⟩,f112,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-5679*i-426875*m+700141*x0+728414*xA-3185706*xC+271428*y-5328440*ρ+4200002*τ-1:=by clear * - bad0;omega
 rcases f23 with f23|f23<;>[(rcases f20 with f20|f20|f20|f20<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT ρ 0<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)])])])])]);linarith]);(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>[(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT ρ 1<;>linarith)]);(cases bpT ρ 1<;>linarith)]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT ρ 0<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)])])])])]);(cases bpT ρ 1<;>linarith)]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT x0 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT t 2<;>linarith)])])]);linarith])]);(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>[(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT ρ 1<;>linarith)]);(cases bpT ρ 1<;>linarith)])]
theorem f4Sone1k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-271428*(y)-2068626*(τ)+3185706*(ucQ76 1 τ)+5679*(i)+426875*(m)-700141*((a%2))-728414*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=f4Lone1k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFone2 s dv info lev)
 linarith only[hL]
theorem f4Lone1k3 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:bpHone3 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1899995*H+2100005*a+5679*i+426875*m-700141*x0+3185706*xC-271428*y+5328440*ρ-4200002*τ-393693:=by
 obtain ⟨f9,f10,f13,f14,f15,f16,⟨_,f18_1⟩,⟨_,f21_1⟩,⟨g1,_⟩,⟨_,g3_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-5679*i-426875*m+700141*x0-3185706*xC+271428*y-5328440*ρ+4200002*τ+393692:=by clear * - bad0;omega
 linarith
theorem f4Sone1k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-271428*(y)-2068626*(τ)+3185706*(ucQ76 1 τ)+5679*(i)+426875*(m)-700141*((a%2))-393693:=by
 have hL:=f4Lone1k3 _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFone3 s dv info lev)
 linarith only[hL]
theorem f4Lone1k4 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:bpHone4 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1899995*H+2100005*a+5679*i+426875*m-700141*x0+3185706*xC-271428*y+5328440*ρ-4200002*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,_,f17,⟨f18,f18_1⟩,f19,f20,f21,f23,f29,f30,⟨f111,f111_1⟩,f112,⟨gC,gC_1⟩,⟨_,g1_1⟩,⟨g2,g2_1⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-5679*i-426875*m+700141*x0-3185706*xC+271428*y-5328440*ρ+4200002*τ-1:=by clear * - bad0;omega
 rcases f21 with f21|f21<;>[(rcases f19 with f19|f19<;>[(rcases f20 with f20|f20|f20<;>[linarith;(rcases f29 with f29|f29|f29<;>[(cases bpT t 3<;>[(cases bpT x1 2<;>[(cases bpT t 2<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);linarith]);linarith]);linarith;(cases bpT t 1<;>linarith)]);(cases bpT x1 2<;>[(cases bpT x3 0<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT a 3<;>linarith)]);(cases bpT t 1<;>linarith)]);(cases bpT ρ (-1)<;>[(cases bpT a 6<;>[linarith;(cases bpT x1 3<;>[linarith;(cases bpT ρ (-2)<;>linarith)])]);linarith])])]);(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 1<;>[(cases bpT H 1<;>[(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>linarith)]);(cases bpT a 2<;>[(cases bpT τ 1<;>linarith);linarith])]);(rcases f17 with f17|f17|f17<;>linarith)]);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>linarith)]);linarith])]);(rcases f19 with f19|f19<;>[(cases bpT t 1<;>linarith);(cases bpT ρ 1<;>[(rcases f23 with f23|f23|f23|⟨f23,f23_1⟩<;>[linarith;(cases bpT H 1<;>[(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>linarith)]);(cases bpT a 2<;>[(cases bpT τ 1<;>linarith);linarith])]);(cases bpT x1 1<;>linarith);linarith]);(rcases f17 with f17|f17|f17<;>linarith)])])]
theorem f4Sone1k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-271428*(y)-2068626*(τ)+3185706*(ucQ76 1 τ)+5679*(i)+426875*(m)-700141*((a%2))+0:=by
 have hL:=f4Lone1k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFone4 s dv info lev)
 linarith only[hL]
theorem f4Cone1 {j:ℕ} (lev:True) :
 uAC676 ⟨266422,1899995,-31371,-271428,-2068626,3185706,0⟩ f4Rone1 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=f4Sone1k0 s div info lev
  norm_num [f4Rone1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sone1k1 s div info lev
  norm_num [f4Rone1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sone1k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [f4Rone1,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=f4Sone1k3 s div info lev
  norm_num [f4Rone1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sone1k4 s div info lev
  norm_num [f4Rone1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem f4Eone1 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:f4Rone1.total
  ((⟨266422,1899995,-31371,-271428,-2068626,3185706,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 f4Rone1
   4200000 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[f4Rone1,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bxRzero2 : Rate:=⟨5419336,3014291,7480163,100359,107903,38338,426875⟩
theorem bxLzero3k0 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bxHzero0 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=1362072*H+2637928*a+107903*i+426875*m-100359*x0+1414217*xC+152961*y+6594820*ρ-4199996*τ+1371561*φ+5419336:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f22,f23,⟨f25,f25_1⟩,f27,f28,f37,f40,⟨_,f111_1⟩,f112,f104,_,⟨g1,g1_1⟩,⟨g3,_⟩,⟨g6,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1362072*H-2637928*a-107903*i-426875*m+100359*x0-1414217*xC-152961*y-6594820*ρ+4199996*τ-1371561*φ-5419337:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x2 0<;>[(cases bpT x3 0<;>[linarith;(rcases f22 with f22|f22<;>[linarith;(cases bpT a 3<;>[(cases bpT x5 1<;>[linarith;(cases bpT t 1<;>linarith)]);(cases bpT x2 (-1)<;>[linarith;(cases bpT ρ (-1)<;>[(cases bpT x3 1<;>linarith);linarith])])])])]);linarith]);(rcases f23 with f23|f23|f23<;>[linarith;(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40<;>linarith)]);(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x1 1<;>linarith);(rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x1 1<;>[linarith;(cases bpT x3 (-1)<;>[linarith;(cases bpT t 1<;>[linarith;(cases bpT x5 1<;>linarith)])])]);(cases bpT x3 (-1)<;>[(cases bpT ρ 1<;>[linarith;(rcases f104 with f104|f104|f104<;>linarith)]);(cases bpT τ 2<;>[(cases bpT x1 1<;>linarith);(cases bpT t 1<;>[linarith;(cases bpT φ 1<;>linarith)])])])])])])]
theorem bxSzero3k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=329741*((8*a+20*ρ-8*τ))+1362072*(H)+152961*(y)-1562068*(τ)+1414217*(ucQ76 2 τ)+1371561*(φ)+107903*(i)+426875*(m)-100359*((a%2))+5419336:=by
 have hL:=bxLzero3k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero0 s dv info lev)
 linarith only[hL]
theorem bxLzero3k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bxHzero1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=1362072*H+2637928*a+107903*i+426875*m-100359*x0+1414217*xC+152961*y+6594820*ρ-4199996*τ+1371561*φ+3014291:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f23,f24,f26,f27,⟨f31,f31_1⟩,⟨f32,f32_1⟩,f33,f34,⟨f35,f35_1⟩,⟨f38,f38_1⟩,f43,f44,f45,f46,⟨f111,_⟩,_,_,_,⟨g1,g1_1⟩,⟨g2,g2_1⟩,_,⟨g4,g4_1⟩,⟨_,g6_1⟩,⟨g7,_⟩,⟨g8,_⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-1362072*H-2637928*a-107903*i-426875*m+100359*x0-1414217*xC-152961*y-6594820*ρ+4199996*τ-1371561*φ-3014292:=by clear * - bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x3 0<;>[(cases bpT a 2<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x5 1<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT t 1<;>linarith)]);(rcases f24 with f24|f24<;>[(cases bpT x7 2<;>[linarith;(cases bpT x3 (-1)<;>[(rcases f27 with f27|f27|f27|f27|f27|f27|f27<;>[(cases bpT x4 2<;>[linarith;(cases bpT a 9<;>[(cases bpT x1 4<;>[linarith;(cases bpT t 4<;>linarith)]);(cases bpT x5 2<;>[linarith;(cases bpT x7 4<;>[linarith;(cases bpT x3 (-2)<;>[linarith;(cases bpT ρ (-3)<;>[(cases bpT x1 5<;>linarith);linarith])])])])])]);linarith;linarith;linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 4<;>[linarith;(cases bpT x7 4<;>[linarith;(cases bpT x3 (-2)<;>[linarith;(cases bpT ρ (-3)<;>[(cases bpT x1 5<;>linarith);linarith])])])])]);linarith;linarith]);(cases bpT x1 2<;>[linarith;(cases bpT x4 1<;>linarith)])])]);linarith])])])]);linarith]);(rcases f23 with f23|f23|f23<;>[linarith;(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x7 1<;>[linarith;(cases bpT ρ 0<;>linarith)]);linarith;linarith;linarith;linarith;(cases bpT x6 1<;>[(cases bpT x2 1<;>linarith);(cases bpT ρ 0<;>linarith)]);(cases bpT x4 0<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT ρ 0<;>linarith)])])]);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith)]);linarith]);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x6 0<;>[linarith;(cases bpT x5 1<;>[(cases bpT x7 1<;>[(cases bpT x4 0<;>linarith);linarith]);(rcases f17 with f17|f17|f17<;>[(rcases f21 with f21|f21|f21|f21<;>linarith);linarith;linarith])])]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT x7 1<;>[linarith;(cases bpT x6 1<;>linarith)]);linarith;linarith]);(cases bpT x4 0<;>[linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT x7 1<;>[linarith;(cases bpT x6 1<;>linarith)]);linarith;linarith])]);(cases bpT x3 1<;>[(cases bpT ρ 1<;>[(cases bpT x5 1<;>[(cases bpT x1 1<;>[linarith;(cases bpT x7 1<;>linarith)]);(rcases f21 with f21|f21|f21|f21<;>linarith)]);(cases bpT x4 (-1)<;>linarith)]);linarith])])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith);linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x4 0<;>linarith)]);(cases bpT x2 1<;>[linarith;(cases bpT x4 0<;>linarith)])]);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x4 0<;>[linarith;(cases bpT x2 1<;>linarith)]);(cases bpT x4 0<;>[linarith;(cases bpT x2 1<;>linarith)])]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x4 0<;>[(cases bpT x0 1<;>[(cases bpT τ 2<;>[linarith;(cases bpT φ 2<;>[(cases bpT x1 1<;>[linarith;(cases bpT x5 1<;>[(cases bpT x6 0<;>linarith);linarith])]);(cases bpT x4 (-1)<;>[linarith;(cases bpT x1 1<;>linarith)])])]);(cases bpT t 1<;>[linarith;(cases bpT x5 1<;>[(cases bpT x6 0<;>linarith);linarith])])]);(cases bpT x2 1<;>linarith)]);(cases bpT ρ 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT x4 0<;>[linarith;(cases bpT x2 1<;>linarith)])]);(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);(cases bpT x2 3<;>linarith);linarith])])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x5 1<;>[(cases bpT ρ 1<;>linarith);linarith])])])])])]
theorem bxSzero3k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=329741*((8*a+20*ρ-8*τ))+1362072*(H)+152961*(y)-1562068*(τ)+1414217*(ucQ76 2 τ)+1371561*(φ)+107903*(i)+426875*(m)-100359*((a%2))+3014291:=by
 have hL:=bxLzero3k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero1 s dv info lev)
 linarith only[hL]
theorem bxLzero3k2 (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ) (hh:bxHzero2 H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ) :
 0<=1362072*H+2637928*a+107903*i+426875*m-100359*x0-38338*xA+1414217*xC+152961*y+6594820*ρ-4199996*τ+1371561*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f35,f35_1⟩,f37,f38,f47,f49,f50,⟨_,f111_1⟩,_,⟨_,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1362072*H-2637928*a-107903*i-426875*m+100359*x0+38338*xA-1414217*xC-152961*y-6594820*ρ+4199996*τ-1371561*φ-1:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x3 0<;>linarith);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x3 1<;>linarith);linarith])])])])]);(rcases f21 with f21|f21|f21|f21<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>[(cases bpT t 1<;>[linarith;(cases bpT ρ 1<;>linarith)]);linarith]);(cases bpT t 1<;>[linarith;(cases bpT φ 1<;>[(cases bpT x3 0<;>linarith);(cases bpT x3 (-1)<;>[linarith;(cases bpT ρ 1<;>linarith)])])])])]);(rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);linarith]);(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>linarith);(cases bpT x3 0<;>linarith)])])]);linarith;linarith])]
theorem bxSzero3k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=329741*((8*a+20*ρ-8*τ))+1362072*(H)+152961*(y)-1562068*(τ)+1414217*(ucQ76 2 τ)+1371561*(φ)+107903*(i)+426875*(m)-100359*((a%2))-38338*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=bxLzero3k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero2 s dv info lev)
 linarith only[hL]
theorem bxLzero3k3 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:bxHzero3 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0<=1362072*H+2637928*a+107903*i+426875*m-100359*x0+1414217*xC+152961*y+6594820*ρ-4199996*τ+1371561*φ-7480163:=by
 obtain ⟨⟨_,f4_1⟩,⟨f6,_⟩,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,⟨f22,f22_1⟩,f26,f27,f36,f38,⟨_,f111_1⟩,f112,f118,f104,⟨g1,_⟩,⟨_,g3_1⟩,⟨_,g5_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1362072*H-2637928*a-107903*i-426875*m+100359*x0-1414217*xC-152961*y-6594820*ρ+4199996*τ-1371561*φ+7480162:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[linarith;(cases bpT ρ 1<;>linarith)]);(rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x1 1<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT x2 0<;>linarith)]);(cases bpT x1 1<;>linarith);(cases bpT x1 1<;>linarith);(cases bpT x1 1<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT x2 0<;>linarith)]);(cases bpT x2 0<;>[linarith;(cases bpT x1 1<;>linarith)])]);(rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT τ 2<;>[(cases bpT x1 1<;>linarith);(cases bpT x2 0<;>[(cases bpT ρ 2<;>[linarith;(rcases f104 with f104|f104|f104<;>[(cases bpT x1 2<;>linarith);linarith;linarith])]);linarith])]);(cases bpT τ 2<;>[(cases bpT x1 1<;>linarith);(cases bpT φ 1<;>[(cases bpT ρ 2<;>[linarith;(cases bpT x2 0<;>linarith)]);(cases bpT x2 0<;>[(cases bpT ρ 2<;>[linarith;(rcases f104 with f104|f104|f104<;>[(cases bpT x1 2<;>linarith);linarith;linarith])]);linarith])])]);(cases bpT x1 1<;>[linarith;(cases bpT x2 0<;>linarith)]);(cases bpT x1 1<;>[linarith;(cases bpT x2 0<;>linarith)]);(cases bpT x1 1<;>[linarith;(cases bpT x2 0<;>linarith)]);(cases bpT x2 0<;>[(cases bpT ρ 2<;>[linarith;(rcases f104 with f104|f104|f104<;>[(cases bpT x1 2<;>linarith);linarith;linarith])]);(cases bpT τ 2<;>[(cases bpT x1 1<;>linarith);linarith])]);(cases bpT x2 0<;>[(cases bpT ρ 2<;>[linarith;(rcases f104 with f104|f104|f104<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT x2 (-3)<;>[(cases bpT xC 5<;>[linarith;(cases bpT x1 4<;>linarith)]);linarith])]);(cases bpT φ 2<;>[linarith;(cases bpT x2 (-2)<;>linarith)])])]);(cases bpT τ 2<;>[(cases bpT x1 1<;>linarith);linarith])])])])]
theorem bxSzero3k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=329741*((8*a+20*ρ-8*τ))+1362072*(H)+152961*(y)-1562068*(τ)+1414217*(ucQ76 2 τ)+1371561*(φ)+107903*(i)+426875*(m)-100359*((a%2))-7480163:=by
 have hL:=bxLzero3k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero3 s dv info lev)
 linarith only[hL]
theorem bxLzero3k4 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bxHzero4 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=1362072*H+2637928*a+107903*i+426875*m-100359*x0+1414217*xC+152961*y+6594820*ρ-4199996*τ+1371561*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f30,f31,⟨f33,f33_1⟩,f35,f36,f45,f48,⟨f111,_⟩,_,_,⟨gdv,_⟩,_,_,⟨g2,g2_1⟩,_,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-1362072*H-2637928*a-107903*i-426875*m+100359*x0-1414217*xC-152961*y-6594820*ρ+4199996*τ-1371561*φ-1:=by clear * - bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)]);linarith;(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)]);linarith;linarith;linarith;(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;(cases bpT τ 1<;>linarith);linarith;linarith;linarith;linarith;(cases bpT x4 0<;>[(cases bpT ρ 1<;>[linarith;(rcases f20 with f20|f20<;>linarith)]);linarith]);(cases bpT x3 1<;>[(cases bpT x4 (-1)<;>[(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>[linarith;(cases bpT x2 2<;>linarith)])]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>linarith);(rcases f20 with f20|f20<;>linarith)])]);linarith])])]);(rcases f30 with f30|f30|f30<;>[(rcases f20 with f20|f20<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x3 0<;>[(cases bpT y 1<;>[(cases bpT x4 1<;>linarith);(cases bpT ρ (-1)<;>[(cases bpT x4 2<;>[linarith;(cases bpT a 7<;>linarith)]);(cases bpT x0 1<;>[(cases bpT a 3<;>linarith);linarith])])]);linarith])])]);(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT x4 1<;>linarith);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)]);(cases bpT x4 0<;>linarith)])]);(rcases f20 with f20|f20<;>[(rcases f30 with f30|f30|f30<;>[(cases bpT y 1<;>[(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)]);(cases bpT x1 1<;>[(cases bpT ρ 0<;>[linarith;(cases bpT t 1<;>linarith)]);(cases bpT t 2<;>linarith)])]);linarith;(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)])]);(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)])])]
theorem bxSzero3k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=329741*((8*a+20*ρ-8*τ))+1362072*(H)+152961*(y)-1562068*(τ)+1414217*(ucQ76 2 τ)+1371561*(φ)+107903*(i)+426875*(m)-100359*((a%2))+0:=by
 have hL:=bxLzero3k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero4 s dv info lev)
 linarith only[hL]
theorem bxCzero2 {j:ℕ} (lev:j=0) :
 uAC676 ⟨329741,1362072,0,152961,-1562068,1414217,1371561⟩ bxRzero2 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=bxSzero3k0 s div info lev
  norm_num [bxRzero2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSzero3k1 s div info lev
  norm_num [bxRzero2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSzero3k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [bxRzero2,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bxSzero3k3 s div info lev
  norm_num [bxRzero2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSzero3k4 s div info lev
  norm_num [bxRzero2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bxEzero2 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:bxRzero2.total
  ((⟨329741,1362072,0,152961,-1562068,1414217,1371561⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bxRzero2
   4199997 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bxRzero2,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
