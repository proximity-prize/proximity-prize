import ProximityPrize.SubmissionBinaryLower.BetaPlans76x0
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
  affineMoments 1048575 2576 5148 2577 = ![3321753,5704557152,0,5981653163379824,11558049324940664924,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2576 5148 5149 = ![9948511,31300410570,0,32820816627551238,119054871615863410656,0,0,0]:=by
 apply udB 1048575 2576 5148 2577 1286 0 2576 0 2577 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2576 5148 7725 = ![13266399,51231517626,2850619632,53720071510876350,245882752286918728900,19238516531697641668,18347301851312,3672311985776]:=by
 apply udB 1048575 2576 5148 5149 1288 1 2575 2 2575 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2576 5148 7725 = ![13266399,51231517626,2850619632,53720071510876350,245882752286918728900,19238516531697641668,18347301851312,3672311985776]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2575 5144 2576 = ![3319176,5697918800,0,5974692356750600,11540118287063783900,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2575 5144 5144 = ![9933060,31224204740,0,32740909122563600,118655561344630985000,0,0,0]:=by
 apply udB 1048575 2575 5144 2576 1284 0 2575 0 2576 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2575 5144 5145 = ![9935635,31237450540,0,32754798333984575,118727007448180480400,0,0,0]:=by
 rw[show (5145:ℕ)=5144+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2575 5144 7719 = ![13250947,51138714637,2847299169,53622760643210750,245274473957454755150,19202668390614830550,18313114359111,3666607433775]:=by
 apply udB 1048575 2575 5144 5145 1287 1 2575 2 2573 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 2575 5144 7720 = ![13250948,51138722356,2847301744,53622768737158600,245274536434638209300,19202689232530544300,18313134235536,3666614064400]:=by
 rw[show (7720:ℕ)=7719+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2575 5144 7720 = ![13250948,51138722356,2847301744,53622768737158600,245274536434638209300,19202689232530544300,18313134235536,3666614064400]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1611,2576,965,883,239,5148,15452,16844297783,230938799,654786677,654894869,5939900000000000000,
  ⟨true,883,11229375147,96,136,428109,9069232813,20296510808,0,0⟩,⟨true,883,11229375147,96,136,428109,9069232813,36059485913,0,0⟩,
  13266399,51231517626,2850619632,53720071510876350,245882752286918728900,19238516531697641668,18347301851312,3672311985776,
  13250948,51138722356,2847301744,53622768737158600,245274536434638209300,19202689232530544300,18313134235536,3666614064400,
  3413205,46556525360,
  4030802440,8710033022390,4036245045,8724129899835,4041691836,8738242275945,4042990302,8742980811201,11379257175,31120667699550,11402475952,31203231147676,10603191120,28487115691800,10571495116,28377892119605,5467545500,12585534671825,5452885900,12542812147250,5459357400,12560903872650⟩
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
private theorem _aw : cfg.checkAW 8099193300 2576 8093950425 2575 8805817399 (-1930) (-164) 478 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2274563055827289101836) 8676493016293648 13650041031328786 6517096941248320 (-8290853593503696) (-610365305803120) 303211485791274 1762122620632920 (-2172488930389008) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2275362734723095273224) 8676492526008572 13650288399757112 6517344712739180 (-8290223587073874) (-610117131559490) 302907190874642 1762122620632920 (-2172594280553536) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2275670480674683173952) 8676387175844044 13650525330139192 6517581643121260 (-8290203454129490) (-609880201177410) 302848510707474 1762122620632920 (-2172383457462624) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-4549126108180897996398) 17352986019336348 27300082041810970 13034193872543620 (-16581707174345384) (-1220730610674050) 606422971119366 3524245238574700 (-4344977857460128) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-4550725465972510339174) 17352985038766196 27300576778667622 13034689415525340 (-16580447161485740) (-1220234262186790) 605814381286102 3524245238574700 (-4345188557789184) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-4551340957875686140630) 17352774338437140 27301050639431782 13035163276289500 (-16580406895596972) (-1219760401422630) 605697020951766 3524245238574700 (-4344766911607360) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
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
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840≤4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hGeo,hn0,hn1,hFourthCount,hLegacy])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hGeo,hn0,hn1,hFourthCount,hLegacy])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hMark,hGeo,hn0,hn3,hr,htau0,hCap,hLegacy]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hMark,hGeo,hn0,hn3,hr,htau0,hCap,hLegacy]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hMark,hGeo,hn0,hn3,hr,htau0,hCap,hLegacy]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hMark,hGeo,hn0,hn3,hr,htau0,hCap,hLegacy]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hMark,hGeo,hn0,hn3,hr,htau0,hCap,hLegacy]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hMark,hGeo,hn0,hn3,hr,htau0,hCap,hLegacy]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 81301 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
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
 ⟨1743,2708,972,866,103,5516,16348,17828425543,229430399,659071935,659185671,5939900000000000000,
  ⟨true,877,10866842478,105,138,428107,9010165779,19874911105,0,0⟩,⟨true,877,10866842478,105,138,428107,9010165779,35245821901,0,0⟩,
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
private theorem _aw : cfg.checkAW 8623480800 2708 8618237925 2707 9225058007 (-1944) (-212) 206 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2586601772761085553658) 9837541569823278 15825389827343078 7602583252883720 (-9369922987720844) (-614357616691588) 219505766104898 763292299383552 (-2416550714116736) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2587491575177201903638) 9837541017544702 15825663890938848 7602857778106068 (-9369221484327776) (-614082630171962) 219385171019070 763292299383552 (-2416673106937400) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2587829935629116808260) 9837418624724038 15825927624445344 7603121511612564 (-9369192723266368) (-613818896665466) 219357223949966 763292299383552 (-2416428185630688) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5173203541597634997006) 19675083124720108 31650779630674458 15205166494232136 (-18739845961224738) (-1228715232450986) 439011531876694 1526584597608972 (-4833101424566840) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5174983146429867696966) 19675082020162956 31651327757865998 15205715544676832 (-18738442954438602) (-1228165259411734) 438770341705038 1526584597608972 (-4833346210208168) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5175659867333697506210) 19674837234521628 31651855224878990 15206243011689824 (-18738385432315786) (-1227637792398742) 438714447566830 1526584597608972 (-4832856367594744) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+317460≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (htau0:0≤tau)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hInvoice])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hInvoice])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGlo,hn3,hE,hf,hr,htau0,hInvoice,hTilt]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGlo,hn3,hE,hf,hr,htau0,hInvoice,hTilt]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGlo,hn3,hE,hf,hr,htau0,hInvoice,hTilt]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGlo,hn3,hE,hf,hr,htau0,hInvoice,hTilt]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGlo,hn3,hE,hf,hr,htau0,hInvoice,hTilt]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGlo,hn3,hE,hf,hr,htau0,hInvoice,hTilt]
theorem paidExceptional76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hElo,hInvoice])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGeo,hn0,hn1,hElo,hInvoice])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGeo,hn0,hn1,hn3,hf,hr,hElo,hInvoice]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 81301 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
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
  affineMoments 1048575 2834 5622 2835 = ![4020030,7595176680,0,7964108589642660,16929703834432884495,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2834 5622 5623 = ![11922616,41011262278,0,43003369349576446,170460732340540612873,0,0,0]:=by
 apply udB 1048575 2834 5622 2835 1394 0 2834 0 2835 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2834 5622 8457 = ![15938394,67383546645,3795580451,70656679842559764,353943505912498354365,28015861980405527696,26718041196327,5379287900805]:=by
 apply udB 1048575 2834 5622 5623 1417 1 2833 2 2833 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2834 5622 8457 = ![15938394,67383546645,3795580451,70656679842559764,353943505912498354365,28015861980405527696,26718041196327,5379287900805]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2833 5618 2834 = ![4017195,7587142290,0,7955683933165605,16905828357976910625,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2833 5618 5618 = ![11905659,40919847618,0,42907514250435717,169937346739397755713,0,0,0]:=by
 apply udB 1048575 2833 5618 2834 1392 0 2833 0 2834 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2833 5618 5619 = ![11908492,40935763412,0,42924203150117739,170031104977811355309,0,0,0]:=by
 rw[show (5619:ℕ)=5618+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2833 5618 8451 = ![15921436,67272044644,3791561840,70539761663848571,353143617577378097825,27968304869426928340,26672687146912,5371692729792]:=by
 apply udB 1048575 2833 5618 5619 1416 1 2833 2 2831 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 2833 5618 8452 = ![15921437,67272053095,3791564673,70539770525353063,353143692465952559717,27968329974069154176,26672711088595,5371700755681]:=by
 rw[show (8452:ℕ)=8451+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2833 5618 8452 = ![15921437,67272053095,3791564673,70539770525353063,353143692465952559717,27968329974069154176,26672711088595,5371700755681]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1746,2834,1088,705,133,5622,16958,18391640223,186337999,811063063,811182091,5939900000000000000,
  ⟨true,713,10898665928,108,167,428078,7321902539,18218471315,0,0⟩,⟨true,713,10898665928,108,167,428078,7321902539,32777075015,0,0⟩,
  15938394,67383546645,3795580451,70656679842559764,353943505912498354365,28015861980405527696,26718041196327,5379287900805,
  15921437,67272053095,3791564673,70539770525353063,353143692465952559717,27968329974069154176,26672711088595,5371700755681,
  4217088,63128118240,
  5196400600,12275262367460,5202867570,12293545823085,5209339119,12311847750396,5210864250,12317944207380,15154215608,45598797415732,15182318970,45708742743300,10972988110,30495564130045,10940153208,30379580948820,6113025860,14922234363050,6097085378,14873323366252,6104170133,14894160421345⟩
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
private theorem _aw : cfg.checkAW 8866750200 2834 8861507325 2833 9720458191 (-2176) (-766) 266 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3379943338188478085939) 12913222124842688 20026890647070586 9529258594108426 (-11369382557683480) (-960945780302784) 344495580864358 1280217626992416 (-3257022836739425) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3381036616034005957359) 12913221535749519 20027229092022036 9529597517954502 (-11368637571606326) (-960606377900928) 344322978236132 1280217626992416 (-3257163124632326) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3381457745885299756604) 12913081247856618 20027552410340372 9529920836272838 (-11368523756426250) (-960283059582592) 344283454949056 1280217626992416 (-3256882400262738) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6759886672209727978622) 25826444233763939 40053781269448966 19058517176467744 (-22738765101348994) (-1921891559420736) 688991161303914 2560435252406388 (-6514045669463072) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6762073227900783721462) 25826443055577601 40054458159351866 19059195024159896 (-22737275129194686) (-1921212754617024) 688645956047462 2560435252406388 (-6514326245248874) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6762915487603371319952) 25826162479791799 40055104795988538 19059841660796568 (-22737047498834534) (-1920566117980352) 688566909473310 2560435252406388 (-6513764796509698) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+294160≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+301160)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hr:0≤r₄)
  (hEhi:E≤0+8000)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344≤4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hn0,hn1,hEhi,hDen])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hMark,hGlo,hn0,hn1,hEhi,hDen])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hG,hn0,hn3,hE,hr,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hG,hn0,hn3,hE,hr,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hG,hn0,hn3,hE,hr,hInvoice,hTilt,hDen]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hG,hn0,hn3,hE,hr,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hG,hn0,hn3,hE,hr,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hG,hn0,hn3,hE,hr,hInvoice,hTilt,hDen]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2834:ℤ)*G_val f.WF f.k (Az z)+2*(133:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤186337999+1)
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
 ⟨1654,2718,1066,901,79,5307,16179,17616171903,183779999,822329578,822443734,5939900000000000000,
  ⟨true,703,10636121842,106,169,428076,7221680276,17855704966,0,0⟩,⟨true,703,10636121842,106,169,428076,7221680276,32101651970,0,0⟩,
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
private theorem _aw : cfg.checkAW 8414814375 2718 8409571500 2717 9356448623 (-2132) (-330) 158 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3099484913194161697364) 11852688199385748 18344909000730188 8702956941922586 (-11137286417734230) (-931806345300904) 218515157234660 726817643058308 (-3037466799196464) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3100459781331480038168) 11852687666081808 18345214554144988 8703262929170008 (-11136548955896860) (-931499924544314) 218427758377152 726817643058308 (-3037590553134870) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3100848076127828010257) 11852563912143402 18345505932866596 8703554307891616 (-11136503855062840) (-931208545822706) 218406164644500 726817643058308 (-3037342908588864) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6198969822619234427326) 23705376384357876 36689817979151866 17405913873261868 (-22274572821924796) (-1863612689468648) 437030314203564 1453635285232764 (-6074933594699166) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6200919558893871108934) 23705375317749996 36690429085981466 17406525847756712 (-22273097898250056) (-1862999847955468) 436855516488548 1453635285232764 (-6075181102575978) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6201696148486567053112) 23705127809873184 36691011843424682 17407108605199928 (-22273007696582016) (-1862417090512252) 436812329023244 1453635285232764 (-6074685813483966) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+294160≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+301160)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hr:0≤r₄)
  (hElo:0+8000≤E)
  (hEhi:E≤0+45000)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+1048566601344≤4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hn0,hn1,hEhi,hDen])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hn0,hn1,hEhi,hDen])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hG,hn0,hn3,hr,hElo,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hG,hn0,hn3,hr,hElo,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hG,hn0,hn3,hr,hElo,hInvoice,hTilt,hDen]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hG,hn0,hn3,hr,hElo,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hG,hn0,hn3,hr,hElo,hInvoice,hTilt,hDen]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hG,hn0,hn3,hr,hElo,hInvoice,hTilt,hDen]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2718:ℤ)*G_val f.WF f.k (Az z)+2*(79:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤183779999+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund176

