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
  affineMoments 1048575 2576 5747 2577 = ![3321753,5704557152,0,5981653163379824,11558049324940664924,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufcStep1:
  affineMoments 1048575 2576 5747 5747 = ![11489258,39693630002,0,41621734709363614,167046018670202575904,0,0,0]:=by
 apply udB 1048575 2576 5747 2577 1585 0 2576 0 2577 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufcStep2:
  affineMoments 1048575 2576 5747 5748 = ![11491834,39708434274,0,41637258095559414,167135231570669838504,0,0,0]:=by
 rw[show (5748:ℕ)=5747+1 by decide,momentsNext,ufcStep1]
 decide+kernel
private theorem ufcStep3:
  affineMoments 1048575 2576 5747 8324 = ![14809722,61626954954,2850618344,64620465219670326,320248692202430494524,21028969289495244756,20054812289568,3672308666600]:=by
 apply udB 1048575 2576 5747 5748 1288 1 2576 2 2574 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufc:
  affineMoments 1048575 2576 5747 8324 = ![14809722,61626954954,2850618344,64620465219670326,320248692202430494524,21028969289495244756,20054812289568,3672308666600]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2575 5743 2576 = ![3319176,5697918800,0,5974692356750600,11540118287063783900,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufaStep1:
  affineMoments 1048575 2575 5743 5744 = ![11478360,39636045440,0,41561352995378600,166718259175881507500,0,0,0]:=by
 apply udB 1048575 2575 5743 2576 1584 0 2575 0 2576 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufaStep2:
  affineMoments 1048575 2575 5743 8318 = ![14793672,61523182712,2847300456,64511652269080400,319512885949591128200,20991058044840183300,20018657266608,3666610747800]:=by
 apply udB 1048575 2575 5743 5744 1287 1 2574 2 2574 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufaStep3:
  affineMoments 1048575 2575 5743 8319 = ![14793672,61523182712,2847300456,64511652269080400,319512885949591128200,20991058044840183300,20018657266608,3666610747800]:=by
 rw[show (8319:ℕ)=8318+1 by decide,momentsNext,ufaStep2]
 decide+kernel
theorem ufa:
  affineMoments 1048575 2575 5743 8319 = ![14793672,61523182712,2847300456,64511652269080400,319512885949591128200,20991058044840183300,20018657266608,3666610747800]:=
 ufaStep3
private abbrev cfg:BP76Core.Cfg :=
 ⟨1815,2576,952,289,239,5747,16051,17357384347,243045999,762933803,763041995,5939915999411919616,
  ⟨true,757,10285831510,108,158,427768,7783894357,18067628715,0,0⟩,⟨true,757,10285831510,108,158,427768,7783894357,32244391933,0,0⟩,
  14809722,61626954954,2850618344,64620465219670326,320248692202430494524,21028969289495244756,20054812289568,3672308666600,14793672,61523182712,2847300456,64511652269080400,319512885949591128200,20991058044840183300,20018657266608,3666610747800,3561432,50360867116,5229163380,11920839893445,5235480635,11938309389160,5241802280,11955796482190,5243450300,11962034787230,13372642045,38135369296220,13398357192,38231170087588,7258999880,17799735365450,7233902676,17721902276925,6882995080,16673049583450,6866090154,16620737554953,6873485060,16642720881865⟩
private theorem cert:BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)⟩
abbrev AffinePassFor{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(tau:ℕ)(marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)(f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF)(height:mixed q f.F<=42*q)(cap: ∀ i,f.k i<=3)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw:cfg.checkAW 8727289725 2576 8722046850 2575 9352676037 (-1904) (-1326) 478=true:=by decide+kernel
private theorem _rm10:cfg.checkRM 1 5 0 (-3002977883777013465296) 11286530856937216 18842826481390482 9196868184017832 (-9859757169994576) (-442391589794228) 422951526390104 2053161677296560 (-2531306994565272)=true:=by decide+kernel
private theorem _rm11:cfg.checkRM 1 42 0 (-3003747384120366651032) 11286530309571352 18843064873341604 9197107043770684 (-9859349816003366) (-442152262564506) 422628792209046 2053161677296560 (-2531412344682144)=true:=by decide+kernel
private theorem _rm12:cfg.checkRM 1 42 37 (-3004045157220416036944) 11286424959454480 18843298611915428 9197340782344508 (-9859187033782310) (-441918523990682) 422570112041878 2053161677296560 (-2531201521686544)=true:=by decide+kernel
private theorem _rm20:cfg.checkRM 2 10 0 (-6005955763617997844206) 22573061699080760 37685652938083046 18393736355981036 (-19719514327065602) (-884783179008574) 845903052225728 4106323351901980 (-5062613985812656)=true:=by decide+kernel
private theorem _rm21:cfg.checkRM 2 84 0 (-6007494764304704215678) 22573060604349032 37686129721985290 18394214075486740 (-19718699619083182) (-884304524549130) 845257583863612 4106323351901980 (-5062824686046400)=true:=by decide+kernel
private theorem _rm22:cfg.checkRM 2 84 74 (-6008090310504802987502) 22572849904115288 37686597199132938 18394681552634388 (-19718374054641070) (-883837047401482) 845140223529276 4106323351901980 (-5062403040055200)=true:=by decide+kernel
theorem paidCell76Four(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285920999999)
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
  (hGeoLo:265204<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (hB2:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+215806*f+853750*r₄)
  (hB3:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+215806*f+853750*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm11];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm12];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm21];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm22];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
theorem paidCell76One(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285920999999)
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
  (hGeoLo:265204<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (new1hX1:3936928*n₃+271000*E+979588*tau+1053202355840<=4000250*t+6291493*n₀+3014740*n₁+56791*(n₁+E)+449342*r₄)
  (hCall79_0:3936928*n₃+279000*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+56791*(n₁+E)+224671*(2*r₄))
  (hCall79_1:393693*n₃+728414*E+850122*tau+1101014800000<=4000000*t+11839362*n₀+5727531*n₁+215806*f+853750*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1]
  ·rw [BP76Core.rawMargin_of_check _rm11];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1]
  ·rw [BP76Core.rawMargin_of_check _rm12];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1]
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1]
  ·rw [BP76Core.rawMargin_of_check _rm21];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1]
  ·rw [BP76Core.rawMargin_of_check _rm22];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1]
theorem paidCell76Zero(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285920999999)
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
  (hGeoLo:265204<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (hB0:393693*n₃+38338*E+763068*tau+1101014013568<=4000000*t+6350769*n₀+2779489*n₁+11358*f+44934*r₄)
  (hB1:393693*n₃+38338*E+1689698*tau+1101014800000<=4000000*t+7440737*n₀+5727531*n₁+215806*f+853750*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
  ·rw [BP76Core.rawMargin_of_check _rm11];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
  ·rw [BP76Core.rawMargin_of_check _rm12];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
  ·rw [BP76Core.rawMargin_of_check _rm21];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
  ·rw [BP76Core.rawMargin_of_check _rm22];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
theorem paidCell76J1(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285920999999)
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
  (hGeoLo:265204<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (hB0:393693*n₃+728414*E+1782685*tau+1101015586432<=4000000*t+7271588*n₀+4827139*n₁+11358*f+44934*r₄)
  (hJ1Pair79:7480163*n₃+38338*E+100359*tau+1101014275712<=4000000*t+5530656*n₀+1514610*n₁+215806*f+853750*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79]
  ·rw [BP76Core.rawMargin_of_check _rm11];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79]
  ·rw [BP76Core.rawMargin_of_check _rm12];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79]
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79]
  ·rw [BP76Core.rawMargin_of_check _rm21];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79]
  ·rw [BP76Core.rawMargin_of_check _rm22];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79]
theorem paidCell76Deep(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285920999999)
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
  (hGeoLo:265204<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (hB0:7092643*n₃+728414*E+1038170*tau+1048580232832<=4000000*t+6220307*n₀+3110141*n₁+215806*f+853750*r₄)
  (hB3:393693*n₃+728414*E+314632*tau+1048580494976<=4000000*t+5093669*n₀+2177929*n₁+11358*f+853750*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm11];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm12];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm21];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
  ·rw [BP76Core.rawMargin_of_check _rm22];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
theorem uzB{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5675552)
  (height:mixed q f.F<=42*q)(den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3)(ev:exceptionalCount f+3*(three f).card<=296265)
  (smallOnes:count f.k 1<=262535)(S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 86001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufcStep1:
  affineMoments 1048575 2708 5516 5517 = ![11276163,37904315892,0,39745504427137224,154231445650044361209,0,0,0]:=by
 apply udB 1048575 2708 5516 2709 1404 0 2708 0 2709 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufcStep2:
  affineMoments 1048575 2708 5516 8225 = ![14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056]:=by
 apply udB 1048575 2708 5516 5517 1354 1 2707 2 2707 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufc:
  affineMoments 1048575 2708 5516 8225 = ![14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2707 5512 2708 = ![3667986,6619492068,0,6941030585457066,14093762603770572513,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufaStep1:
  affineMoments 1048575 2707 5512 5512 = ![11259816,37818118154,0,39655119659940218,153748111805605708575,0,0,0]:=by
 apply udB 1048575 2707 5512 2708 1402 0 2707 0 2708 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufaStep2:
  affineMoments 1048575 2707 5512 5513 = ![11262523,37833039138,0,39670765427075447,153834351274055090823,0,0,0]:=by
 rw[show (5513:ℕ)=5512+1 by decide,momentsNext,ufaStep1]
 decide+kernel
private theorem ufaStep3:
  affineMoments 1048575 2707 5512 8219 = ![14926447,61336499591,3307911365,64315899859418410,313492816634747611650,23814484369618108771,22711290165311,4478082721431]:=by
 apply udB 1048575 2707 5512 5513 1353 1 2707 2 2705 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufaStep4:
  affineMoments 1048575 2707 5512 8220 = ![14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280]:=by
 rw[show (8220:ℕ)=8219+1 by decide,momentsNext,ufaStep3]
 decide+kernel
theorem ufa:
  affineMoments 1048575 2707 5512 8220 = ![14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280]:=
 ufaStep4
private abbrev cfg:BP76Core.Cfg :=
 ⟨1743,2708,972,866,103,5516,16348,17857252569,242157999,765717907,765831643,5939915999411919616,
  ⟨true,755,10113840301,113,159,427767,7755532799,17867275948,0,0⟩,⟨true,755,10113840301,113,159,427767,7755532799,31857868132,0,0⟩,
  14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056,14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280,3660552,52798660110,4985959368,11469530788833,4992193115,11486768656636,4998431312,11504024175364,4999951208,11509905159620,13297726057,38289145493579,13323480534,38385579743231,12183312525,34315292209830,12148521803,34189652055988,5666692044,13384603863696,5651588010,13339646970585,5658285360,13358759321895⟩
private theorem cert:BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel),
  ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)⟩
abbrev AffinePassFor{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(tau:ℕ)(marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)(f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF)(height:mixed q f.F<=42*q)(cap: ∀ i,f.k i<=3)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw:cfg.checkAW 8623480800 2708 8618237925 2707 9223945973 (-1944) (-212) 206=true:=by decide+kernel
private theorem _rm10:cfg.checkRM 1 5 0 (-3019057249224340817190) 11429387125290734 18386140699923534 8832776960279208 (-10886103439346244) (-713771925330268) 255029752670042 886802412227856 (-2807582247723040)=true:=by decide+kernel
private theorem _rm11:cfg.checkRM 1 42 0 (-3019947665793011150754) 11429386573012158 18386414763519304 8833051485501556 (-10885401935953176) (-713496938810642) 254909157584214 886802412227856 (-2807704640543704)=true:=by decide+kernel
private theorem _rm12:cfg.checkRM 1 42 37 (-3020285875380406424320) 11429264180191494 18386678497025800 8833315219008052 (-10885373174891768) (-713233205304146) 254881210515110 886802412227856 (-2807459719236992)=true:=by decide+kernel
private theorem _rm20:cfg.checkRM 2 10 0 (-6038114494505967104272) 22858774235655020 36772281375835370 17665553909023112 (-21772206864475538) (-1427543849728346) 510059505006982 1773604823297580 (-5615164491779448)=true:=by decide+kernel
private theorem _rm21:cfg.checkRM 2 84 0 (-6039895327643307771400) 22858773131097868 36772829503026910 17666102959467808 (-21770803857689402) (-1426993876689094) 509818314835326 1773604823297580 (-5615409277420776)=true:=by decide+kernel
private theorem _rm22:cfg.checkRM 2 84 74 (-6040571746818098318532) 22858528345456540 36773356970039902 17666630426480800 (-21770746335566586) (-1426466409676102) 509762420697118 1773604823297580 (-5614919434807352)=true:=by decide+kernel
theorem paidCell76(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285920999999)
  (hMark:f<=n₁+E)
  (hSites79:2*E<=t+tau)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (htau0:0<=tau)
  (hBPfour1:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour2:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour3:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour4:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄)
  (hBPfour5:393693*n₃+728414*E+886468*tau+1101014800000<=4000000*t+6042284*n₀+3540920*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10];linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5]
  ·rw [BP76Core.rawMargin_of_check _rm11];linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5]
  ·rw [BP76Core.rawMargin_of_check _rm12];linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5]
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20];linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5]
  ·rw [BP76Core.rawMargin_of_check _rm21];linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5]
  ·rw [BP76Core.rawMargin_of_check _rm22];linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5]
theorem uzB{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5675552)
  (height:mixed q f.F<=42*q)(den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3)(ev:exceptionalCount f+3*(three f).card<=296265)
  (smallOnes:count f.k 1<=262535)(S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 86001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstronghigh076
