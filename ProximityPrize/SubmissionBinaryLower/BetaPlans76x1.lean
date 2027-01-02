import ProximityPrize.SubmissionBinaryLower.BetaPlans76x0
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.bNL
open ubl (wY N)
open Og (aax)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl ucZ LG uzs uld Sf ucK
open BE (jS)
open KW (qJ)
open udj (three)
open udD (G_val)
open ucg (count)
open Ef (tM)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem bGD:
  oN 1048575 2576 5737 2577 = ![3321753,5704557152,0,5981653163379824,11558049324940664924,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGE:
  oN 1048575 2576 5737 5737 = ![11463493,39545700252,0,41466619304936244,166155423337745441364,0,0,0]:=by
 apply Iq 1048575 2576 5737 2577 1580 0 2576 0 2577 0 (0) (by decide) _ _ bGD
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGF:
  oN 1048575 2576 5737 5738 = ![11466069,39560478764,0,41482115679840044,166244326040568541964,0,0,0]:=by
 rw[show (5738:ℕ)=5737+1 by decide,Xp,bGE]
 decide+kernel
private theorem cR0:
  oN 1048575 2576 5737 8314 = ![14783957,61445820564,2850618344,64430532259854956,318898470378308738864,20999078418194646756,20026306106128,3672308666600]:=by
 apply Iq 1048575 2576 5737 5738 1288 1 2576 2 2574 2 (-2) (by decide) _ _ bGF
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem Vi:
  oN 1048575 2576 5737 8314 = ![14783957,61445820564,2850618344,64430532259854956,318898470378308738864,20999078418194646756,20026306106128,3672308666600]:=
 cR0
private theorem bGA:
  oN 1048575 2575 5733 2576 = ![3319176,5697918800,0,5974692356750600,11540118287063783900,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGB:
  oN 1048575 2575 5733 5734 = ![11452605,39488250370,0,41406378813006475,165828939592496050250,0,0,0]:=by
 apply Iq 1048575 2575 5733 2576 1579 0 2575 0 2576 0 (0) (by decide) _ _ bGA
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGC:
  oN 1048575 2575 5733 8308 = ![14767917,61342234522,2847300456,64321914553904275,318164907959146818950,20961201964083681300,19990184262048,3666610747800]:=by
 apply Iq 1048575 2575 5733 5734 1287 1 2574 2 2574 2 (-2) (by decide) _ _ bGB
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem b0v:
  oN 1048575 2575 5733 8309 = ![14767917,61342234522,2847300456,64321914553904275,318164907959146818950,20961201964083681300,19990184262048,3666610747800]:=by
 rw[show (8309:ℕ)=8308+1 by decide,Xp,bGC]
 decide+kernel
theorem VA:
  oN 1048575 2575 5733 8309 = ![14767917,61342234522,2847300456,64321914553904275,318164907959146818950,20961201964083681300,19990184262048,3666610747800]:=
 b0v
private abbrev cfg:aaK.qZ :=
 ⟨1815,2576,952,289,239,5737,16041,17362994085,243045999,764714694,764822886,5939915999411919616,
  ⟨true,755,10583067853,105,158,427688,7765764209,18346734910,0,0⟩,⟨true,755,10583067853,105,158,427688,7765764209,32811669408,0,0⟩,
  14783957,61445820564,2850618344,64430532259854956,318898470378308738864,20999078418194646756,20026306106128,3672308666600,14767917,61342234522,2847300456,64321914553904275,318164907959146818950,20961201964083681300,19990184262048,3666610747800,3551912,50208104436,5229163380,11920839893445,5235480635,11938309389160,5241802280,11955796482190,5243450300,11962034787230,13372642045,38135369296220,13398357192,38231170087588,7258999880,17799735365450,7233902676,17721902276925,6882995080,16673049583450,6866090154,16620737554953,6873485060,16642720881865⟩
private theorem cert:aaK.Cert cfg :=
 ⟨Vi,VA,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)⟩
abbrev an8{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(tau:ℕ)(marks:Bool:=true):Prop:=
 cfg.an8 f tau marks
abbrev ajm{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(marks:Bool:=true):Prop:=
 cfg.ajm f d marks
theorem uzX{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)(f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF)(height:mixed q f.F<=42*q)(cap: ∀ i,f.k i<=3)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:an8 f d.natDegree marks):ajm f d marks:=
 aaK.uzX cert hq f wfLo height cap d red pass
private theorem Xj:cfg.agN 8716803975 2576 8711561100 2575 9352385637 (-1904) (-1326) 478=true:=by decide+kernel
private theorem acz:cfg.DN 1 5 0 (-3008489034329991003082) 11293181728366208 18886810732228380 9218336113484340 (-9887192670670116) (-443424345476130) 420283753317334 2057954304302300 (-2537215824622360)=true:=by decide+kernel
private theorem acA:cfg.DN 1 42 0 (-3009256774765793230108) 11293181181953279 18887049123827262 9218574972884952 (-9886785867827576) (-443185018598648) 419961061494246 2057954304302300 (-2537321174739232)=true:=by decide+kernel
private theorem acB:cfg.DN 1 42 37 (-3009555799465931185620) 11293075831836407 18887282862401086 9218808711458776 (-9886623085606520) (-442951280024824) 419902381327078 2057954304302300 (-2537110351743632)=true:=by decide+kernel
private theorem acC:cfg.DN 2 10 0 (-6016978064725912362608) 22586363441964499 37773621439758842 18436672214914052 (-19774385328410902) (-886848690372378) 840567506084968 4115908605913460 (-5074431645926832)=true:=by decide+kernel
private theorem acD:cfg.DN 2 84 0 (-6018513545597516816660) 22586362349138641 37774098222956606 18437149933715276 (-19773571722725822) (-886370036617414) 839922122438792 4115908605913460 (-5074642346160576)=true:=by decide+kernel
private theorem acE:cfg.DN 2 84 74 (-6019111594997792727684) 22586151648904897 37774565700104254 18437617410862924 (-19773246158283710) (-885902559469766) 839804762104456 4115908605913460 (-5074220700169376)=true:=by decide+kernel
theorem iic(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+286389999999)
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
  (hGeoLo:264964<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (hB2:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+215806*f+853750*r₄)
  (hB3:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+215806*f+853750*r₄):
  cfg.ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
  ·rw [aaK.CI acA];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
  ·rw [aaK.CI acB];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
  ·rw [aaK.CI acD];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
  ·rw [aaK.CI acE];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB2,hB3]
theorem il7(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+286389999999)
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
  (hGeoLo:264964<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (new1hX1:3936928*n₃+271000*E+979588*tau+1053202355840<=4000250*t+6291493*n₀+3014740*n₁+56791*(n₁+E)+449342*r₄)
  (hCall79_0:3936928*n₃+279000*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+56791*(n₁+E)+224671*(2*r₄))
  (hCall79_1:393693*n₃+728414*E+850122*tau+1101014800000<=4000000*t+11839362*n₀+5727531*n₁+215806*f+853750*r₄)
  (xpxo2:393693*n₃+38338*E+1157192*tau+1101015062144<=4000000*t+11839362*n₀+2946117*n₁+215806*f+853750*r₄)
  (xpxo4:393693*n₃+0*E+0*tau+1369567696512<=4000000*t+6775600*n₀+4163400*n₁+215806*f+853750*r₄):
  cfg.ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[xpxo2,xpxo4,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[xpxo2,xpxo4,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[xpxo2,xpxo4,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1]
  ·rw [aaK.CI acA];linarith only[xpxo2,xpxo4,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1]
  ·rw [aaK.CI acB];linarith only[xpxo2,xpxo4,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[xpxo2,xpxo4,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1]
  ·rw [aaK.CI acD];linarith only[xpxo2,xpxo4,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1]
  ·rw [aaK.CI acE];linarith only[xpxo2,xpxo4,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,new1hX1,hCall79_0,hCall79_1]
theorem iid(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+286389999999)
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
  (hGeoLo:264964<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (hB0:393693*n₃+38338*E+763068*tau+1101014013568<=4000000*t+6350769*n₀+2779489*n₁+11358*f+44934*r₄)
  (hB1:393693*n₃+38338*E+1689698*tau+1101014800000<=4000000*t+7440737*n₀+5727531*n₁+215806*f+853750*r₄)
  (xpflat:3936928*n₃+280376*E+989188*tau+1050266343040<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄):
  cfg.ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[xpflat,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[xpflat,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[xpflat,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
  ·rw [aaK.CI acA];linarith only[xpflat,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
  ·rw [aaK.CI acB];linarith only[xpflat,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[xpflat,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
  ·rw [aaK.CI acD];linarith only[xpflat,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
  ·rw [aaK.CI acE];linarith only[xpflat,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB1]
theorem ip8(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+286389999999)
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
  (hGeoLo:264964<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (hB0:393693*n₃+728414*E+1782685*tau+1101015586432<=4000000*t+7271588*n₀+4827139*n₁+11358*f+44934*r₄)
  (hJ1Pair79:7480163*n₃+38338*E+100359*tau+1101014275712<=4000000*t+5530656*n₀+1514610*n₁+215806*f+853750*r₄):
  cfg.ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79]
  ·rw [aaK.CI acA];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79]
  ·rw [aaK.CI acB];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79]
  ·rw [aaK.CI acD];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79]
  ·rw [aaK.CI acE];linarith only[hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hJ1Pair79]
theorem iib(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+286389999999)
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
  (hGeoLo:264964<=t+4*n₀+2*n₁-2*n₃)
  (hE:0<=E)
  (ht0:0<=t)
  (hB0:7092643*n₃+728414*E+1038170*tau+1048580232832<=4000000*t+6220307*n₀+3110141*n₁+215806*f+853750*r₄)
  (hB3:393693*n₃+728414*E+314632*tau+1048580494976<=4000000*t+5093669*n₀+2177929*n₁+11358*f+853750*r₄)
  (xpbd1:4364467*n₃+38338*E+1088896*tau+1048580494976<=4000000*t+5816317*n₀+2909609*n₁+215806*f+853750*r₄)
  (xpbd2:393693*n₃+728414*E+1906817*tau+1048580757120<=4000000*t+6939399*n₀+4130270*n₁+215806*f+44934*r₄)
  (xpxd8:3609570*n₃+0*E+1051993*tau+1048583116416<=4000000*t+5783662*n₀+2870031*n₁+0*f+0*r₄)
  (xpxd0:4477129*n₃+728414*E+1015240*tau+1048580232832<=4000000*t+5761439*n₀+2880727*n₁+215806*f+44934*r₄):
  cfg.ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[xpbd1,xpbd2,xpxd8,xpxd0,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[xpbd1,xpbd2,xpxd8,xpxd0,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[xpbd1,xpbd2,xpxd8,xpxd0,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
  ·rw [aaK.CI acA];linarith only[xpbd1,xpbd2,xpxd8,xpxd0,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
  ·rw [aaK.CI acB];linarith only[xpbd1,xpbd2,xpxd8,xpxd0,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[xpbd1,xpbd2,xpxd8,xpxd0,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
  ·rw [aaK.CI acD];linarith only[xpbd1,xpbd2,xpxd8,xpxd0,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
  ·rw [aaK.CI acE];linarith only[xpbd1,xpbd2,xpxd8,xpxd0,hfhi,hNo,hSites,hMark,hGeo,hn0,hn1,hn3,hr,htau0,hCap,hFourthCount,hLegacy,hGeoLo,hE,ht0,hB0,hB3]
theorem uzB{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5677590)
  (height:mixed q f.F<=42*q)(den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3)(ev:tM f+3*(three f).card<=299640)
  (smallOnes:count f.k 1<=262535)(S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (fy8:ajm f den marks):
  PC u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-acI q-acH q):=
 aaK.btk cert 86001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap fy8
end ProximityPrize.SubmissionBinaryLower.ufn.bNL
namespace ProximityPrize.SubmissionBinaryLower.ufn.dtU
open ubl (wY N)
open Og (aax)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl ucZ LG uzs uld Sf ucK
open BE (jS)
open KW (qJ)
open udj (three)
open udD (G_val)
open ucg (count)
open Ef (tM)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem bGD:
  oN 1048575 2708 5516 2709 = ![3670695,6626828040,0,6948722898628980,14114593387840115625,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGE:
  oN 1048575 2708 5516 5517 = ![11276163,37904315892,0,39745504427137224,154231445650044361209,0,0,0]:=by
 apply Iq 1048575 2708 5516 2709 1404 0 2708 0 2709 0 (0) (by decide) _ _ bGD
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGF:
  oN 1048575 2708 5516 8225 = ![14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056]:=by
 apply Iq 1048575 2708 5516 5517 1354 1 2707 2 2707 2 (-2) (by decide) _ _ bGE
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem Vi:
  oN 1048575 2708 5516 8225 = ![14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056]:=
 bGF
private theorem bGA:
  oN 1048575 2707 5512 2708 = ![3667986,6619492068,0,6941030585457066,14093762603770572513,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGB:
  oN 1048575 2707 5512 5512 = ![11259816,37818118154,0,39655119659940218,153748111805605708575,0,0,0]:=by
 apply Iq 1048575 2707 5512 2708 1402 0 2707 0 2708 0 (0) (by decide) _ _ bGA
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGC:
  oN 1048575 2707 5512 5513 = ![11262523,37833039138,0,39670765427075447,153834351274055090823,0,0,0]:=by
 rw[show (5513:ℕ)=5512+1 by decide,Xp,bGB]
 decide+kernel
private theorem b0v:
  oN 1048575 2707 5512 8219 = ![14926447,61336499591,3307911365,64315899859418410,313492816634747611650,23814484369618108771,22711290165311,4478082721431]:=by
 apply Iq 1048575 2707 5512 5513 1353 1 2707 2 2705 2 (-2) (by decide) _ _ bGC
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem dAc:
  oN 1048575 2707 5512 8220 = ![14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280]:=by
 rw[show (8220:ℕ)=8219+1 by decide,Xp,b0v]
 decide+kernel
theorem VA:
  oN 1048575 2707 5512 8220 = ![14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280]:=
 dAc
private abbrev cfg:aaK.qZ :=
 ⟨1743,2708,972,866,103,5516,16348,17864441093,242157999,767505369,767619105,5939915999411919616,
  ⟨true,753,11208989596,102,158,427688,7737450647,18944343091,0,0⟩,⟨true,753,11208989596,102,158,427688,7737450647,34021043508,0,0⟩,
  14942795,61441038708,3311580704,64425516934431002,314222925328647301260,23856530688370460603,22751388707320,4484709544056,14926448,61336507810,3307914072,64315908477653628,313492887468022868392,23814507699180843897,22711312414144,4478090049280,3660552,52798660110,4985959368,11469530788833,4992193115,11486768656636,4998431312,11504024175364,4999951208,11509905159620,13297726057,38289145493579,13323480534,38385579743231,12183312525,34315292209830,12148521803,34189652055988,5666692044,13384603863696,5651588010,13339646970585,5658285360,13358759321895⟩
private theorem cert:aaK.Cert cfg :=
 ⟨Vi,VA,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel),
  lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)⟩
abbrev an8{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(tau:ℕ)(marks:Bool:=true):Prop:=
 cfg.an8 f tau marks
abbrev ajm{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(marks:Bool:=true):Prop:=
 cfg.ajm f d marks
theorem uzX{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)(f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF)(height:mixed q f.F<=42*q)(cap: ∀ i,f.k i<=3)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:an8 f d.natDegree marks):ajm f d marks:=
 aaK.uzX cert hq f wfLo height cap d red pass
private theorem Xj:cfg.agN 8623480800 2708 8618237925 2707 9223667093 (-1944) (-212) 206=true:=by decide+kernel
private theorem acz:cfg.DN 1 5 0 (-3029603636185450783246) 11456067583885710 18429060697654010 8853395877837656 (-10911515697227144) (-715438179532048) 255625159837166 888872529168840 (-2814136213091024)=true:=by decide+kernel
private theorem acA:cfg.DN 1 42 0 (-3030494206773570391690) 11456067031607134 18429334761249780 8853670403060004 (-10910814193834076) (-715163193012422) 255504564751338 888872529168840 (-2814258605911688)=true:=by decide+kernel
private theorem acB:cfg.DN 1 42 37 (-3030832378526603375336) 11455944638786470 18429598494756276 8853934136566500 (-10910785432772668) (-714899459505926) 255476617682234 888872529168840 (-2814013684604976)=true:=by decide+kernel
private theorem acC:cfg.DN 2 10 0 (-6059207268423628185024) 22912135152844972 36858121371296322 17706791744140008 (-21823031380237338) (-1430876358131906) 511250319341230 1777745057179548 (-5628272422515416)=true:=by decide+kernel
private theorem acD:cfg.DN 2 84 0 (-6060988409599867401912) 22912134048287820 36858669498487862 17707340794584704 (-21821628373451202) (-1430326385092654) 511009129169574 1777745057179548 (-5628517208156744)=true:=by decide+kernel
private theorem acE:cfg.DN 2 84 74 (-6061664753105933369204) 22911889262646492 36859196965500854 17707868261597696 (-21821570851328386) (-1429798918079662) 510953235031366 1777745057179548 (-5628027365543320)=true:=by decide+kernel
theorem iAf(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+286389999999)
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
  cfg.ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5]
  ·rw [aaK.CI acA];linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5]
  ·rw [aaK.CI acB];linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5]
  ·rw [aaK.CI acD];linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5]
  ·rw [aaK.CI acE];linarith only[hr_le,hfhi,hNo,hMark,hSites79,hn0,hn3,hE,hf,hr,htau0,hBPfour1,hBPfour2,hBPfour3,hBPfour4,hBPfour5]
theorem uzB{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5677590)
  (height:mixed q f.F<=42*q)(den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3)(ev:tM f+3*(three f).card<=299640)
  (smallOnes:count f.k 1<=262535)(S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (fy8:ajm f den marks):
  PC u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-acI q-acH q):=
 aaK.btk cert 86001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap fy8
end ProximityPrize.SubmissionBinaryLower.ufn.dtU
