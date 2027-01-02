import ProximityPrize.SubmissionBinaryLower.BetaPlans76x1
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.cQU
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
  oN 1048575 2827 7510 2828 = ![4000206,7539054908,0,7905260730628646,16763105379298043843,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGE:
  oN 1048575 2827 7510 7510 = ![17238561,75961493896,0,79651300983364957,412940525289533015093,0,0,0]:=by
 apply Iq 1048575 2827 7510 2828 2341 0 2827 0 2828 0 (0) (by decide) _ _ bGD
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGF:
  oN 1048575 2827 7510 7511 = ![17241388,75982724666,0,79673563034023156,413107713289976089583,0,0,0]:=by
 rw[show (7511:ℕ)=7510+1 by decide,Xp,bGE]
 decide+kernel
private theorem cR0:
  oN 1048575 2827 7510 10337 = ![21237352,109759940951,3767526645,115091500069006879,714349989846725511224,35253569424021661911,33620463401901,5326338297951]:=by
 apply Iq 1048575 2827 7510 7511 1413 1 2827 2 2825 2 (-2) (by decide) _ _ bGF
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem iPU:
  oN 1048575 2827 7510 10338 = ![21237353,109759951288,3767529472,115091510908123827,714350101890677402700,35253600066205273907,33620492624600,5326346289880]:=by
 rw[show (10338:ℕ)=10337+1 by decide,Xp,cR0]
 decide+kernel
theorem Vi:
  oN 1048575 2827 7510 10338 = ![21237353,109759951288,3767529472,115091510908123827,714350101890677402700,35253600066205273907,33620492624600,5326346289880]:=
 iPU
private theorem bGA:
  oN 1048575 2826 7506 2827 = ![3997378,7531060152,0,7896877633353324,16739406363300708549,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGB:
  oN 1048575 2826 7506 7507 = ![17225398,75873626652,0,79559165613204984,412299188713453283769,0,0,0]:=by
 apply Iq 1048575 2826 7506 2827 2340 0 2826 0 2827 0 (0) (by decide) _ _ bGA
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGC:
  oN 1048575 2826 7506 10333 = ![21218536,109609653987,3763533507,114933912952930146,713020492631789543859,35198450386359194118,33567897730443,5318815226901]:=by
 apply Iq 1048575 2826 7506 7507 1413 1 2825 2 2825 2 (-2) (by decide) _ _ bGB
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem VA:
  oN 1048575 2826 7506 10333 = ![21218536,109609653987,3763533507,114933912952930146,713020492631789543859,35198450386359194118,33567897730443,5318815226901]:=
 bGC
private abbrev cfg:aaK.qZ :=
 ⟨2320,2827,1175,269,78,7510,18818,19997577111,250141999,743042306,743161040,5939915999411919616,
  ⟨true,777,11226606539,114,155,427691,7991986919,19216496306,0,0⟩,⟨true,777,11226606539,114,155,427691,7991986919,34438085870,0,0⟩,
  21237353,109759951288,3767529472,115091510908123827,714350101890677402700,35253600066205273907,33620492624600,5326346289880,21218536,109609653987,3763533507,114933912952930146,713020492631789543859,35198450386359194118,33567897730443,5318815226901,5313350,87705420425,9674003786,26080674316719,9683247320,26111364192300,9692496000,26142079239540,9695188360,26153852929820,24304706845,82976606225157,24342559266,83146870691085,12373901120,35375831071945,12338556802,35246792335326,10432706427,28629175826724,10410528952,28551038853801,10420176877,28583730220848⟩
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
private theorem Xj:cfg.agN 10839119775 2827 10833876900 2826 11778900639 (-2350) (-1812) 156=true:=by decide+kernel
private theorem acz:cfg.DN 1 5 0 (-4279010447469455656607) 15766160224855885 27289527518753858 13545267993525618 (-13711637619761172) (-191344190673756) 296361151346390 673463825372520 (-2969137275064633)=true:=by decide+kernel
private theorem acA:cfg.DN 1 42 0 (-4280122572456925099025) 15766159439770053 27289875412844488 13545616572018568 (-13711063157992274) (-190994928159290) 296250536625836 673463825372520 (-2969276525804392)=true:=by decide+kernel
private theorem acB:cfg.DN 1 42 37 (-4280553627010081585639) 15766020189030294 27290222862001238 13545964021175318 (-13710795252514814) (-190647479002540) 296227471915856 673463825372520 (-2968997876474169)=true:=by decide+kernel
private theorem acC:cfg.DN 2 10 0 (-8558020889180252987957) 31532320428493234 54579055000780844 27090535968821724 (-27423275221068846) (-382688381089956) 592722302293888 1346927649838680 (-5938274546133301)=true:=by decide+kernel
private theorem acD:cfg.DN 2 84 0 (-8560245139155191872793) 31532318858321570 54579750788962104 27091233125807624 (-27422126297531050) (-381989856061024) 592501072852780 1346927649838680 (-5938553047612819)=true:=by decide+kernel
private theorem acE:cfg.DN 2 84 74 (-8561107248261504846021) 31532040356842052 54580445687275604 27091928024121124 (-27421590486576130) (-381294957747524) 592454943432820 1346927649838680 (-5937995748952373)=true:=by decide+kernel
theorem paid(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (v2:0<=n₀)
  (v3:0<=n₁)
  (v5:0<=E)
  (v6:0<=f)
  (v10:E+3*n₃<=299640)
  (v13:f<=45000)
  (v14:r₄<=n₁)
  (v22:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+286389999999)
  (v24:3936928*n₃+283376*E+1003588*tau+1047959475840<=4000000*t+6291243*n₀+3002490*n₁+56791*f+224671*r₄)
  (v31:393693*n₃+1369567696512<=4000000*t+6775600*n₀+4163400*n₁+107903*f+426875*r₄)
  (xphtau0:0<=tau)
  (xpmarkCount:f<=n₁+E)
  (xpgeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁):
  cfg.ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[xphtau0,xpmarkCount,xpgeo,v2,v3,v5,v6,v10,v13,v14,v22,v24,v31])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[xphtau0,xpmarkCount,xpgeo,v2,v3,v5,v6,v10,v13,v14,v22,v24,v31])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[xphtau0,xpmarkCount,xpgeo,v2,v3,v5,v6,v10,v13,v14,v22,v24,v31]
  ·rw [aaK.CI acA];linarith only[xphtau0,xpmarkCount,xpgeo,v2,v3,v5,v6,v10,v13,v14,v22,v24,v31]
  ·rw [aaK.CI acB];linarith only[xphtau0,xpmarkCount,xpgeo,v2,v3,v5,v6,v10,v13,v14,v22,v24,v31]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[xphtau0,xpmarkCount,xpgeo,v2,v3,v5,v6,v10,v13,v14,v22,v24,v31]
  ·rw [aaK.CI acD];linarith only[xphtau0,xpmarkCount,xpgeo,v2,v3,v5,v6,v10,v13,v14,v22,v24,v31]
  ·rw [aaK.CI acE];linarith only[xphtau0,xpmarkCount,xpgeo,v2,v3,v5,v6,v10,v13,v14,v22,v24,v31]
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
end ProximityPrize.SubmissionBinaryLower.ufn.cQU
namespace ProximityPrize.SubmissionBinaryLower.ufn.cQl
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
  oN 1048575 2702 5609 2703 = ![3654456,6582893408,0,6902654163846896,13989954326576696468,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGE:
  oN 1048575 2702 5609 5609 = ![11507921,39217967942,0,41122966835267734,161987697562905578549,0,0,0]:=by
 apply Iq 1048575 2702 5609 2703 1453 0 2702 0 2703 0 (0) (by decide) _ _ bGD
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGF:
  oN 1048575 2702 5609 5610 = ![11510623,39233123460,0,41138858528905533,162076834072519993140,0,0,0]:=by
 rw[show (5610:ℕ)=5609+1 by decide,Xp,bGE]
 decide+kernel
private theorem cR0:
  oN 1048575 2702 5609 8312 = ![15161025,62997848430,3289620152,66057948438732030,325856782203424544985,24008772826687730172,22896578206320,4445098773752]:=by
 apply Iq 1048575 2702 5609 5610 1351 1 2702 2 2700 2 (-2) (by decide) _ _ bGF
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem Vi:
  oN 1048575 2702 5609 8312 = ![15161025,62997848430,3289620152,66057948438732030,325856782203424544985,24008772826687730172,22896578206320,4445098773752]:=
 cR0
private theorem bGA:
  oN 1048575 2701 5605 2702 = ![3651753,6575589902,0,6894995893694699,13969261680625460174,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGB:
  oN 1048575 2701 5605 5606 = ![11496909,39160446074,0,41062650861327347,161665753398937285166,0,0,0]:=by
 apply Iq 1048575 2701 5605 2702 1452 0 2701 0 2702 0 (0) (by decide) _ _ bGA
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGC:
  oN 1048575 2701 5605 8306 = ![15144609,62891774324,3285969750,65946721812779297,325107596893236307091,23966625811410842175,22856383632600,4438523183850]:=by
 apply Iq 1048575 2701 5605 5606 1350 1 2700 2 2700 2 (-2) (by decide) _ _ bGB
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem b0v:
  oN 1048575 2701 5605 8307 = ![15144609,62891774324,3285969750,65946721812779297,325107596893236307091,23966625811410842175,22856383632600,4438523183850]:=by
 rw[show (8307:ℕ)=8306+1 by decide,Xp,bGC]
 decide+kernel
theorem VA:
  oN 1048575 2701 5605 8307 = ![15144609,62891774324,3285969750,65946721812779297,325107596893236307091,23966625811410842175,22856383632600,4438523183850]:=
 b0v
private abbrev cfg:aaK.qZ :=
 ⟨1741,2702,1051,354,127,5609,16417,17730644193,243801999,762341584,762455068,5939915999411919616,
  ⟨true,758,11125103516,102,157,427689,7789853821,18912860185,0,0⟩,⟨true,758,11125103516,102,157,427689,7789853821,33931875854,0,0⟩,
  15161025,62997848430,3289620152,66057948438732030,325856782203424544985,24008772826687730172,22896578206320,4445098773752,15144609,62891774324,3285969750,65946721812779297,325107596893236307091,23966625811410842175,22856383632600,4438523183850,3970678,57494506223,4964427640,11400039758975,4970642050,11417195966705,4976860902,11434369766976,4978377313,11440226146258,14139576945,41339621112525,14166346915,41441604976261,7467099560,18709518331220,7441355922,18628311451113,5804854832,13769070565649,5789531527,13723209174476,5796318072,13742685645663⟩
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
private theorem Xj:cfg.agN 8714706825 2702 8709463950 2701 9549111425 (-2102) (-1394) 254=true:=by decide+kernel
private theorem acz:cfg.DN 1 5 0 (-3051534229941959849118) 11545302261767896 18251969715245428 8770225143913650 (-9826434562697020) (-704746820006490) 313260087722412 1095585486734220 (-2782829481842200)=true:=by decide+kernel
private theorem acA:cfg.DN 1 42 0 (-3052485647183425010806) 11545301701417363 18252263828536988 8770519717400258 (-9825926093859576) (-704451786653542) 313106724156902 1095585486734220 (-2782951062722950)=true:=by decide+kernel
private theorem acB:cfg.DN 1 42 37 (-3052853390266745199991) 11545180120536613 18252547734902136 8770803623765406 (-9825737813425220) (-704167880288394) 313072417678906 1095585486734220 (-2782707765896576)=true:=by decide+kernel
private theorem acC:cfg.DN 2 10 0 (-6103068455881145667384) 23090604508391183 36503939406548814 17540450276322962 (-19652869112504156) (-1409493639088498) 626520175033852 2191170972031308 (-5565658960033998)=true:=by decide+kernel
private theorem acD:cfg.DN 2 84 0 (-6104971290364075990760) 23090603387690117 36504527633131934 17541039423296178 (-19651852174829268) (-1408903572382602) 626213447902832 2191170972031308 (-5565902121795498)=true:=by decide+kernel
private theorem acE:cfg.DN 2 84 74 (-6105706776530716369130) 23090360225928617 36505095445862230 17541607236026474 (-19651475613960556) (-1408335759652306) 626144834946840 2191170972031308 (-5565415528142750)=true:=by decide+kernel
theorem paid(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (v2:0<=n₀)
  (v5:0<=E)
  (v6:0<=f)
  (v7:0<=r₄)
  (v13:f<=45000)
  (v14:r₄<=n₁)
  (v20:2097176+E+16*n₃<=8*t+12*n₀+7*n₁)
  (v22:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+286389999999)
  (v24:3936928*n₃+283376*E+1003588*tau+1047959475840<=4000000*t+6291243*n₀+3002490*n₁+56791*f+224671*r₄)
  (v27:393693*n₃+38338*E+763068*tau+1101014013568<=4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (v28:393693*n₃+38338*E+1689698*tau+1101014800000<=4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄)
  (xpflat:3936928*n₃+280376*E+989188*tau+1050266343040<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (xphtau0:0<=tau)
  (xpmarkCount:f<=n₁+E)
  (xphiGap:264964<=t+4*n₀+2*n₁-2*n₃)
  (xpgeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (xptauLe:tau<=t)
  (xphn1:0<=n₁)
  (xphn3:0<=n₃)
  (xphthi:t<=434716)
  (xpwideGeo:4*E+31*n₃+4194354<=17*t+26*n₀+16*n₁+tau)
  (xpev47:E+3*n₃<=299640)
  (xphSh:1000*t+1278*(2*n₀+n₁)<=319555000+1210*n₃)
  (xpsites:2*E<=t+tau)
  (xphr_le:r₄<=f)
  (xphNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1055090316927):
  cfg.ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[xpflat,xphtau0,xpmarkCount,xphiGap,xpgeo,xptauLe,xphn1,xphn3,xphthi,xpwideGeo,xpev47,xphSh,xpsites,xphr_le,xphNoDirect,v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[xpflat,xphtau0,xpmarkCount,xphiGap,xpgeo,xptauLe,xphn1,xphn3,xphthi,xpwideGeo,xpev47,xphSh,xpsites,xphr_le,xphNoDirect,v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[xpflat,xphtau0,xpmarkCount,xphiGap,xpgeo,xptauLe,xphn1,xphn3,xphthi,xpwideGeo,xpev47,xphSh,xpsites,xphr_le,xphNoDirect,v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28]
  ·rw [aaK.CI acA];linarith only[xpflat,xphtau0,xpmarkCount,xphiGap,xpgeo,xptauLe,xphn1,xphn3,xphthi,xpwideGeo,xpev47,xphSh,xpsites,xphr_le,xphNoDirect,v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28]
  ·rw [aaK.CI acB];linarith only[xpflat,xphtau0,xpmarkCount,xphiGap,xpgeo,xptauLe,xphn1,xphn3,xphthi,xpwideGeo,xpev47,xphSh,xpsites,xphr_le,xphNoDirect,v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[xpflat,xphtau0,xpmarkCount,xphiGap,xpgeo,xptauLe,xphn1,xphn3,xphthi,xpwideGeo,xpev47,xphSh,xpsites,xphr_le,xphNoDirect,v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28]
  ·rw [aaK.CI acD];linarith only[xpflat,xphtau0,xpmarkCount,xphiGap,xpgeo,xptauLe,xphn1,xphn3,xphthi,xpwideGeo,xpev47,xphSh,xpsites,xphr_le,xphNoDirect,v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28]
  ·rw [aaK.CI acE];linarith only[xpflat,xphtau0,xpmarkCount,xphiGap,xpgeo,xptauLe,xphn1,xphn3,xphthi,xpwideGeo,xpev47,xphSh,xpsites,xphr_le,xphNoDirect,v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28]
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
end ProximityPrize.SubmissionBinaryLower.ufn.cQl
namespace ProximityPrize.SubmissionBinaryLower.ufn.cOn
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
  oN 1048575 2778 5230 2779 = ![3862810,7153924120,0,7501422407166940,15631088940934111225,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGE:
  oN 1048575 2778 5230 5231 = ![10675692,34436110702,0,36108831740997406,133768695262971068083,0,0,0]:=by
 apply Iq 1048575 2778 5230 2779 1226 0 2778 0 2779 0 (0) (by decide) _ _ bGD
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGF:
  oN 1048575 2778 5230 8009 = ![14534334,58191841101,3575032739,61018489597923384,288859715904545376061,24813510049851443038,23664036905311,4966615680341]:=by
 apply Iq 1048575 2778 5230 5231 1389 1 2777 2 2777 2 (-2) (by decide) _ _ bGE
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem Vi:
  oN 1048575 2778 5230 8009 = ![14534334,58191841101,3575032739,61018489597923384,288859715904545376061,24813510049851443038,23664036905311,4966615680341]:=
 bGF
private theorem bGA:
  oN 1048575 2777 5226 2778 = ![3860031,7146204058,0,7493327347015321,15608600863832913643,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGB:
  oN 1048575 2777 5226 5226 = ![10659351,34353683650,0,36022400821040425,133328154033426626875,0,0,0]:=by
 apply Iq 1048575 2777 5226 2778 1224 0 2777 0 2778 0 (0) (by decide) _ _ bGA
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGC:
  oN 1048575 2777 5226 5227 = ![10662128,34368196252,0,36037618368828099,133407680938165011199,0,0,0]:=by
 rw[show (5227:ℕ)=5226+1 by decide,Xp,bGB]
 decide+kernel
private theorem b0v:
  oN 1048575 2777 5226 8003 = ![14517992,58090112836,3571171320,60911819912406347,288170112077206650933,24769853872301715686,23622403080096,4959461761776]:=by
 apply Iq 1048575 2777 5226 5227 1388 1 2777 2 2775 2 (-2) (by decide) _ _ bGC
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem dAc:
  oN 1048575 2777 5226 8004 = ![14517993,58090120839,3571174097,60911828304149295,288170179236325463777,24769877176171882282,23622425304427,4959469473505]:=by
 rw[show (8004:ℕ)=8003+1 by decide,Xp,b0v]
 decide+kernel
theorem VA:
  oN 1048575 2777 5226 8004 = ![14517993,58090120839,3571174097,60911828304149295,288170179236325463777,24769877176171882282,23622425304427,4959469473505]:=
 dAc
private abbrev cfg:aaK.qZ :=
 ⟨1623,2778,1155,421,355,5230,16342,17767917973,210279999,883556453,883673129,5939915999411919616,
  ⟨true,654,11148460032,102,180,427666,6721308625,17867671505,0,0⟩,⟨true,654,11148460032,102,180,427666,6721308625,32375771163,0,0⟩,
  14534334,58191841101,3575032739,61018489597923384,288859715904545376061,24813510049851443038,23664036905311,4966615680341,14517993,58090120839,3571174097,60911828304149295,288170179236325463777,24769877176171882282,23622425304427,4959469473505,4166085,60313910195,4361945658,9877779754368,4367766205,9893471325421,4373591152,9909179711074,4374909028,9914265833850,14273124628,42098357530678,14300128178,42201911924550,7231365400,18159215648385,7205991338,18079375901483,6728960178,16636561361550,6712107428,16583848112078,6719552810,16606185976091⟩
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
 cfg.ai0 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (tM f) (uhD f).card ((uh6 f).card+((tM f:ℤ)+2*(aaK.clearTail f).card)/4) tau
abbrev ajm{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(marks:Bool:=true):Prop:=
 cfg.ajm f d marks
theorem uzX{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)(f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF)(height:mixed q f.F<=42*q)(cap: ∀ i,f.k i<=3)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (marks80:tM f<=(uiB f).card)
  (pass:an8 f d.natDegree marks):ajm f d marks:=
 by
  refine aaK.hWM cert hq f wfLo height cap d red (((tM f:ℤ)+2*(aaK.clearTail f).card)/4) (Or.inr ⟨by omega,?_⟩) pass
  generalize mixed q f.F=H at height ⊢
  rcases hq with rfl|rfl<;>
   norm_num [aaK.qZ.quarter,aaK.qZ.UC,aaK.qZ.ad0,aaK.qZ.aec,aaK.qZ.aiZ,aaK.qZ.awQ,cfg]<;>omega
private theorem Xj:cfg.agN 8396988600 2778 8391745725 2777 9636883685 (-2310) (-1468) 710=true:=by decide+kernel
private theorem acz:cfg.DN 1 5 0 (-3361023502445961957173) 12827408251566018 19399160316984380 9105852759889280 (-10953778780854802) (-1179679534083820) 353053559957210 3930818965942440 (-3409304287045069)=true:=by decide+kernel
private theorem acA:cfg.DN 1 42 0 (-3362114552876433927639) 12827407714400277 19399508460025514 9106201333976492 (-10953187941873510) (-1179330529276130) 352480786872160 3930818965942440 (-3409436420486658)=true:=by decide+kernel
private theorem acB:cfg.DN 1 42 37 (-3362568750916771058108) 12827275580958688 19399838258157254 9106531132108232 (-10952978355874638) (-1179000731144390) 352379420346820 3930818965942440 (-3409172010833726)=true:=by decide+kernel
private theorem acC:cfg.DN 2 10 0 (-6722047001088015208032) 25654816488614043 38798320612012952 18211705509472646 (-21907557549312162) (-2359359066832460) 706107119514690 7861637927436020 (-6818608570231496)=true:=by decide+kernel
private theorem acD:cfg.DN 2 84 0 (-6724229101948959148964) 25654815414282561 38799016898095220 18212402657647070 (-21906375871349578) (-2358661057217080) 704961573344590 7861637927436020 (-6818872837114674)=true:=by decide+kernel
private theorem acE:cfg.DN 2 84 74 (-6725137498029633409902) 25654551147399383 38799676494358700 18213062253910550 (-21905956699351834) (-2358001460953600) 704758840293910 7861637927436020 (-6818344017808810)=true:=by decide+kernel
theorem paid(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau M:ℤ}
  (hr4:0<=r₄) (hM:0<=M)
  (xhn0:0<=n₀)
  (xhn3:0<=n₃)
  (xhr:0<=r₄)
  (xhr_le:r₄<=f)
  (xhthi:t<=434716)
  (xhNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f<=3936928*n₃+283376*E+1003588*tau+1055090316927)
  (xbd1:4364467*n₃+38338*E+1088896*tau+1048580494976<=4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (xbd3:393693*n₃+728414*E+314632*tau+1048580494976<=4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄)
  (xfhi:f<=12500)
  (xef:E<=f)
  (xzz:2621461261484+2658191*tau+8733146*n₃<=10000003*t+14461162*n₀+7100569*n₁+62183*E+1499517*M):
  cfg.ai0 q t n₀ n₁ n₃ E f (r₄+(E+2*M)/4) tau:=by
 have hbonus:E+2*M<=4*((E+2*M)/4)+3:=by omega
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[xhn0,xhn3,xhr,xhr_le,xhthi,xhNoDirect,xbd1,xbd3,xfhi,xef,xzz,hr4,hM,hbonus])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[xhn0,xhn3,xhr,xhr_le,xhthi,xhNoDirect,xbd1,xbd3,xfhi,xef,xzz,hr4,hM,hbonus])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[xhn0,xhn3,xhr,xhr_le,xhthi,xhNoDirect,xbd1,xbd3,xfhi,xef,xzz,hr4,hM,hbonus]
  ·rw [aaK.CI acA];linarith only[xhn0,xhn3,xhr,xhr_le,xhthi,xhNoDirect,xbd1,xbd3,xfhi,xef,xzz,hr4,hM,hbonus]
  ·rw [aaK.CI acB];linarith only[xhn0,xhn3,xhr,xhr_le,xhthi,xhNoDirect,xbd1,xbd3,xfhi,xef,xzz,hr4,hM,hbonus]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[xhn0,xhn3,xhr,xhr_le,xhthi,xhNoDirect,xbd1,xbd3,xfhi,xef,xzz,hr4,hM,hbonus]
  ·rw [aaK.CI acD];linarith only[xhn0,xhn3,xhr,xhr_le,xhthi,xhNoDirect,xbd1,xbd3,xfhi,xef,xzz,hr4,hM,hbonus]
  ·rw [aaK.CI acE];linarith only[xhn0,xhn3,xhr,xhr_le,xhthi,xhNoDirect,xbd1,xbd3,xfhi,xef,xzz,hr4,hM,hbonus]
theorem uzB{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5677590)
  (height:mixed q f.F<=42*q)(den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3)(ev:tM f+3*(three f).card<=299640)
  (smallOnes:count f.k 1<=262535)(S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap:∀ z∈S,G_val f.WF f.k (Az z)<=72500)(fin:((uhD f).card:ℤ)<=12500)
  (fy8:ajm f den marks):
  PC u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-acI q-acH q):=
 by
  refine aaK.ep5 cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native ?_ fy8
  intro z hz
  have h:=gap z hz
  have n:=Int.natCast_nonneg (Az z∩uhD f).card
  change 2778*G_val f.WF f.k (Az z)+2*355*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=210279999+1
  omega
end ProximityPrize.SubmissionBinaryLower.ufn.cOn
namespace ProximityPrize.SubmissionBinaryLower.ufn.cPb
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
  oN 1048575 2980 5696 2981 = ![4444671,8830079720,0,9258996427359140,20696171764254517685,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGE:
  oN 1048575 2980 5696 5697 = ![12539709,43950402762,0,46085277101541090,185684903956765635765,0,0,0]:=by
 apply Iq 1048575 2980 5696 2981 1358 0 2980 0 2981 0 (0) (by decide) _ _ bGD
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGF:
  oN 1048575 2980 5696 8677 = ![16979909,73654601722,4412819760,77232348704825260,396350633926972098020,33252010117899829935,31711627666120,6576206313160]:=by
 apply Iq 1048575 2980 5696 5697 1490 1 2979 2 2979 2 (-2) (by decide) _ _ bGE
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem Vi:
  oN 1048575 2980 5696 8677 = ![16979909,73654601722,4412819760,77232348704825260,396350633926972098020,33252010117899829935,31711627666120,6576206313160]:=
 bGF
private theorem bGA:
  oN 1048575 2979 5692 2980 = ![4441690,8821196340,0,9249681541617330,20668413404743923885,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGB:
  oN 1048575 2979 5692 5692 = ![12522094,43853788560,0,45983969894961834,185123070920493867465,0,0,0]:=by
 apply Iq 1048575 2979 5692 2980 1356 0 2979 0 2980 0 (0) (by decide) _ _ bGA
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGC:
  oN 1048575 2979 5692 5693 = ![12525073,43870745028,0,46001750018959203,185224275386286891813,0,0,0]:=by
 rw[show (5693:ℕ)=5692+1 by decide,Xp,bGB]
 decide+kernel
private theorem b0v:
  oN 1048575 2979 5692 8671 = ![16962293,73535777849,4408376581,77107752996920358,395477367718924546164,33197723382082760091,31659855738451,6567376239399]:=by
 apply Iq 1048575 2979 5692 5693 1489 1 2979 2 2977 2 (-2) (by decide) _ _ bGC
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem dAc:
  oN 1048575 2979 5692 8672 = ![16962294,73535786520,4408379560,77107762089111204,395477446557311371830,33197750467719290325,31659881569360,6567385113840]:=by
 rw[show (8672:ℕ)=8671+1 by decide,Xp,b0v]
 decide+kernel
theorem VA:
  oN 1048575 2979 5692 8672 = ![16962294,73535786520,4408379560,77107762089111204,395477446557311371830,33197750467719290325,31659881569360,6567385113840]:=
 dAc
private abbrev cfg:aaK.qZ :=
 ⟨1767,2980,1210,544,344,5696,17616,19151768933,247009999,752443423,752568583,5939915999411919616,
  ⟨true,768,11245044464,109,156,427690,7892133396,19135080708,0,0⟩,⟨true,768,11245044464,109,156,427690,7892133396,34325179823,0,0⟩,
  16979909,73654601722,4412819760,77232348704825260,396350633926972098020,33252010117899829935,31711627666120,6576206313160,16962294,73535786520,4408379560,77107762089111204,395477446557311371830,33197750467719290325,31659881569360,6567385113840,4757720,74165436895,5560710160,13592041662195,5567531335,13611919797930,5574357256,13631817574986,5575919284,13638311446058,17580298400,55593850489800,17611327669,55721416252658,10020856516,27694664662610,9989532914,27585671472837,8213174816,21730763530960,8193914920,21666322686525,8202427715,21693641849280⟩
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
 cfg.ai0 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (tM f) (uhD f).card ((uh6 f).card+((tM f:ℤ)+2*(aaK.clearTail f).card)/4) tau
abbrev ajm{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(marks:Bool:=true):Prop:=
 cfg.ajm f d marks
theorem uzX{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)(f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF)(height:mixed q f.F<=42*q)(cap: ∀ i,f.k i<=3)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (marks80:tM f<=(uiB f).card)
  (pass:an8 f d.natDegree marks):ajm f d marks:=
 by
  refine aaK.hWM cert hq f wfLo height cap d red (((tM f:ℤ)+2*(aaK.clearTail f).card)/4) (Or.inr ⟨by omega,?_⟩) pass
  generalize mixed q f.F=H at height ⊢
  rcases hq with rfl|rfl<;>
   norm_num [aaK.qZ.quarter,aaK.qZ.UC,aaK.qZ.ad0,aaK.qZ.aec,aaK.qZ.aiZ,aaK.qZ.awQ,cfg]<;>omega
private theorem Xj:cfg.agN 9097436700 2980 9092193825 2979 10292779653 (-2420) (-1332) 688=true:=by decide+kernel
private theorem acz:cfg.DN 1 5 0 (-3348185623375144785076) 12763092955656666 19429263324755246 9157064450181560 (-10937745598632220) (-1107992270741620) 406235912312968 3441543791333376 (-3340969587045840)=true:=by decide+kernel
private theorem acA:cfg.DN 1 42 0 (-3349510649621597273906) 12763092328051788 19429682133009542 9157483763554010 (-10936970679269352) (-1107572452602220) 405618402077776 3441543791333376 (-3341132697089560)=true:=by decide+kernel
private theorem acB:cfg.DN 1 42 37 (-3350049181817294275496) 12762929218008068 19430079708517542 9157881339062010 (-10936751848452552) (-1107174877094220) 405505372346576 3441543791333376 (-3340806312714720)=true:=by decide+kernel
private theorem acC:cfg.DN 2 10 0 (-6696371242300629581312) 25526185894351038 38858526623688870 18314128888193340 (-21875491182728034) (-2215984540010670) 812471824085856 6883087578092928 (-6681939169651480)=true:=by decide+kernel
private theorem acD:cfg.DN 2 84 0 (-6699021294793534558972) 25526184639141282 38859364240197462 18314967514938240 (-21873941344002298) (-2215144903731870) 811236803615472 6883087578092928 (-6682265389738920)=true:=by decide+kernel
private theorem acE:cfg.DN 2 84 74 (-6700098359184928562152) 25525858419053842 38860159391213462 18315762665954240 (-21873503682368698) (-2214349752715870) 811010744153072 6883087578092928 (-6681612620989240)=true:=by decide+kernel
theorem paid(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau M:ℤ}
  (hr4:0<=r₄) (hM:0<=M)
  (xhn0:0<=n₀)
  (xhn3:0<=n₃)
  (xhE:0<=E)
  (xhr:0<=r₄)
  (xtauLe:tau<=t)
  (xhr_le:r₄<=f)
  (xhNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f<=3936928*n₃+283376*E+1003588*tau+1055090316927)
  (xbd0:7092643*n₃+728414*E+1038170*tau+1048580232832<=4000000*t+6220307*n₀+3110141*n₁+107903*f+426875*r₄)
  (xbd3:393693*n₃+728414*E+314632*tau+1048580494976<=4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄)
  (xflo:12501<=f)
  (xfhi:f<=45000)
  (xzz:2621461261484+2658191*tau+8733146*n₃<=10000003*t+14461162*n₀+7100569*n₁+62183*E+1499517*M):
  cfg.ai0 q t n₀ n₁ n₃ E f (r₄+(E+2*M)/4) tau:=by
 have hbonus:E+2*M<=4*((E+2*M)/4)+3:=by omega
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[xhn0,xhn3,xhE,xhr,xtauLe,xhr_le,xhNoDirect,xbd0,xbd3,xflo,xfhi,xzz,hr4,hM,hbonus])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[xhn0,xhn3,xhE,xhr,xtauLe,xhr_le,xhNoDirect,xbd0,xbd3,xflo,xfhi,xzz,hr4,hM,hbonus])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[xhn0,xhn3,xhE,xhr,xtauLe,xhr_le,xhNoDirect,xbd0,xbd3,xflo,xfhi,xzz,hr4,hM,hbonus]
  ·rw [aaK.CI acA];linarith only[xhn0,xhn3,xhE,xhr,xtauLe,xhr_le,xhNoDirect,xbd0,xbd3,xflo,xfhi,xzz,hr4,hM,hbonus]
  ·rw [aaK.CI acB];linarith only[xhn0,xhn3,xhE,xhr,xtauLe,xhr_le,xhNoDirect,xbd0,xbd3,xflo,xfhi,xzz,hr4,hM,hbonus]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[xhn0,xhn3,xhE,xhr,xtauLe,xhr_le,xhNoDirect,xbd0,xbd3,xflo,xfhi,xzz,hr4,hM,hbonus]
  ·rw [aaK.CI acD];linarith only[xhn0,xhn3,xhE,xhr,xtauLe,xhr_le,xhNoDirect,xbd0,xbd3,xflo,xfhi,xzz,hr4,hM,hbonus]
  ·rw [aaK.CI acE];linarith only[xhn0,xhn3,xhE,xhr,xtauLe,xhr_le,xhNoDirect,xbd0,xbd3,xflo,xfhi,xzz,hr4,hM,hbonus]
theorem uzB{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5677590)
  (height:mixed q f.F<=42*q)(den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3)(ev:tM f+3*(three f).card<=299640)
  (smallOnes:count f.k 1<=262535)(S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap:∀ z∈S,G_val f.WF f.k (Az z)<=72500)(fin:((uhD f).card:ℤ)<=45000)
  (fy8:ajm f den marks):
  PC u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-acI q-acH q):=
 by
  refine aaK.ep5 cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native ?_ fy8
  intro z hz
  have h:=gap z hz
  have n:=Int.natCast_nonneg (Az z∩uhD f).card
  change 2980*G_val f.WF f.k (Az z)+2*344*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=247009999+1
  omega
end ProximityPrize.SubmissionBinaryLower.ufn.cPb
namespace ProximityPrize.SubmissionBinaryLower.ufn.dvj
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
  oN 1048575 2644 5300 2645 = ![3499335,6168161160,0,6467776504266420,12827217752086377465,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGE:
  oN 1048575 2644 5300 5301 = ![10523127,34070175544,0,35725121953271812,133381607369648336569,0,0,0]:=by
 apply Iq 1048575 2644 5300 2645 1328 0 2644 0 2645 0 (0) (by decide) _ _ bGD
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGF:
  oN 1048575 2644 5300 7945 = ![14018495,55677958840,3082332896,58382497161705910,274869182139052079180,21403486164703023211,20411980331960,4075615983160]:=by
 apply Iq 1048575 2644 5300 5301 1322 1 2643 2 2643 2 (-2) (by decide) _ _ bGE
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem Vi:
  oN 1048575 2644 5300 7945 = ![14018495,55677958840,3082332896,58382497161705910,274869182139052079180,21403486164703023211,20411980331960,4075615983160]:=
 bGF
private theorem bGA:
  oN 1048575 2643 5296 2644 = ![3496690,6161167780,0,6460443424329610,12807829088733451825,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem bGB:
  oN 1048575 2643 5296 5296 = ![10507252,33989594302,0,35640626501930386,132946988892299871523,0,0,0]:=by
 apply Iq 1048575 2643 5296 2644 1326 0 2643 0 2644 0 (0) (by decide) _ _ bGA
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem bGC:
  oN 1048575 2643 5296 5297 = ![10509895,34003591630,0,35655303746646583,133024719580316850835,0,0,0]:=by
 rw[show (5297:ℕ)=5296+1 by decide,Xp,bGB]
 decide+kernel
private theorem b0v:
  oN 1048575 2643 5296 7939 = ![14002619,55579892819,3078834885,58279667611722570,274208015440019684302,21364664830260406315,20374957378247,4069447827287]:=by
 apply Iq 1048575 2643 5296 5297 1321 1 2643 2 2641 2 (-2) (by decide) _ _ bGC
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem dAc:
  oN 1048575 2643 5296 7940 = ![14002620,55579900758,3078837528,58279675936356852,274208081529291249100,21364686832268813641,20374978361024,4069454812736]:=by
 rw[show (7940:ℕ)=7939+1 by decide,Xp,b0v]
 decide+kernel
theorem VA:
  oN 1048575 2643 5296 7940 = ![14002620,55579900758,3078837528,58279675936356852,274208081529291249100,21364686832268813641,20374978361024,4069454812736]:=
 dAc
private abbrev cfg:aaK.qZ :=
 ⟨1660,2644,984,562,337,5300,15876,17283431143,257713999,721278154,721389202,5939915999411919616,
  ⟨true,801,11173117456,99,149,427697,8233306218,19404326522,0,0⟩,⟨true,801,11173117456,99,149,427697,8233306218,34693081477,0,0⟩,
  14018495,55677958840,3082332896,58382497161705910,274869182139052079180,21403486164703023211,20411980331960,4075615983160,14002620,55579900758,3078837528,58279675936356852,274208081529291249100,21364686832268813641,20374978361024,4069454812736,3581760,50188215620,4395952393,9766544140185,4401714100,9781893672705,4407480110,9797259599655,4408858740,9802429462155,12304867973,34541109754167,12329328940,34630387296125,8360937156,21354592533846,8333454500,21265596143085,6604124931,15984909002421,6587588420,15934010223285,6594856854,15955484864931⟩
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
 cfg.ai0 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (tM f) (uhD f).card ((uh6 f).card+((tM f:ℤ)+2*(aaK.clearTail f).card)/4) tau
abbrev ajm{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(marks:Bool:=true):Prop:=
 cfg.ajm f d marks
theorem uzX{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)(f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF)(height:mixed q f.F<=42*q)(cap: ∀ i,f.k i<=3)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (marks80:tM f<=(uiB f).card)
  (pass:an8 f d.natDegree marks):ajm f d marks:=
 by
  refine aaK.hWM cert hq f wfLo height cap d red (((tM f:ℤ)+2*(aaK.clearTail f).card)/4) (Or.inr ⟨by omega,?_⟩) pass
  generalize mixed q f.F=H at height ⊢
  rcases hq with rfl|rfl<;>
   norm_num [aaK.qZ.quarter,aaK.qZ.UC,aaK.qZ.ad0,aaK.qZ.aec,aaK.qZ.aiZ,aaK.qZ.awQ,cfg]<;>omega
private theorem Xj:cfg.agN 8329879800 2644 8324636925 2643 9028912855 (-1968) (-844) 674=true:=by decide+kernel
private theorem acz:cfg.DN 1 5 0 (-2663725367059444936784) 10099728268852242 15930249535639520 7612486216130420 (-8856054257569186) (-699069816408640) 306638387289032 2898375482714140 (-2521110974302744)=true:=by decide+kernel
private theorem acA:cfg.DN 1 42 0 (-2664585831565380315712) 10099727750755302 15930515120398022 7612752227573662 (-8855496853954984) (-698803378599080) 306130969937642 2898375482714140 (-2521224891291280)=true:=by decide+kernel
private theorem acB:cfg.DN 1 42 37 (-2664915205372402352846) 10099613833766766 15930769639114310 7613006746289950 (-8855387700603080) (-698548859882792) 306043802450458 2898375482714140 (-2520996927985592)=true:=by decide+kernel
private theorem acC:cfg.DN 2 10 0 (-5327450730425892413762) 20199456523701864 31860499049192846 15224972421706666 (-17712108502860014) (-1398139631848040) 613276774152770 5796750961409892 (-5042221945110120)=true:=by decide+kernel
private theorem acD:cfg.DN 2 84 0 (-5329171659437763171618) 20199455487507984 31861030218709850 15225504444593150 (-17710993695631610) (-1397606756228920) 612261939449990 5796750961409892 (-5042449779087192)=true:=by decide+kernel
private theorem acE:cfg.DN 2 84 74 (-5329830407051807245886) 20199227653530912 31861539256142426 15226013482025726 (-17710775388927802) (-1397097718796344) 612087604475622 5796750961409892 (-5041993852475816)=true:=by decide+kernel
theorem paid(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau M:ℤ}
  (hr4:0<=r₄) (hM:0<=M)
  (xhn0:0<=n₀)
  (xhn3:0<=n₃)
  (xhE:0<=E)
  (xhr_le:r₄<=f)
  (xhNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f<=3936928*n₃+283376*E+1003588*tau+1055090316927)
  (xbd2:393693*n₃+728414*E+1906817*tau+1048580757120<=4000000*t+6939399*n₀+4130270*n₁+107903*f+22467*r₄)
  (xbd3:393693*n₃+728414*E+314632*tau+1048580494976<=4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄)
  (xxd0:4477129*n₃+728414*E+1015240*tau+1048580232832<=4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄)
  (xgl:307464<=t+4*n₀+2*n₁-2*n₃)
  (xfhi:f<=45000)
  (xef:E<=f)
  (xzz:2621461261484+2658191*tau+8733146*n₃<=10000003*t+14461162*n₀+7100569*n₁+62183*E+1499517*M):
  cfg.ai0 q t n₀ n₁ n₃ E f (r₄+(E+2*M)/4) tau:=by
 have hbonus:E+2*M<=4*((E+2*M)/4)+3:=by omega
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[xhn0,xhn3,xhE,xhr_le,xhNoDirect,xbd2,xbd3,xxd0,xgl,xfhi,xef,xzz,hr4,hM,hbonus])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[xhn0,xhn3,xhE,xhr_le,xhNoDirect,xbd2,xbd3,xxd0,xgl,xfhi,xef,xzz,hr4,hM,hbonus])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[xhn0,xhn3,xhE,xhr_le,xhNoDirect,xbd2,xbd3,xxd0,xgl,xfhi,xef,xzz,hr4,hM,hbonus]
  ·rw [aaK.CI acA];linarith only[xhn0,xhn3,xhE,xhr_le,xhNoDirect,xbd2,xbd3,xxd0,xgl,xfhi,xef,xzz,hr4,hM,hbonus]
  ·rw [aaK.CI acB];linarith only[xhn0,xhn3,xhE,xhr_le,xhNoDirect,xbd2,xbd3,xxd0,xgl,xfhi,xef,xzz,hr4,hM,hbonus]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[xhn0,xhn3,xhE,xhr_le,xhNoDirect,xbd2,xbd3,xxd0,xgl,xfhi,xef,xzz,hr4,hM,hbonus]
  ·rw [aaK.CI acD];linarith only[xhn0,xhn3,xhE,xhr_le,xhNoDirect,xbd2,xbd3,xxd0,xgl,xfhi,xef,xzz,hr4,hM,hbonus]
  ·rw [aaK.CI acE];linarith only[xhn0,xhn3,xhE,xhr_le,xhNoDirect,xbd2,xbd3,xxd0,xgl,xfhi,xef,xzz,hr4,hM,hbonus]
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
end ProximityPrize.SubmissionBinaryLower.ufn.dvj
