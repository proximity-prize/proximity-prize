import ProximityPrize.SubmissionBinaryLower.BetaPlans76x1
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfOne80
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
  affineMoments 1048575 2827 7510 2828 = ![4000206,7539054908,0,7905260730628646,16763105379298043843,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufcStep1:
  affineMoments 1048575 2827 7510 7510 = ![17238561,75961493896,0,79651300983364957,412940525289533015093,0,0,0]:=by
 apply udB 1048575 2827 7510 2828 2341 0 2827 0 2828 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufcStep2:
  affineMoments 1048575 2827 7510 7511 = ![17241388,75982724666,0,79673563034023156,413107713289976089583,0,0,0]:=by
 rw[show (7511:ℕ)=7510+1 by decide,momentsNext,ufcStep1]
 decide+kernel
private theorem ufcStep3:
  affineMoments 1048575 2827 7510 10337 = ![21237352,109759940951,3767526645,115091500069006879,714349989846725511224,35253569424021661911,33620463401901,5326338297951]:=by
 apply udB 1048575 2827 7510 7511 1413 1 2827 2 2825 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufcStep4:
  affineMoments 1048575 2827 7510 10338 = ![21237353,109759951288,3767529472,115091510908123827,714350101890677402700,35253600066205273907,33620492624600,5326346289880]:=by
 rw[show (10338:ℕ)=10337+1 by decide,momentsNext,ufcStep3]
 decide+kernel
theorem ufc:
  affineMoments 1048575 2827 7510 10338 = ![21237353,109759951288,3767529472,115091510908123827,714350101890677402700,35253600066205273907,33620492624600,5326346289880]:=
 ufcStep4
private theorem ufaStep0:
  affineMoments 1048575 2826 7506 2827 = ![3997378,7531060152,0,7896877633353324,16739406363300708549,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufaStep1:
  affineMoments 1048575 2826 7506 7507 = ![17225398,75873626652,0,79559165613204984,412299188713453283769,0,0,0]:=by
 apply udB 1048575 2826 7506 2827 2340 0 2826 0 2827 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufaStep2:
  affineMoments 1048575 2826 7506 10333 = ![21218536,109609653987,3763533507,114933912952930146,713020492631789543859,35198450386359194118,33567897730443,5318815226901]:=by
 apply udB 1048575 2826 7506 7507 1413 1 2825 2 2825 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:
  affineMoments 1048575 2826 7506 10333 = ![21218536,109609653987,3763533507,114933912952930146,713020492631789543859,35198450386359194118,33567897730443,5318815226901]:=
 ufaStep2
private abbrev cfg:BP76Core.Cfg :=
 ⟨2320,2827,1175,269,78,7510,18818,19991581635,250141999,741311737,741430471,5939915999411919616,
  ⟨true,779,11029717840,116,155,427771,8010645270,19038265958,0,0⟩,⟨true,779,11029717840,116,155,427771,8010645270,34072295988,0,0⟩,
  21237353,109759951288,3767529472,115091510908123827,714350101890677402700,35253600066205273907,33620492624600,5326346289880,21218536,109609653987,3763533507,114933912952930146,713020492631789543859,35198450386359194118,33567897730443,5318815226901,5313350,87705420425,9674003786,26080674316719,9683247320,26111364192300,9692496000,26142079239540,9695188360,26153852929820,24304706845,82976606225157,24342559266,83146870691085,12373901120,35375831071945,12338556802,35246792335326,10432706427,28629175826724,10410528952,28551038853801,10420176877,28583730220848⟩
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
private theorem _aw:cfg.checkAW 10839119775 2827 10833876900 2826 11779271839 (-2350) (-1812) 156=true:=by decide+kernel
private theorem _rm10:cfg.checkRM 1 5 0 (-4263866741883000535374) 15729440084228901 27225969132603690 13513720565173290 (-13679702568180810) (-190898472244392) 295670841216842 671895306853680 (-2962221981910548)=true:=by decide+kernel
private theorem _rm11:cfg.checkRM 1 42 0 (-4264978575446609139392) 15729439299143069 27226317026694320 13514069143666240 (-13679128106411912) (-190549209729926) 295560226496288 671895306853680 (-2962361232650307)=true:=by decide+kernel
private theorem _rm12:cfg.checkRM 1 42 37 (-4265409684881947322006) 15729300048403310 27226664475851070 13514416592822990 (-13678860200934452) (-190201760573176) 295537161786308 671895306853680 (-2962082583320084)=true:=by decide+kernel
private theorem _rm20:cfg.checkRM 2 10 0 (-8527733478014327615891) 31458880147239266 54451938228480508 27027441112117068 (-27359405117908122) (-381796944231228) 591341682034792 1343790612801000 (-5924443959825131)=true:=by decide+kernel
private theorem _rm21:cfg.checkRM 2 84 0 (-8529957145141544823927) 31458878577067602 54452634016661768 27028138269102968 (-27358256194370326) (-381098419202296) 591120452593684 1343790612801000 (-5924722461304649)=true:=by decide+kernel
private theorem _rm22:cfg.checkRM 2 84 74 (-8530819364012221189155) 31458600075588084 54453328914975268 27028833167416468 (-27357720383415406) (-380403520888796) 591074323173724 1343790612801000 (-5924165162644203)=true:=by decide+kernel
theorem paid(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (v2:0<=n₀)
  (v3:0<=n₁)
  (v5:0<=E)
  (v6:0<=f)
  (v10:E+3*n₃<=296265)
  (v13:f<=45000)
  (v14:r₄<=n₁)
  (v22:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285920999999)
  (v24:3936928*n₃+283376*E+1003588*tau+1047959475840<=4000000*t+6291243*n₀+3002490*n₁+56791*f+224671*r₄)
  (v31:393693*n₃+1369567696512<=4000000*t+6775600*n₀+4163400*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[v2,v3,v5,v6,v10,v13,v14,v22,v24,v31])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[v2,v3,v5,v6,v10,v13,v14,v22,v24,v31])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10];linarith only[v2,v3,v5,v6,v10,v13,v14,v22,v24,v31]
  ·rw [BP76Core.rawMargin_of_check _rm11];linarith only[v2,v3,v5,v6,v10,v13,v14,v22,v24,v31]
  ·rw [BP76Core.rawMargin_of_check _rm12];linarith only[v2,v3,v5,v6,v10,v13,v14,v22,v24,v31]
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20];linarith only[v2,v3,v5,v6,v10,v13,v14,v22,v24,v31]
  ·rw [BP76Core.rawMargin_of_check _rm21];linarith only[v2,v3,v5,v6,v10,v13,v14,v22,v24,v31]
  ·rw [BP76Core.rawMargin_of_check _rm22];linarith only[v2,v3,v5,v6,v10,v13,v14,v22,v24,v31]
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
end ProximityPrize.SubmissionBinaryLower.ufn.uADfOne80
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfZero80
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
  affineMoments 1048575 2740 5701 2741 = ![3757911,6864450760,0,7197888023441620,14793459360178389505,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufcStep1:
  affineMoments 1048575 2740 5701 5701 = ![11869791,41100641040,0,43097090135044620,172516496197021391905,0,0,0]:=by
 apply udB 1048575 2740 5701 2741 1480 0 2740 0 2741 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufcStep2:
  affineMoments 1048575 2740 5701 5702 = ![11872531,41116261780,0,43113469648737690,172609875804585583975,0,0,0]:=by
 rw[show (5702:ℕ)=5701+1 by decide,momentsNext,ufcStep1]
 decide+kernel
private theorem ufcStep3:
  affineMoments 1048575 2740 5701 8442 = ![15626331,65947022690,3430347110,69150377912999150,346481400379643286490,25435110560503119055,24256841532020,4700432657910]:=by
 apply udB 1048575 2740 5701 5702 1370 1 2740 2 2738 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufc:
  affineMoments 1048575 2740 5701 8442 = ![15626331,65947022690,3430347110,69150377912999150,346481400379643286490,25435110560503119055,24256841532020,4700432657910]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2739 5697 2740 = ![3755170,6856940420,0,7190012872431290,14771881446410085305,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufaStep1:
  affineMoments 1048575 2739 5697 5698 = ![11858611,41041307018,0,43034873982292181,172179040526385031073,0,0,0]:=by
 apply udB 1048575 2739 5697 2740 1479 0 2739 0 2740 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufaStep2:
  affineMoments 1048575 2739 5697 8436 = ![15609671,65837689148,3426593310,69035733524821371,345697045795439111158,25391108455265284655,24214877804560,4693575717490]:=by
 apply udB 1048575 2739 5697 5698 1369 1 2738 2 2738 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufaStep3:
  affineMoments 1048575 2739 5697 8437 = ![15609671,65837689148,3426593310,69035733524821371,345697045795439111158,25391108455265284655,24214877804560,4693575717490]:=by
 rw[show (8437:ℕ)=8436+1 by decide,momentsNext,ufaStep2]
 decide+kernel
theorem ufa:
  affineMoments 1048575 2739 5697 8437 = ![15609671,65837689148,3426593310,69035733524821371,345697045795439111158,25391108455265284655,24214877804560,4693575717490]:=
 ufaStep3
private abbrev cfg:BP76Core.Cfg :=
 ⟨1767,2740,1023,346,107,5701,16661,17973842713,245269999,756020623,756135703,5939915999411919616,
  ⟨true,764,11277578803,102,156,427770,7854941813,19130423464,0,0⟩,⟨true,764,11277578803,102,156,427770,7854941813,34334458879,0,0⟩,
  15626331,65947022690,3430347110,69150377912999150,346481400379643286490,25435110560503119055,24256841532020,4700432657910,15609671,65837689148,3426593310,69035733524821371,345697045795439111158,25391108455265284655,24214877804560,4693575717490,3973332,58307027350,5186671360,12082608084795,5193068695,12100526172450,5199470536,12118462367466,5201032564,12124581351818,14264560754,41932230814217,14291517955,42035386138715,7694204245,19497515576210,7667922515,19413709918680,5912470000,14151546723125,5896938216,14104685259756,5903823364,14124602558202⟩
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
private theorem _aw:cfg.checkAW 8851021575 2740 8845778700 2739 9508727525 (-2046) (-1354) 214=true:=by decide+kernel
private theorem _rm10:cfg.checkRM 1 5 0 (-3116010719258889194524) 11801167294117201 18636352637962190 8956540919233064 (-10024797296507464) (-716457577892356) 281153213380350 921223226673984 (-2837925387610290)=true:=by decide+kernel
private theorem _rm11:cfg.checkRM 1 42 0 (-3116979470340724709852) 11801166716559374 18636647404120600 8956836159127708 (-10024285525779216) (-716161864594922) 281024231836634 921223226673984 (-2838052171562760)=true:=by decide+kernel
private theorem _rm12:cfg.checkRM 1 42 37 (-3117336777479485738962) 11801039932606904 18636931574288200 8957120329295308 (-10024097467906816) (-715877694427322) 280994509248234 921223226673984 (-2837798464767220)=true:=by decide+kernel
private theorem _rm20:cfg.checkRM 2 10 0 (-6232021434396255135180) 23602334572624731 37272705251273730 17913081826619160 (-20049594579754894) (-1432915154837010) 562306426388768 1842446452129452 (-5675850771466780)=true:=by decide+kernel
private theorem _rm21:cfg.checkRM 2 84 0 (-6233958936559926165836) 23602333417509077 37273294783590550 17913672306408448 (-20048571038298398) (-1432323728242142) 562048463301336 1842446452129452 (-5676104339371720)=true:=by decide+kernel
private theorem _rm22:cfg.checkRM 2 84 74 (-6234673550837448224056) 23602079849604137 37273863123925750 17914240646743648 (-20048194922553598) (-1431755387906942) 561989018124536 1842446452129452 (-5675596925780640)=true:=by decide+kernel
theorem paid(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (v2:0<=n₀)
  (v5:0<=E)
  (v6:0<=f)
  (v7:0<=r₄)
  (v13:f<=45000)
  (v14:r₄<=n₁)
  (v20:2097176+E+16*n₃<=8*t+12*n₀+7*n₁)
  (v22:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285920999999)
  (v24:3936928*n₃+283376*E+1003588*tau+1047959475840<=4000000*t+6291243*n₀+3002490*n₁+56791*f+224671*r₄)
  (v27:393693*n₃+38338*E+763068*tau+1101014013568<=4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (v28:393693*n₃+38338*E+1689698*tau+1101014800000<=4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10];linarith only[v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28]
  ·rw [BP76Core.rawMargin_of_check _rm11];linarith only[v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28]
  ·rw [BP76Core.rawMargin_of_check _rm12];linarith only[v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28]
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20];linarith only[v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28]
  ·rw [BP76Core.rawMargin_of_check _rm21];linarith only[v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28]
  ·rw [BP76Core.rawMargin_of_check _rm22];linarith only[v2,v5,v6,v7,v13,v14,v20,v22,v24,v27,v28]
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
end ProximityPrize.SubmissionBinaryLower.ufn.uADfZero80
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfDeepSmall80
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
  affineMoments 1048575 2857 5432 2858 = ![4085511,7781536618,0,8159520868451041,17485853221090580863,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufcStep1:
  affineMoments 1048575 2857 5432 5432 = ![11440716,38265184384,0,40123901319612628,154220470004044709230,0,0,0]:=by
 apply udB 1048575 2857 5432 2858 1287 0 2857 0 2858 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufcStep2:
  affineMoments 1048575 2857 5432 5433 = ![11443573,38280703608,0,40140174385838632,154308865299784362958,0,0,0]:=by
 rw[show (5433:ℕ)=5432+1 by decide,momentsNext,ufcStep1]
 decide+kernel
private theorem ufcStep3:
  affineMoments 1048575 2857 5432 8289 = ![15524797,64338637216,3888724840,67463864345475920,330706667162493837320,27975518001959725946,26679566396336,5556013065456]:=by
 apply udB 1048575 2857 5432 5433 1428 1 2857 2 2855 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufcStep4:
  affineMoments 1048575 2857 5432 8290 = ![15524798,64338645505,3888727697,67463873037111238,330706739207458988222,27975542833961829472,26679590078009,5556021227905]:=by
 rw[show (8290:ℕ)=8289+1 by decide,momentsNext,ufcStep3]
 decide+kernel
theorem ufc:
  affineMoments 1048575 2857 5432 8290 = ![15524798,64338645505,3888727697,67463873037111238,330706739207458988222,27975542833961829472,26679590078009,5556021227905]:=
 ufcStep4
private theorem ufaStep0:
  affineMoments 1048575 2856 5428 2857 = ![4082653,7773371312,0,8150958936794744,17461391782348540334,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufaStep1:
  affineMoments 1048575 2856 5428 5429 = ![11429571,38207979770,0,40063918011079598,153907661764646493146,0,0,0]:=by
 apply udB 1048575 2856 5428 2857 1286 0 2856 0 2857 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufaStep2:
  affineMoments 1048575 2856 5428 8285 = ![15507939,64230007746,3884646472,67349958230800650,329944140500615679740,27927852423323316338,26634108903752,5548247853736]:=by
 apply udB 1048575 2856 5428 5429 1428 1 2855 2 2855 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:
  affineMoments 1048575 2856 5428 8285 = ![15507939,64230007746,3884646472,67349958230800650,329944140500615679740,27927852423323316338,26634108903752,5548247853736]:=
 ufaStep2
private abbrev cfg:BP76Core.Cfg :=
 ⟨1688,2857,1170,633,269,5432,16860,18353177351,218142999,849797473,849917467,5939915999411919616,
  ⟨true,680,10394598845,113,175,427751,6988244780,17380746473,0,0⟩,⟨true,680,10394598845,113,175,427751,6988244780,31268454137,0,0⟩,
  15524798,64338645505,3888727697,67463873037111238,330706739207458988222,27975542833961829472,26679590078009,5556021227905,15507939,64230007746,3884646472,67349958230800650,329944140500615679740,27927852423323316338,26634108903752,5548247853736,4379310,65374542285,4861826032,11375856605946,4868067932,11393263065198,4874314376,11410687511874,4875739892,11416363441414,15538583032,47144545734846,15567158747,47257271881114,9785284938,26539427228193,9754635416,26434338084504,6724819530,16795058597196,6707898250,16741779265935,6715398532,16764422398221⟩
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
 cfg.AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (uhD f).card ((uh6 f).card+(exceptionalCount f:ℤ)/4) tau
abbrev NativeSurplus{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)(f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF)(height:mixed q f.F<=42*q)(cap: ∀ i,f.k i<=3)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (marks80:exceptionalCount f<=(uiB f).card)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 by
  refine BP76Core.uzXP cert hq f wfLo height cap d red ((exceptionalCount f:ℤ)/4) (Or.inr ⟨by omega,?_⟩) pass
  generalize mixed q f.F=H at height ⊢
  rcases hq with rfl|rfl<;>
   norm_num [BP76Core.Cfg.quarter,BP76Core.Cfg.pcVal,BP76Core.Cfg.auxSeed,BP76Core.Cfg.ufrV,BP76Core.Cfg.uf7V,BP76Core.Cfg.uzaV,cfg]<;>omega
private theorem _aw:cfg.checkAW 8691638175 2857 8686395300 2856 9892003055 (-2340) (-1074) 538=true:=by decide+kernel
private theorem _rm10:cfg.checkRM 1 5 0 (-3452587865917851342011) 13178543081598645 20062792551697086 9446402797689966 (-11468422465621572) (-1162264032893730) 447490912704354 2858358388407024 (-3468188637883753)=true:=by decide+kernel
private theorem _rm11:cfg.checkRM 1 42 0 (-3453759953812473091188) 13178542507804902 20063164895180590 9446775603410326 (-11467684843016390) (-1161890765272770) 447078429470336 2858358388407024 (-3468332369803217)=true:=by decide+kernel
private theorem _rm12:cfg.checkRM 1 42 37 (-3454242721955016358502) 13178398775885438 20063518247641090 9447128955870826 (-11467522663297340) (-1161537412812270) 446997188605486 2858358388407024 (-3468044754958964)=true:=by decide+kernel
private theorem _rm20:cfg.checkRM 2 10 0 (-6905175727772937385685) 26357086147689351 40125585079785214 18892805584263862 (-22936844917747584) (-2324528064419730) 894981824882006 5716716773450472 (-6936377271686281)=true:=by decide+kernel
private theorem _rm21:cfg.checkRM 2 84 0 (-6907519903562180884039) 26357085000101865 40126329766752222 18893551195704582 (-22935369672537220) (-2323781529177810) 894156858413970 5716716773450472 (-6936664735525209)=true:=by decide+kernel
private theorem _rm22:cfg.checkRM 2 84 74 (-6908485439847267418667) 26356797536262937 40127036471673222 18894257900625582 (-22935045313099120) (-2323074824256810) 893994376684270 5716716773450472 (-6936089505836703)=true:=by decide+kernel
theorem paid(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (v1:t<=432678)
  (v2:0<=n₀)
  (v4:0<=n₃)
  (v5:0<=E)
  (v7:0<=r₄)
  (v25:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1053889173119)
  (v30:4477129*n₃+728414*E+1015240*tau+1048580232832<=4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄)
  (v31:3609570*n₃+0*E+1051993*tau+1048583116416<=4000000*t+5783662*n₀+2870031*n₁+0*f)
  (v36:E<=f):
  cfg.AffinePass q t n₀ n₁ n₃ E f (r₄+E/4) tau:=by
 have hbonus:E<=4*(E/4)+3:=by omega
 unfold BP76Core.Cfg.AffinePass
 refine⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[v1,v2,v4,v5,v7,v25,v30,v31,v36,hbonus])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[v1,v2,v4,v5,v7,v25,v30,v31,v36,hbonus])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10];linarith only[v1,v2,v4,v5,v7,v25,v30,v31,v36,hbonus]
  ·rw [BP76Core.rawMargin_of_check _rm11];linarith only[v1,v2,v4,v5,v7,v25,v30,v31,v36,hbonus]
  ·rw [BP76Core.rawMargin_of_check _rm12];linarith only[v1,v2,v4,v5,v7,v25,v30,v31,v36,hbonus]
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20];linarith only[v1,v2,v4,v5,v7,v25,v30,v31,v36,hbonus]
  ·rw [BP76Core.rawMargin_of_check _rm21];linarith only[v1,v2,v4,v5,v7,v25,v30,v31,v36,hbonus]
  ·rw [BP76Core.rawMargin_of_check _rm22];linarith only[v1,v2,v4,v5,v7,v25,v30,v31,v36,hbonus]
theorem uzB{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5675552)
  (height:mixed q f.F<=42*q)(den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3)(ev:exceptionalCount f+3*(three f).card<=296265)
  (smallOnes:count f.k 1<=262535)(S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap:∀ z∈S,G_val f.WF f.k (Az z)<=74000)(fin:((uhD f).card:ℤ)<=12500)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 by
  refine BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native ?_ surplus
  intro z hz
  have h:=gap z hz
  have n:=Int.natCast_nonneg (Az z∩uhD f).card
  change 2857*G_val f.WF f.k (Az z)+2*269*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=218142999+1
  omega
end ProximityPrize.SubmissionBinaryLower.ufn.uADfDeepSmall80
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfDeepBig80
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
  affineMoments 1048575 2600 4971 2601 = ![3383901,5865428400,0,6150338651815800,11994697955703763950,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufcStep1:
  affineMoments 1048575 2600 4971 4971 = ![9547086,29196165810,0,30614358620906550,107628210935058343950,0,0,0]:=by
 apply udB 1048575 2600 4971 2601 1185 0 2600 0 2601 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufcStep2:
  affineMoments 1048575 2600 4971 4972 = ![9549686,29209090410,0,30627911029972850,107695579960526921250,0,0,0]:=by
 rw[show (4972:ℕ)=4971+1 by decide,momentsNext,ufcStep1]
 decide+kernel
private theorem ufcStep3:
  affineMoments 1048575 2600 4971 7572 = ![12929686,48942093310,2931022900,51319438687173250,229827200837943831100,19274036893473721450,18381176938800,3811062102900]:=by
 apply udB 1048575 2600 4971 4972 1300 1 2600 2 2598 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufc:
  affineMoments 1048575 2600 4971 7572 = ![12929686,48942093310,2931022900,51319438687173250,229827200837943831100,19274036893473721450,18381176938800,3811062102900]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2599 4967 2600 = ![3381300,5858665800,0,6143247561902100,11976261121928143950,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufaStep1:
  affineMoments 1048575 2599 4967 4968 = ![9536916,29148439528,0,30564314051055316,107389519611106751278,0,0,0]:=by
 apply udB 1048575 2599 4967 2600 1184 0 2599 0 2600 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufaStep2:
  affineMoments 1048575 2599 4967 7566 = ![12914316,48851628228,2927642900,51224579290249416,229247053157158672428,19237996102974826450,18346805721400,3805203437100]:=by
 apply udB 1048575 2599 4967 4968 1299 1 2598 2 2598 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufaStep3:
  affineMoments 1048575 2599 4967 7567 = ![12914316,48851628228,2927642900,51224579290249416,229247053157158672428,19237996102974826450,18346805721400,3805203437100]:=by
 rw[show (7567:ℕ)=7566+1 by decide,momentsNext,ufaStep2]
 decide+kernel
theorem ufa:
  affineMoments 1048575 2599 4967 7567 = ![12914316,48851628228,2927642900,51224579290249416,229247053157158672428,19237996102974826450,18346805721400,3805203437100]:=
 ufaStep3
private abbrev cfg:BP76Core.Cfg :=
 ⟨1541,2600,1057,870,318,4971,15371,16781172581,221019999,838782626,838891826,5939915999411919616,
  ⟨true,689,10132013984,106,172,427754,7080145314,17210062146,0,0⟩,⟨true,689,10132013984,106,172,427754,7080145314,30881132218,0,0⟩,
  12929686,48942093310,2931022900,51319438687173250,229827200837943831100,19274036893473721450,18381176938800,3811062102900,12914316,48851628228,2927642900,51224579290249416,229247053157158672428,19237996102974826450,18346805721400,3805203437100,3627624,49340197676,3688603380,7863925244175,3693792410,7877114359345,3698985580,7890318417845,3700173691,7894627300405,11680189290,32227285567785,11703816800,32312043719150,9898664286,26205240479745,9868250084,26102317641862,5567537690,12908206469015,5552692456,12864647637116,5559248409,12883099666437⟩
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
private theorem _aw:cfg.checkAW 7938761325 2600 7933518450 2599 8983955409 (-2114) (-374) 636=true:=by decide+kernel
private theorem _rm10:cfg.checkRM 1 5 0 (-2838654502884042067202) 10832254984188324 16475225252853348 7763370162786868 (-10121124218454040) (-941539837056112) 328512510128206 3113306121505392 (-2835065546257100)=true:=by decide+kernel
private theorem _rm11:cfg.checkRM 1 42 0 (-2839535874089608356110) 10832254506358632 16475503684816600 7763648979044700 (-10120470888400004) (-941260636810060) 328068182469304 3113306121505392 (-2835173869044400)=true:=by decide+kernel
private theorem _rm12:cfg.checkRM 1 42 37 (-2839893820921543754010) 10832146183571332 16475768061656600 7763913355884700 (-10120424115960004) (-940996259970060) 327988644309304 3113306121505392 (-2834957098409800)=true:=by decide+kernel
private theorem _rm20:cfg.checkRM 2 10 0 (-5677309002383882975402) 21664509955462332 32950450486064830 15526740316318210 (-20242248424841564) (-1883079672989690) 657025019864636 6226612239299088 (-5670131089134200)=true:=by decide+kernel
private theorem _rm21:cfg.checkRM 2 84 0 (-5679071744795015553218) 21664508999802948 32951007349991334 15527297948833874 (-20240941764733492) (-1882521272497586) 656136364546832 6226612239299088 (-5670347734708800)=true:=by decide+kernel
private theorem _rm22:cfg.checkRM 2 84 74 (-5679787638458886349018) 21664292354228348 32951536103671334 15527826702513874 (-20240848219853492) (-1881992518817586) 655977288226832 6226612239299088 (-5669914193439600)=true:=by decide+kernel
theorem paid(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (v1:t<=432678)
  (v2:0<=n₀)
  (v4:0<=n₃)
  (v7:0<=r₄)
  (v25:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1053889173119)
  (v28:393693*n₃+728414*E+1906817*tau+1048580757120<=4000000*t+6939399*n₀+4130270*n₁+107903*f+22467*r₄)
  (v30:4477129*n₃+728414*E+1015240*tau+1048580232832<=4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄)
  (v31:3609570*n₃+0*E+1051993*tau+1048583116416<=4000000*t+5783662*n₀+2870031*n₁+0*f)
  (v32:12500<=f):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[v1,v2,v4,v7,v25,v28,v30,v31,v32])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[v1,v2,v4,v7,v25,v28,v30,v31,v32])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10];linarith only[v1,v2,v4,v7,v25,v28,v30,v31,v32]
  ·rw [BP76Core.rawMargin_of_check _rm11];linarith only[v1,v2,v4,v7,v25,v28,v30,v31,v32]
  ·rw [BP76Core.rawMargin_of_check _rm12];linarith only[v1,v2,v4,v7,v25,v28,v30,v31,v32]
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20];linarith only[v1,v2,v4,v7,v25,v28,v30,v31,v32]
  ·rw [BP76Core.rawMargin_of_check _rm21];linarith only[v1,v2,v4,v7,v25,v28,v30,v31,v32]
  ·rw [BP76Core.rawMargin_of_check _rm22];linarith only[v1,v2,v4,v7,v25,v28,v30,v31,v32]
theorem uzB{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5675552)
  (height:mixed q f.F<=42*q)(den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3)(ev:exceptionalCount f+3*(three f).card<=296265)
  (smallOnes:count f.k 1<=262535)(S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap:∀ z∈S,G_val f.WF f.k (Az z)<=74000)(fin:((uhD f).card:ℤ)<=45000)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 by
  refine BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native ?_ surplus
  intro z hz
  have h:=gap z hz
  have n:=Int.natCast_nonneg (Az z∩uhD f).card
  change 2600*G_val f.WF f.k (Az z)+2*318*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=221019999+1
  omega
end ProximityPrize.SubmissionBinaryLower.ufn.uADfDeepBig80
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfDeepHigh80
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
  affineMoments 1048575 2892 6386 2893 = ![4186171,8070937688,0,8462979450725756,18358318173486846203,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufcStep1:
  affineMoments 1048575 2892 6386 6387 = ![14292566,54959558164,0,57629200055026448,257246033723594316725,0,0,0]:=by
 apply udB 1048575 2892 6386 2893 1747 0 2892 0 2893 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufcStep2:
  affineMoments 1048575 2892 6386 9279 = ![18474398,85698115244,4033377928,89860874482614870,496202428651212698442,33124922033038718825,31590425845488,5833274397280]:=by
 apply udB 1048575 2892 6386 6387 1446 1 2891 2 2891 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufc:
  affineMoments 1048575 2892 6386 9279 = ![18474398,85698115244,4033377928,89860874482614870,496202428651212698442,33124922033038718825,31590425845488,5833274397280]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2891 6382 2892 = ![4183278,8062571132,0,8454206493451334,18332946781049217779,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ufaStep1:
  affineMoments 1048575 2891 6382 6382 = ![14274613,54851046732,0,57515417711218989,256545588553217927289,0,0,0]:=by
 apply udB 1048575 2891 6382 2892 1745 0 2891 0 2892 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufaStep2:
  affineMoments 1048575 2891 6382 6383 = ![14277504,54869497094,0,57534764295375644,256669058453305699499,0,0,0]:=by
 rw[show (6383:ℕ)=6382+1 by decide,momentsNext,ufaStep1]
 decide+kernel
private theorem ufaStep3:
  affineMoments 1048575 2891 6382 9273 = ![18456444,85568685379,4029193205,89725157597109159,495179686185682456884,33071537680713464655,31539514499685,5825203465375]:=by
 apply udB 1048575 2891 6382 6383 1445 1 2891 2 2889 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ufaStep4:
  affineMoments 1048575 2891 6382 9274 = ![18456445,85568694652,4029196096,89725167320542243,495179776351077444816,33071565791158510499,31539541307928,5825211823256]:=by
 rw[show (9274:ℕ)=9273+1 by decide,momentsNext,ufaStep3]
 decide+kernel
theorem ufa:
  affineMoments 1048575 2891 6382 9274 = ![18456445,85568694652,4029196096,89725167320542243,495179776351077444816,33071565791158510499,31539541307928,5825211823256]:=
 ufaStep4
private abbrev cfg:BP76Core.Cfg :=
 ⟨2025,2892,937,276,367,6386,17954,19448592185,281741999,658321537,658443001,5939915999411919616,
  ⟨true,878,11632725749,107,138,427788,9020253230,20650881827,0,0⟩,⟨true,878,11632725749,107,138,427788,9020253230,36792722710,0,0⟩,
  18474398,85698115244,4033377928,89860874482614870,496202428651212698442,33124922033038718825,31590425845488,5833274397280,18456445,85568694652,4029196096,89725167320542243,495179776351077444816,33071565791158510499,31539541307928,5825211823256,4020667,63425615267,7300586216,18632446201754,7308486900,18656890386750,7316392500,18681356602800,7318443825,18690056955900,16995887860,52913699982255,17026170485,53036473787641,9692447843,26330642942253,9661913041,26225967269029,10560883320,29261773524906,10538471975,29182207036130,10548243992,29215557459686⟩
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
private theorem _aw:cfg.checkAW 9728678850 2892 9723435975 2891 9909891897 (-1874) (-1322) 734=true:=by decide+kernel
private theorem _rm10:cfg.checkRM 1 5 0 (-3231440613286972526152) 12150189597435533 20315738234346348 9906933744208848 (-10662683235466522) (-495398172678304) 418778634522136 3149549801958056 (-2752959335340536)=true:=by decide+kernel
private theorem _rm11:cfg.checkRM 1 42 0 (-3232438757686313220870) 12150188914547068 20316035238922914 9907231333799814 (-10662182844977310) (-495099998436722) 418084414882320 3149549801958056 (-2753108415596088)=true:=by decide+kernel
private theorem _rm12:cfg.checkRM 1 42 37 (-3232779521196469287736) 12150039834291516 20316325198790130 9907521293667030 (-10661978294846862) (-494810038569506) 417970844688864 3149549801958056 (-2752810100357200)=true:=by decide+kernel
private theorem _rm20:cfg.checkRM 2 10 0 (-6462881221665434542188) 24300379176414621 40631476437832684 19813867473368884 (-21325366454736158) (-990796344604052) 837557268407894 6299099599131900 (-5505918666499240)=true:=by decide+kernel
private theorem _rm21:cfg.checkRM 2 84 0 (-6464877510464115931624) 24300377810637691 40632070446985816 19814462652550816 (-21324365673757734) (-990199996120888) 836168829128262 6299099599131900 (-5506216827010344)=true:=by decide+kernel
private theorem _rm22:cfg.checkRM 2 84 74 (-6465559037484428065356) 24300079650126587 40632650366720248 19815042572285248 (-21323956573496838) (-989620076386456) 835941688741350 6299099599131900 (-5505620196532568)=true:=by decide+kernel
theorem paid(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (v2:0<=n₀)
  (v4:0<=n₃)
  (v6:0<=f)
  (v7:0<=r₄)
  (v25:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1053889173119)
  (v27:4364467*n₃+38338*E+1088896*tau+1048580494976<=4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (v29:393693*n₃+728414*E+314632*tau+1048580494976<=4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄)
  (v30:4477129*n₃+728414*E+1015240*tau+1048580232832<=4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄)
  (v34:309003<=t+4*n₀+2*n₁-2*n₃):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[v2,v4,v6,v7,v25,v27,v29,v30,v34])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[v2,v4,v6,v7,v25,v27,v29,v30,v34])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10];linarith only[v2,v4,v6,v7,v25,v27,v29,v30,v34]
  ·rw [BP76Core.rawMargin_of_check _rm11];linarith only[v2,v4,v6,v7,v25,v27,v29,v30,v34]
  ·rw [BP76Core.rawMargin_of_check _rm12];linarith only[v2,v4,v6,v7,v25,v27,v29,v30,v34]
 ·refine⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20];linarith only[v2,v4,v6,v7,v25,v27,v29,v30,v34]
  ·rw [BP76Core.rawMargin_of_check _rm21];linarith only[v2,v4,v6,v7,v25,v27,v29,v30,v34]
  ·rw [BP76Core.rawMargin_of_check _rm22];linarith only[v2,v4,v6,v7,v25,v27,v29,v30,v34]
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
end ProximityPrize.SubmissionBinaryLower.ufn.uADfDeepHigh80
