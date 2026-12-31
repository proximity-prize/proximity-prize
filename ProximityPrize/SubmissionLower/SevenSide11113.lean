import ProximityPrize.SubmissionLower.SevenSide1111111
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv (R:=Polynomial k) (σ:=Fin 4)
variable[CharP k 2130706433]
namespace Seven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
-- Fix the types of the ring operations throughout these identities.
local infixl:65 (priority := high) " + " => @HAdd.hAdd (Form k) (Form k) (Form k) _
local infixl:70 (priority := high) " * " => @HMul.hMul (Form k) (Form k) (Form k) _
local infixr:80 (priority := high) " ^ " => @HPow.hPow (Form k) ℕ (Form k) _
-- PD and PL record derivative indices from the outside in.
local notation "PD00" t:max => (pd 0 (pd 0 t))
local notation "PD000" t:max => (pd 0 (pd 0 (pd 0 t)))
local notation "PD0000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 t))))
local notation "PD00000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))
local notation "PD000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))
local notation "PD0000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))
local notation "PD00000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))))
local notation "PD000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))))
local notation "PD0000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))))))
local notation "PD00000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))))))
local notation "PD00000000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))))))))
local notation "PD0000000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t))))))))))
local notation "PD000000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))))))
local notation "PD00000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t))))))))
local notation "PD0000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))))
local notation "PD000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t))))))
-- End of the local derivative notation.
theorem step1_1222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 1-0)∣T (pd 1 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 1 0 8 ⟨0,1,3,0⟩
  [6291553] Kq

theorem step3_1222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 3-1)∣T (pd 1 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 3 1 32 ⟨0,1,3,0⟩
  [4194432,18940001] Kq

theorem step5_1222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 5-2)∣T (pd 1 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 5 2 32 ⟨0,1,3,0⟩
  [4259968,50339905,19005537] Kq

theorem step7_1222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 7-3)∣T (pd 1 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 7 3 8 ⟨0,1,3,0⟩
  [4202592,14682176,12656705,6488161] Kq

theorem step2_01222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 2-1)∣T (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 2 1 16 ⟨1,1,3,0⟩
  [6291554] Kq

theorem step4_01222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 4 2 32 ⟨1,1,3,0⟩
  [4194433,18940002,50332738] Kq

theorem step6_01222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 6-3)∣T (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 6 3 80 ⟨1,1,3,0⟩
  [4194464,23134337,41944161] Kq

theorem step8_01222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 8-4)∣T (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 8 4 80 ⟨1,1,3,0⟩
  [12648608,23069824,41951329,23199873] Kq

theorem step3_001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 3-2)∣T (PD00 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 3 2 96 ⟨2,1,3,0⟩
  [18874467,12648516] Kq

theorem step5_001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 5-3)∣T (PD00 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 5 3 160 ⟨2,1,3,0⟩
  [44048420,44042244,20971650,16909317,86048867,21102660,167773251] Kq

theorem step7_001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 7-4)∣T (PD00 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 7 4 480 ⟨2,1,3,0⟩
  [33693701,58720417,167781380,293675044,316735618,35849221,421535811,169871395,335545442,335675491,149094468] Kq

theorem step9_001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 9-5)∣T (PD00 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 9 5 480 ⟨2,1,3,0⟩
  [127942660,25370629,85986307,75563169,127927425,125903876,505421922,190972034,27526149,379586626,1006699618] Kq

theorem step4_0001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 4-3)∣T (PD000 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 4 3 160 ⟨3,1,3,0⟩
  [10616870,23068772,25231429] Kq

theorem step6_0001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 6-4)∣T (PD000 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 6 4 160 ⟨3,1,3,0⟩
  [27336710,52430853,77602853,25297926,20971651,86048868,37879877,125830212] Kq

theorem step8_0001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 8-5)∣T (PD000 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 8 5 160 ⟨3,1,3,0⟩
  [4333574,127935493,25165986,100730885,125902885,19072006,12845094,127934532,127991939,65013796,167903332,102957125,83887203] Kq

theorem step10_0001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 10-6)∣T (PD000 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 10 6 1280 ⟨3,1,3,0⟩
  [379600901,75702278,482348036,302064645,113311906,75636773,65274886,15007782,85991523,190841986,880877636,127935524,945883172,251660355,295895140] Kq

theorem step5_00001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 5-4)∣T (PD0000 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 5 4 560 ⟨4,1,3,0⟩
  [41951239,44171303,88145990,60817509] Kq

theorem step7_00001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 7-5)∣T (PD0000 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 7 5 1120 ⟨4,1,3,0⟩
  [18948103,23330824,354420742,589307942,201458695,19071015,146800772,352452678,589365349,704644165] Kq

theorem step9_00001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 9-6)∣T (PD0000 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 9 6 5600 ⟨4,1,3,0⟩
  [186785799,31784968,3055559686,2936080390,4580253734,673383431,1056964771,1090781223,3877642309,5140185220,2116028453,5287116870,7633764453,2348811364] Kq

theorem step11_00001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 11-7)∣T (PD0000 (pd 1 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 11 7 560 ⟨4,1,3,0⟩
  [29376518,58925063,4587528,117443589,29360322,354557990,178323619,94699559,295706724,880877637,587333764,354427941,440664134,883097701] Kq

theorem step6_000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 6-5)∣T (PD000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 6 5 1344 ⟨5,1,3,0⟩
  [88088584,115474472,201392199,119537766] Kq

theorem step8_000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 8-6)∣T (PD000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 8 6 224 ⟨5,1,3,0⟩
  [16850952,10747913,69208071,42075144,119545895,10682408,29360261,84017223,119603302,117441606] Kq

theorem step10_000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 10-7)∣T (PD000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 10 7 1344 ⟨5,1,3,0⟩
  [190980104,19202057,402662407,203491335,402726951,314834984,176160932,1059070022,706742310,706805893,1008926791,1057095782,1409352774] Kq

theorem step12_000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 12-8)∣T (PD000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 12 8 336 ⟨5,1,3,0⟩
  [12599303,50536456,8781833,58723334,29360323,253894695,115671080,178323620,528556102,178267174,178266213,528613509,440664135,765657190] Kq

theorem step7_0000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 7-6)∣T (PD0000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 7 6 4032 ⟨6,1,3,0⟩
  [234889225,354549801,566296648,304087143] Kq

theorem step9_0000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 9-7)∣T (PD0000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 9 7 6720 ⟨6,1,3,0⟩
  [880877577,350486538,1889536008,1258423305,3399491624,421724201,2831286344,880803974,3525378151,3019899975] Kq

theorem step11_0000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 11-8)∣T (PD0000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 11 8 6720 ⟨6,1,3,0⟩
  [1092755465,174391306,2264933384,1134626824,1887510568,2307129385,4531953735,1056964773,6608322632,3021998119,4406182022,7046561895,6039864391] Kq

theorem step13_0000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 13-9)∣T (PD0000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 13 9 1344 ⟨6,1,3,0⟩
  [37765128,251863049,71696394,201329671,1134698536,765788201,176160964,2114003015,1059127461,2642673736,606086183,706748518,2994864262,4230152295] Kq

theorem step8_00000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 8-7)∣T (PD00000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 8 7 960 ⟨7,1,3,0⟩
  [50339850,86114346,125894729,65011816] Kq

theorem step10_00000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 10-8)∣T (PD00000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 10 8 10560 ⟨7,1,3,0⟩
  [1753292810,652476427,2770339849,1937900554,5077213225,925040682,4844552265,1384120455,5538644072,4152362056] Kq

theorem step12_00000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 12-9)∣T (PD00000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 12 9 10560 ⟨7,1,3,0⟩
  [1847730186,447021067,3690996745,1847658505,2768314409,4844683306,6230646856,12920750153,4154460200,1937768614,8306884743,13841334376,8304788552] Kq

theorem step14_00000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 14-10)∣T (PD00000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 14 10 960 ⟨7,1,3,0⟩
  [20987913,209920010,88473611,125832200,883040297,824508458,176160965,1510023240,2642673737,379593768,1059127462,505421927,2894200967,4028825704] Kq

theorem step9_000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 9-8)∣T (PD000000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 9 8 7920 ⟨8,1,3,0⟩
  [377495563,681705515,968949834,463470697] Kq

theorem step11_000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 11-9)∣T (PD000000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 11 9 5280 ⟨8,1,3,0⟩
  [989929483,358875148,1293944842,939656203,2401247274,589496363,2583822410,692060296,2770403433,1845494857] Kq

theorem step13_000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 13-10)∣T (PD000000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 13 10 5280 ⟨8,1,3,0⟩
  [958537739,325386252,1845502986,924911626,1291919402,3053715499,2770346057,7753367626,1847593001,1107296423,4846583944,8304853097,3691054153] Kq

theorem step15_000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 15-11)∣T (PD000000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 15 11 7920 ⟨8,1,3,0⟩
  [138428426,1937973259,1116078092,922749961,7753310250,9515106347,12457156681,29066788938,2770347049,1937768646,4154466408,11628773543,31142838408,42910023785] Kq

theorem step10_0000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 10-9)∣T (PD0000000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 10 9 5280 ⟨9,1,3,0⟩
  [230694924,442630188,604045387,278921322] Kq

theorem step12_0000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 12-10)∣T (PD0000000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 12 10 22880 ⟨9,1,3,0⟩
  [4580253708,1617166349,5236590603,3926000652,9816776747,3055747116,11777736779,2998927497,11997872234,7197426762] Kq

theorem step14_0000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 14-11)∣T (PD0000000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 14 11 22880 ⟨9,1,3,0⟩
  [4200734732,1881473037,7851746315,3928033291,5234565163,16030892076,10798243914,39260979275,7199524906,5398069416,23993581705,41985114218,14394917962] Kq

theorem step16_0000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 16-12)∣T (PD0000000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 16 12 880 ⟨9,1,3,0⟩
  [12599307,235085836,176553997,92277770,908206123,1411711020,1384194122,4152623179,278930474,463478889,276824263,1663107240,4383178889,6000148586] Kq

theorem step11_00000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 11-10)∣T (PD00000000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 11 10 4576 ⟨10,1,3,0⟩
  [184557581,371327021,490799180,220201067] Kq

theorem step13_00000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 13-11)∣T (PD00000000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 13 11 4576 ⟨10,1,3,0⟩
  [947986445,329515022,983566348,755106829,1855987756,706936877,2453798988,599785610,2401304683,1308623947] Kq

theorem step15_00000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 15-12)∣T (PD00000000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 15 12 4576 ⟨10,1,3,0⟩
  [841097229,480575502,1526735884,765528076,981540908,3775135789,1965039691,8999075916,1310722091,1199571113,5400232074,9596698731,2617312331] Kq

theorem step17_00000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 17-13)∣T (PD00000000001 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 17 13 4576 ⟨10,1,3,0⟩
  [54542348,1308827661,1233518606,436210699,4909572140,9414443053,7197499467,26990608460,1310729259,2401247338,1799356616,10798301353,28190048394,38388564075] Kq

theorem step12_000000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 12-11)∣T (PD00 (PD0000000001 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 12 11 8736 ⟨11,1,3,0⟩
  [327163918,681705518,880869453,383778924] Kq

theorem step14_000000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 14-12)∣T (PD00 (PD0000000001 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 14 12 14560 ⟨11,1,3,0⟩
  [3061915662,1034158095,2938112013,2306999310,5580529709,2518876206,8074166349,1908408459,7635796076,3816817740] Kq

theorem step16_000000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 16-13)∣T (PD00 (PD0000000001 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 16 13 14560 ⟨11,1,3,0⟩
  [2644647950,1864695823,4697629709,2350974989,2936086573,13841465390,5727330380,32298434637,3818915884,4198498474,19086246027,34351480940,7633699916] Kq

theorem step17_000000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 17-14)∣T (PD00 (PD0000000001 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 17 14 4324320 ⟨11,1,3,0⟩
  [67293429773,642143952910,412923330575,522522201100,2868780343341,1565855645742,5416062885964,1753682804813,1567568700460,1763371393131,25190990025,125955014826] Kq

theorem step13_0000000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 13-12)∣T (PD00 (PD00000000001 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 13 12 21840 ⟨12,1,3,0⟩
  [763371535,1638006831,2076246094,882901101] Kq

theorem step15_0000000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 15-13)∣T (PD00 (PD00000000001 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 15 13 14560 ⟨12,1,3,0⟩
  [3070304271,1008992272,2770339854,2214724623,5286928430,2770534447,8304853070,1908408460,7635796077,3523216461] Kq

theorem step17_0000000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 17-14)∣T (PD00 (PD00000000001 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 17 14 14560 ⟨12,1,3,0⟩
  [2602704911,2217017360,4529857550,2267088910,2768314414,15686959151,5286928461,35989422158,3525314605,4580180139,20994654348,38168297581,7046497357] Kq

theorem step14_00000000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 14-13)∣T (PD000 (PD00000000001 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 14 13 4480 ⟨13,1,3,0⟩
  [146808848,325189680,402718799,169869422] Kq

theorem step16_00000000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 16-14)∣T (PD000 (PD00000000001 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 16 14 38080 ⟨13,1,3,0⟩
  [7986028560,2539913233,6847203343,5561779216,13121888303,7845642288,22246719567,4991221901,19967049838,8556381262] Kq

theorem step17_00000000000001222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 17-15)∣T (PD000 (PD00000000001 (pd 2 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 17 15 495040 ⟨13,1,3,0⟩
  [58540040208,17396203537,155728289839,14902624304,102676570190,37077844047,25954353324,64888045709] Kq

theorem step17_1222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 17-4)∣T (pd 1 (pd 2 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 17 4 8 ⟨0,1,3,0⟩
  [6294560,14696481,12593153,12592192,10554369,14753888,4391040,12722241,6553697] Kq


end Seven
end Triple
end Aster71.Contact
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv (R:=Polynomial k) (σ:=Fin 4)
variable[CharP k 2130706433]
namespace Seven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
-- Fix the types of the ring operations throughout these identities.
local infixl:65 (priority := high) " + " => @HAdd.hAdd (Form k) (Form k) (Form k) _
local infixl:70 (priority := high) " * " => @HMul.hMul (Form k) (Form k) (Form k) _
local infixr:80 (priority := high) " ^ " => @HPow.hPow (Form k) ℕ (Form k) _
-- PD and PL record derivative indices from the outside in.
local notation "PD00" t:max => (pd 0 (pd 0 t))
local notation "PD000" t:max => (pd 0 (pd 0 (pd 0 t)))
local notation "PD0000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 t))))
local notation "PD00000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))
local notation "PD000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))
local notation "PD0000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))
local notation "PD00000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))))
local notation "PD000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))))
local notation "PD0000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))))))
local notation "PD00000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))))))
local notation "PD000000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))))))))
local notation "PD0000000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t))))))))))
local notation "PD000000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))))))
local notation "PD00000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t))))))))
local notation "PD0000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))))
local notation "PD000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t))))))
local notation "PD00001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))
-- End of the local derivative notation.
theorem step2_11113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 2-1)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 2 1 6 ⟨0,4,0,1⟩
  [4260868] Kq

theorem step4_11113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 4 2 6 ⟨0,4,0,1⟩
  [10487811,4326404] Kq

theorem step6_11113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 6-3)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 6 3 6 ⟨0,4,0,1⟩
  [18883587,12584994,4391940] Kq

theorem step9_11113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 9 4 60 ⟨0,4,0,1⟩
  [167788547,27328672,41944192,44244996,83889154,251666529,125831233,169944067,63045761,421594209,42206212] Kq

theorem step3_011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 3-2)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 3 2 30 ⟨1,4,0,1⟩
  [4260869] Kq

theorem step5_011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 5 3 60 ⟨1,4,0,1⟩
  [23070724,16909317] Kq

theorem step7_011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 7 4 42 ⟨1,4,0,1⟩
  [19013637,56632324,6357122,16974853,27271235,25167907,8389730,8519779] Kq

theorem step10_011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 10 5 180 ⟨1,4,0,1⟩
  [4194496,566247428,128131077,253758467,102826145,125830273,505488388,128065572,167780450,125960322,126092293,505422883,127928386,253829187,1006700579,253822050,63176772] Kq

theorem step4_0011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 4-3)∣T (PD00 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 4 3 90 ⟨2,4,0,1⟩
  [4260870] Kq

theorem step6_0011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (PD00 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 6 4 30 ⟨2,4,0,1⟩
  [6365190,6293509,4326406] Kq

theorem step8_0011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (PD00 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 8 5 360 ⟨2,4,0,1⟩
  [94511110,301999109,14680226,304154629,52502565,100860934,10747942,65019972,42008707,125831204,44171364,50528325] Kq

theorem step11_0011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 11-6)∣T (PD00 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 11 6 90 ⟨2,4,0,1⟩
  [289423365,61022214,4194497,20974596,253830149,65077410,102899749,63177734,6619174,167780451,62915714,377561156,209846403,694166564,503384100,125831235,212009060,63176773,505480291] Kq

theorem step5_00011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 5-4)∣T (PD000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 5 4 210 ⟨3,4,0,1⟩
  [6299655,4260871] Kq

theorem step7_00011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (PD000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 7 5 1680 ⟨3,4,0,1⟩
  [102834183,6553608,119539718,134349831] Kq

theorem step9_00011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (PD000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 9 6 3360 ⟨3,4,0,1⟩
  [555884551,4521992,1644176390,1763772422,354492454,671286279,119537827,153354279,354426949,440467588,704645157,587399238,589430885] Kq

theorem step12_00011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 12-7)∣T (PD000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 12 7 1680 ⟨3,4,0,1⟩
  [5402279942,1008934919,4587528,234884101,117440706,4699792390,2351046694,1174668295,1411448995,203751463,2348818532,7046504517,4404150404,11981038629,9160427557,1761869894,1174406275,4699914341,1761609796,8222999652] Kq

theorem step6_000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 6-5)∣T (PD00001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 6 5 420 ⟨4,4,0,1⟩
  [6299656,4260872] Kq

theorem step8_000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (PD00001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 8 6 1260 ⟨4,4,0,1⟩
  [39919624,6553609,52430855,63046664] Kq

theorem step10_000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (PD00001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 10 7 5040 ⟨4,4,0,1⟩
  [568467464,17104905,1610621959,1814104071,755172360,404824103,316932136,178258084,354426950,704645158,704708741,1006829639,1059192934] Kq

theorem step13_000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 13-8)∣T (PD00001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 13 8 3780 ⟨4,4,0,1⟩
  [12079611911,2078482440,29753353,352324614,10571817991,2642674696,352321731,6042034215,795148328,3701538980,15854542918,25369256998,4227866725,20082395174,11098259589,5285085255,12333547622,3170895941,2642412676,16913597541] Kq

theorem step7_0000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (PD000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 7 6 756 ⟨5,4,0,1⟩
  [6299657,4260873] Kq

theorem step9_0000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (PD000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 9 7 2520 ⟨5,4,0,1⟩
  [44113929,10747914,65013768,84018185] Kq

theorem step11_0000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 11-8)∣T (PD000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 11 8 30240 ⟨5,4,0,1⟩
  [2434932745,172294154,6794781704,7929399304,3523413001,1889607720,2309226537,1512054855,1059061925,6606225480,3019900967,4404084870,7048659047] Kq

theorem step14_0000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 14-9)∣T (PD000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 14 9 7560 ⟨5,4,0,1⟩
  [23970463752,3819118601,117833738,503319559,21141464072,5285086217,13214294056,2351235113,880804036,31709012039,8457879717,13212319816,48320488487,7046439014,39258753063,24662638726,28188016743,5284825158,5284824197,31711102054] Kq

theorem step8_00000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (PD0000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 8 7 1260 ⟨6,4,0,1⟩
  [6299658,4260874] Kq

theorem step10_00000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD0000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 10 8 13860 ⟨6,4,0,1⟩
  [140582922,44302347,232785929,323093514] Kq

theorem step12_00000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 12-9)∣T (PD0000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 12 9 55440 ⟨6,4,0,1⟩
  [3324125194,444923915,9227478025,11075127305,5167580170,2770411561,4846780458,2078285896,12918653001,4152363048,1939865766,8304787591,13843431528] Kq

theorem step15_00000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 15-10)∣T (PD0000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 15 10 13860 ⟨6,4,0,1⟩
  [43599806473,6461530122,352714763,692063240,38757540873,9689105418,25839149097,5815730218,1937768645,58133127240,29066788937,85125506088,70590203944,17442078886,11072970855,49828462727,58135347304,8304724039,9688843398,55366976615] Kq

theorem step9_000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (PD00000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 9 8 1980 ⟨7,4,0,1⟩
  [6299659,4260875] Kq

theorem step11_000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 11-9)∣T (PD00000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 11 9 7920 ⟨7,4,0,1⟩
  [52502539,23330828,94373898,134349835] Kq

theorem step13_000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 13-10)∣T (PD00000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 13 10 31680 ⟨7,4,0,1⟩
  [1461854219,323289100,4060095498,4984997898,2416116747,1294016554,3055812651,924852297,7751270474,1845495849,1109393575,4844486792,8306950249] Kq

theorem step16_000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 16-11)∣T (PD00000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 16 11 23760 ⟨7,4,0,1⟩
  [74188865546,10269958155,881197068,922749961,66439947274,16609707019,46508679210,12686000171,99656736841,58133315658,141182379049,3875537094,119034415145,16609452136,33221050535,93428252808,110731919465,12457085000,16609444999,91354104936] Kq

theorem step10_0000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD000000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 10 9 2970 ⟨8,4,0,1⟩
  [6299660,4260876] Kq

theorem step12_0000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 12-10)∣T (PD000000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 12 10 12870 ⟨8,4,0,1⟩
  [56696844,31719437,111151115,163709964] Kq

theorem step14_0000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 14-11)∣T (PD000000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 14 11 154440 ⟨8,4,0,1⟩
  [5618409484,1879375885,15703483403,19631507467,9814869004,5236662315,16032989228,3600818250,39258882123,7197427754,5400166568,23991484553,41987211370] Kq

theorem step17_0000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 17-12)∣T (PD000000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 17 12 38610 ⟨8,4,0,1⟩
  [119739006987,15542198284,1938161677,1199574026,107963556875,26990609420,78519607339,25193414700,161942151242,107961647179,223122301994,190731847722,23991427177,7197425863,59380924584,164941136009,197931499626,17993566281,26990347400,143950677097] Kq

theorem step11_00000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 11-10)∣T (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 11 10 4290 ⟨9,4,0,1⟩
  [6299661,4260877] Kq

theorem step13_00000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 13-11)∣T (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 13 11 8580 ⟨9,4,0,1⟩
  [27336717,19136526,56625164,84018189] Kq

theorem step15_00000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 15-12)∣T (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 15 12 34320 ⟨9,4,0,1⟩
  [1008869389,478478350,2835358732,3600877580,1845691405,983638060,3777232941,656416843,8996978764,1308624939,1201668265,5398134922,9598795883] Kq

theorem step17_00000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 17-13)∣T (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 17 13 411840 ⟨9,4,0,1⟩
  [263523942412,76003090445,782630926,13524536331,287899198476,88583963661,4909572140,9414443053,107963555915,26990608460,126938522667,240786671659,74373406826,1799356616,10798301353,602013834,57581504586] Kq

theorem step12_000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 12-11)∣T (PD00 (PD000000001 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 12 11 6006 ⟨10,4,0,1⟩
  [6299662,4260878] Kq

theorem step14_000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 14-12)∣T (PD00 (PD000000001 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 14 12 30030 ⟨10,4,0,1⟩
  [65085454,52690959,148899853,230818830] Kq

theorem step16_000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 16-13)∣T (PD00 (PD000000001 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 16 13 120120 ⟨10,4,0,1⟩
  [2896306190,1862598671,8220845069,10571810829,5536678926,2938183725,13843562542,1910513740,32296337485,3816818732,4200595626,19084148875,34353578092] Kq

theorem step17_000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (PD00 (PD000000001 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 17 14 18018 ⟨10,4,0,1⟩
  [1233141773,379789326,103153679,381684748,1939940365,830735374] Kq

theorem step13_0000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 13-12)∣T (PD00 (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 13 12 8190 ⟨11,4,0,1⟩
  [6299663,4260879] Kq

theorem step15_0000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 15-13)∣T (PD00 (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 15 13 43680 ⟨11,4,0,1⟩
  [69279759,65273872,169871374,268567567] Kq

theorem step17_0000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (PD00 (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 17 14 131040 ⟨11,4,0,1⟩
  [2636259343,2214920208,7549756430,9816836110,5234689039,2770411566,15689056303,1763713101,35987325006,3523217453,4582277291,20992557196,38170394733] Kq

theorem step14_00000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 14-13)∣T (PD000 (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 14 13 10920 ⟨12,4,0,1⟩
  [6299664,4260880] Kq

theorem step16_00000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 16-14)∣T (PD000 (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 16 14 185640 ⟨12,4,0,1⟩
  [216080400,233046033,572524559,927073296] Kq

theorem step17_00000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 17-15)∣T (PD000 (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 17 15 185640 ⟨12,4,0,1⟩
  [499261456,463798289,1142957071,927138832] Kq

theorem step17_11113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 17-5)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩] ⟨ht,hm,h1222,True.intro⟩ 17 5 6 ⟨0,4,0,1⟩
  [6299776,16859139,4260992,6561796,27273218,25234434,16786497,18942017,19014659,4523012] Kq


end Seven
end Triple
end Aster71.Contact
end
end
