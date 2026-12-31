import ProximityPrize.SubmissionLower.SevenSide1111111
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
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
theorem step2_11122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 2-1)∣T (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 2 1 4 ⟨0,3,2,0⟩
  [4259907] Kq

theorem step4_11122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 4 2 16 ⟨0,3,2,0⟩
  [4194433,18940002,16908355] Kq

theorem step6_11122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 6-3)∣T (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 6 3 40 ⟨0,3,2,0⟩
  [10485920,86056995,21037185,127934530,42139715] Kq

theorem step9_11122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 9 4 80 ⟨0,3,2,0⟩
  [83902467,10551456,169872386,421535841,379586625,170008611,65142913,503325730,253829186,755041377,84148291] Kq

theorem step3_011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 3-2)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 3 2 12 ⟨1,3,2,0⟩
  [4194403] Kq

theorem step5_011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 5 3 32 ⟨1,3,2,0⟩
  [44048420,4194434,18940003,21102660] Kq

theorem step7_011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 7 4 40 ⟨1,3,2,0⟩
  [42082309,12583073,146809860,44105858,44237829,41951299,85985315,41944162] Kq

theorem step10_011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 10 5 120 ⟨1,3,2,0⟩
  [10485952,757088260,188948485,125832195,151060641,190841985,755049476,589308002,253886594,191104005,1006642211,127928386,125902915,1260455971,1006699618] Kq

theorem step4_0011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 4-3)∣T (PD00 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 4 3 48 ⟨2,3,2,0⟩
  [4194404] Kq

theorem step6_0011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (PD00 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 6 4 240 ⟨2,3,2,0⟩
  [16850950,127934501,19071014,20971651,86048868,113377349] Kq

theorem step8_0011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (PD00 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 8 5 240 ⟨2,3,2,0⟩
  [184688646,404759557,37748898,503384069,102834213,203621382,17039398,314581060,86048899,253757476,44171364] Kq

theorem step11_0011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 11-6)∣T (PD00 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 11 6 120 ⟨2,3,2,0⟩
  [203440133,54730758,10485953,83889156,251732997,75563170,52568101,65274886,8716326,85991523,65012866,377561156,44171395,127935524,253823012,125831235,86179940] Kq

theorem step5_00011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 5-4)∣T (PD000 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 5 4 560 ⟨3,3,2,0⟩
  [16785415,19005479,29425734] Kq

theorem step7_00011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (PD000 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 7 5 2240 ⟨3,3,2,0⟩
  [151068679,8650760,589307942,220397607,146800772,822214726,589365349] Kq

theorem step9_00011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (PD000 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 9 6 2240 ⟨3,3,2,0⟩
  [604119047,15007752,706749446,1291913222,941695014,673383431,234881187,168034343,1409294405,589365380,706742309] Kq

theorem step12_00011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 12-7)∣T (PD000 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 12 7 3920 ⟨3,3,2,0⟩
  [5433737222,1275273223,23461896,1702890501,383779010,7046505478,589439014,1763968007,2936078499,654639143,1470111844,7927308357,3525443716,2996839461,6343952421,1617166406,1763705987,881000549,3523217476] Kq

theorem step6_000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 6-5)∣T (PD0000 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 6 5 1120 ⟨4,3,2,0⟩
  [20979720,27394088,33620039] Kq

theorem step8_000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (PD0000 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 8 6 560 ⟨4,3,2,0⟩
  [29433864,4456457,85991463,61014056,29360261,167903303,119603302] Kq

theorem step10_000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (PD0000 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 10 7 5040 ⟨4,3,2,0⟩
  [453124104,48562185,402662407,302057479,379782152,1914773543,251920424,352321700,1761615942,354420774,882966661,251854919] Kq

theorem step13_000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 13-8)∣T (PD0000 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 13 8 20160 ⟨4,3,2,0⟩
  [23557324807,4718796808,308674569,5989469190,31709012999,7929594888,2468348099,5549391912,17439981732,28538118214,12685681702,4229963877,26426279974,26954825861,15856828487,18673238118,15854471237,7929332868] Kq

theorem step7_0000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (PD000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 7 6 2016 ⟨5,3,2,0⟩
  [25174025,35782697,37814344] Kq

theorem step9_0000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (PD000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 9 7 20160 ⟨5,3,2,0⟩
  [796991497,205783050,1889542184,2099445801,5096210504,880803974,3525378151] Kq

theorem step11_0000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 11-8)∣T (PD000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 11 8 6720 ⟨5,3,2,0⟩
  [251797513,73728010,1006642184,505481224,2141265960,209977385,1509957703,352321701,440598600,882966662] Kq

theorem step14_0000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 14-9)∣T (PD000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 14 9 30240 ⟨5,3,2,0⟩
  [30389846024,5117255689,853934090,6543117319,42278659080,10572006409,2642550824,11744378921,4406116548,31709012039,29595074725,34353709128,16611550247,3525320806,33221052455,51969654918,45801996391,21139294278,10571744389] Kq

theorem step8_00000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (PD0000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 8 7 3360 ⟨6,3,2,0⟩
  [29368330,44171306,42008649] Kq

theorem step10_00000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD0000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 10 8 36960 ⟨6,3,2,0⟩
  [1107369994,440664075,2308972585,3693281322,8074166345,1384120455,5538644072] Kq

theorem step12_00000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 12-9)∣T (PD0000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 12 9 92400 ⟨6,3,2,0⟩
  [1799495690,996474891,13841212425,10152380425,2583888906,24454963241,1615069226,14533271624,6459424841,2076182568,3875537062,9691005063] Kq

theorem step15_00000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 15-10)∣T (PD0000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 15 10 92400 ⟨6,3,2,0⟩
  [81203838985,11303854090,3995467787,15225326600,116266181641,29068887050,12918595625,46506770474,15504244933,74742571080,135646150729,45678076968,87201744936,100764024998,5538586727,191010832519,188240560232,58133055559,29068625030] Kq

theorem step9_000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (PD00000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 9 8 5280 ⟨7,3,2,0⟩
  [33562635,52559915,46202954] Kq

theorem step11_000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 11-9)∣T (PD00000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 11 9 21120 ⟨7,3,2,0⟩
  [486613003,272891916,924852266,1998782507,4060217418,692060296,2770403433] Kq

theorem step13_000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 13-10)∣T (PD00000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 13 10 31680 ⟨7,3,2,0⟩
  [402792459,325386252,4244644874,3600877578,1208157195,7015047210,235143211,3690995785,2214789194,922748969,1107296423,2770403464] Kq

theorem step16_000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 16-11)∣T (PD00000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 16 11 174240 ⟨7,3,2,0⟩
  [135784316938,15301025803,10395975692,22607301641,199313400842,49830691851,29897138218,107810717739,112113819721,311429431370,78896964649,32944160966,143950678057,4154466408,209279058087,417314504840,438766338153,99656665160,49830429831] Kq

theorem step10_0000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD000000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 10 9 7920 ⟨8,3,2,0⟩
  [37756940,60948524,50397259] Kq

theorem step12_0000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 12-10)∣T (PD000000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 12 10 102960 ⟨8,3,2,0⟩
  [1853956108,1380188173,3273662507,9162653740,17666539595,2998927497,11997872234] Kq

theorem step14_0000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 14-11)∣T (PD000000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 14 11 120120 ⟨8,3,2,0⟩
  [1199710220,1118109709,13958652939,12870289419,4907533324,22466863147,10796146762,8179089483,3598714922,3598713000,8998944905] Kq

theorem step17_0000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 17-12)∣T (PD000000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 17 12 34320 ⟨8,3,2,0⟩
  [23993532427,2126716940,2644901901,3598715914,35987203083,8999142412,6543253547,25191317548,17993637962,71976616011,14396957738,25193154602,7199523015,44983976104,92968976521,101963726954,17993566281,8998880392] Kq

theorem step11_00000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 11-10)∣T (PD0000000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 11 10 11440 ⟨9,3,2,0⟩
  [41951245,69337133,54591564] Kq

theorem step13_00000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 13-11)∣T (PD0000000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 13 11 22880 ⟨9,3,2,0⟩
  [327229453,310640654,547364908,1914896429,3544318028,599785610,2401304683] Kq

theorem step15_00000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 15-12)∣T (PD0000000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 15 12 45760 ⟨9,3,2,0⟩
  [402792461,379912206,4580189196,4473292812,1845691405,7308648492,254017581,3271565387,2999124044,1308624939,1199571113,3001090186] Kq

theorem step17_00000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 17-13)∣T (PD0000000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 17 13 183040 ⟨9,3,2,0⟩
  [31025283084,18220261389,6218448910,6545214475,140133933100,21592604717,179935715403,2999189580,64124625963,41875998763,59980652650,12597592264,56379900073,62979702922] Kq

theorem step12_000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 12-11)∣T (PD00000000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 12 11 16016 ⟨10,3,2,0⟩
  [46145550,77725742,58785869] Kq

theorem step14_000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 14-12)∣T (PD00000000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 14 12 80080 ⟨10,3,2,0⟩
  [922820622,1082392591,1470111789,6293749806,11303780429,1908408459,7635796076] Kq

theorem step16_000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 16-13)∣T (PD00000000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 16 13 360360 ⟨10,3,2,0⟩
  [2957123598,2594504719,31121744909,31711102989,13841400846,49620787245,3462660142,20992499788,22607495245,9542043692,8396996778,20994654347] Kq

theorem step17_000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (PD00000000001 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 17 14 600600 ⟨10,3,2,0⟩
  [18232655885,109207298062,65282637839,75191290892,480921133101,237930610734,818707243084,247067836493,225575969836,251912003691,12595495113] Kq

theorem step13_0000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 13-12)∣T (PD00 (PD0000000001 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 13 12 21840 ⟨11,3,2,0⟩
  [50339855,86114351,62980174] Kq

theorem step15_0000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 15-13)∣T (PD00 (PD0000000001 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 15 13 174720 ⟨11,3,2,0⟩
  [1644240911,2328100880,2518687790,12920750127,22649372750,3816816780,15269429357] Kq

theorem step17_0000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (PD00 (PD0000000001 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 17 14 291200 ⟨11,3,2,0⟩
  [2281840655,1801781264,21810390030,22986950670,10469180431,34898780206,3693346863,14092869709,17448501326,7046432813,6106906795,15269429388] Kq

theorem step14_00000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 14-13)∣T (PD00 (PD00000000001 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 14 13 29120 ⟨12,3,2,0⟩
  [54534160,94502960,67174479] Kq

theorem step16_00000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 16-14)∣T (PD00 (PD00000000001 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 16 14 247520 ⟨12,3,2,0⟩
  [1925259280,3229876241,2854232111,17257660464,29662249039,4991221901,19967049838] Kq

theorem step17_00000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 17-15)∣T (PD00 (PD00000000001 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 17 15 247520 ⟨12,3,2,0⟩
  [3068272656,2999255057,10267729967,9414377520,8558485582,7415726159] Kq

theorem step17_11122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 17-5)∣T (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩] ⟨ht,hm,h1222,h11113,True.intro⟩ 17 5 4 ⟨0,3,2,0⟩
  [4276227,6422688,6293600,8455296,25182242,39856130,12586017,25234434,14689345,12656737,14747713,10690595,14819394,4522051] Kq


end Seven
end Triple
end Aster71.Contact
end
