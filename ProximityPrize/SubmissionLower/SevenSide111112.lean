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
theorem step2_111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 2-1)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 2 1 2 ⟨0,5,1,0⟩
  [6357029] Kq

theorem step4_111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 4 2 2 ⟨0,5,1,0⟩
  [10552325,6422565,20972580] Kq

theorem step6_111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 6-3)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 6 3 4 ⟨0,5,1,0⟩
  [18948101,85991460,44042244,20971650,25297925,10682405,86048867,63045700,83887171] Kq

theorem step8_111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 8 4 10 ⟨0,5,1,0⟩
  [4333573,14680225,104866820,148971556,86050820,83951746,16974853,125837379,41945123,23330853,44041314,170000483,126025796] Kq

theorem step10_111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 10 5 24 ⟨0,5,1,0⟩
  [8388800,505430020,113451013,377490435,65012865,251732996,251797540,83894370,65274885,1006642211,125831234,128000067,1260455971,52756517] Kq

theorem step3_0111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 3-2)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 3 2 12 ⟨1,5,1,0⟩
  [6357030] Kq

theorem step5_0111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 5 3 12 ⟨1,5,1,0⟩
  [20979718,14746630,10616870,25166885] Kq

theorem step7_0111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 7 4 12 ⟨1,5,1,0⟩
  [10559494,25297926,19071014,20971651,86048868,75628613,77661221,62915652] Kq

theorem step9_0111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 9 5 4 ⟨1,5,1,0⟩
  [35790854,234890245,10485922,195102725,128000037,42140678,10747942,106963012,83951747,85985316,170000484,84082757,85984355,356582468] Kq

theorem step11_0111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 11-6)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 11 6 48 ⟨1,5,1,0⟩
  [2894086149,635641862,100663489,1134562308,3273729029,1008795810,253894693,818152454,186974246,587210851,817890434,3399557188,1048707203,754983972,3774941220,1637877827,629407813] Kq

theorem step4_00111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 4-3)∣T (PD00 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 4 3 336 ⟨2,5,1,0⟩
  [4325384,35717159] Kq

theorem step6_00111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (PD00 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 6 4 168 ⟨2,5,1,0⟩
  [83894279,4390920,69272583,52559911,117441574] Kq

theorem step8_00111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (PD00 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 8 5 168 ⟨2,5,1,0⟩
  [35725319,4456456,167904263,170065959,146800772,587333702,471925798,589365349,352322629] Kq

theorem step10_00111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (PD00 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 10 6 168 ⟨2,5,1,0⟩
  [706879495,4521992,5167391750,4347463686,3055624230,1006830599,236978339,337903655,1763713093,2055274628,1411385381,2349006918,4112646245,1763705956,7046497349] Kq

theorem step12_00111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 12-7)∣T (PD00 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 12 7 168 ⟨2,5,1,0⟩
  [440418310,201531399,60820485,31457474,1763844134,203751463,882909284,2642485317,880935044,1235231781,704710693,1321467974,2057502821] Kq

theorem step5_000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 5-4)∣T (PD000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 5 4 1008 ⟨3,5,1,0⟩
  [8519689,39911464] Kq

theorem step7_000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (PD000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 7 5 336 ⟨3,5,1,0⟩
  [62922760,8585225,65078280,52559912,100664359] Kq

theorem step9_000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (PD000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 9 6 112 ⟨3,5,1,0⟩
  [10559496,4456457,63046664,86179880,58720389,251789383,169935911,237043814,117441606] Kq

theorem step11_000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 11-7)∣T (PD000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 11 7 336 ⟨3,5,1,0⟩
  [820125704,17104905,6341796871,5437982727,1321403400,4028702759,631504936,354418852,1763713094,1411385382,2818637957,3523412039,5639372902,8103461958,2116027493] Kq

theorem step13_000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 13-8)∣T (PD000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 13 8 2016 ⟨3,5,1,0⟩
  [2868920327,1887641608,6684681,354421766,354418883,13591781415,1852112936,528548004,19025436742,7400858662,6343893093,4227926054,5813436549,10569908295,15152119910] Kq

theorem step6_0000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 6-5)∣T (PD00001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 6 5 2520 ⟨4,5,1,0⟩
  [12713994,44105769] Kq

theorem step8_0000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (PD00001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 8 6 1260 ⟨4,5,1,0⟩
  [104865801,25362442,127992841,107085865,188744744] Kq

theorem step10_0000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (PD00001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 10 7 504 ⟨4,5,1,0⟩
  [18948105,21233674,176292873,295895081,792854600,176160902,455148584,706805863,301990983] Kq

theorem step12_0000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 12-8)∣T (PD00001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 12 8 420 ⟨4,5,1,0⟩
  [652353545,29687818,5347746824,4657842184,1174602761,3588300840,736362537,1260396615,354418853,3523412040,1008732199,2642477190,5287051367,6543180871,1763705958] Kq

theorem step14_0000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 14-9)∣T (PD00001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 14 9 5040 ⟨4,5,1,0⟩
  [4341121032,3775078409,31850506,505416711,23783940136,3525640233,882901188,31709012039,2113994917,18497142856,10571752487,10571751526,6039865383,7927365766,24664801383] Kq

theorem step7_00000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (PD000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 7 6 5544 ⟨5,5,1,0⟩
  [16908299,48300074] Kq

theorem step9_00000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (PD000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 9 7 5544 ⟨5,5,1,0⟩
  [230694922,84082699,325125130,279052330,461374505] Kq

theorem step11_00000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 11-8)∣T (PD000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 11 8 504 ⟨5,5,1,0⟩
  [10559498,21233675,117572618,237174826,587333705,295765033,125829255,505479272,188744776] Kq

theorem step13_00000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 13-9)∣T (PD000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 13 9 5544 ⟨5,5,1,0⟩
  [5815541770,470089739,50751087625,44755388425,11626808330,35527925801,9045278762,10383007816,38755565641,8306821160,3877634214,27682472071,55367041128,60209300552,16611542119] Kq

theorem step15_00000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 15-10)∣T (PD000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 15 10 11088 ⟨5,5,1,0⟩
  [6228557833,6782394378,119930891,694160392,38757605417,5815730218,1939865797,49828405320,29066788937,14535369768,8304789544,5813371046,16611549287,8304853127,35989422184] Kq

theorem step8_000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (PD0000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 8 7 11088 ⟨6,5,1,0⟩
  [21102604,52494379] Kq

theorem step10_000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD0000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 10 8 1848 ⟨6,5,1,0⟩
  [41951243,21168140,69272587,60948523,92275754] Kq

theorem step12_000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 12-9)∣T (PD0000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 12 9 3696 ⟨6,5,1,0⟩
  [35725323,147062796,604111883,1411579947,3322019914,1478558762,692060296,2770403433,922747977] Kq

theorem step14_000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 14-10)∣T (PD0000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 14 10 1848 ⟨6,5,1,0⟩
  [1377968139,176488460,12733916170,11351951370,3020096523,9229639722,2820931627,2308972617,11073159242,1847593001,1109393575,7612727432,15227551849,14764016713,4154459240] Kq

theorem step16_000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 16-11)∣T (PD0000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 16 11 11088 ⟨6,5,1,0⟩
  [4290789386,5637349387,178651148,463473673,29899235370,4230283307,37371322441,20762067018,9690948649,1939865798,5536548905,12459188328,6643843239,2076311688,23532339305] Kq

theorem step9_0000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (PD00000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 9 8 20592 ⟨7,5,1,0⟩
  [25296909,56688684] Kq

theorem step11_0000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 11-9)∣T (PD00000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 11 9 20592 ⟨7,5,1,0⟩
  [272637964,176357389,492897292,438435884,654312491] Kq

theorem step13_0000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 13-10)∣T (PD00000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 13 10 1584 ⟨7,5,1,0⟩
  [10559500,58982413,188875788,505610284,1132593227,455148587,230686857,924909674,276825162] Kq

theorem step15_0000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 15-11)∣T (PD00000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 15 11 6864 ⟨7,5,1,0⟩
  [3764527116,704970765,36859552779,33153943563,8996979724,27483250731,9817030700,5999960138,35987325003,4800383018,3600810152,23991484553,47985066090,41985049674,11997807721] Kq

theorem step17_0000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 17-12)∣T (PD00000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 17 12 41184 ⟨7,5,1,0⟩
  [11450466315,17666613260,883294221,1201671178,88334278699,10798563372,107961458762,53980954699,25193096234,14394918954,35989233769,7199523015,26990411944,8999010441,53982986346] Kq

theorem step10_00000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 10 9 5148 ⟨8,5,1,0⟩
  [4325390,10551341] Kq

theorem step12_00000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 12-10)∣T (PD000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 12 10 2574 ⟨8,5,1,0⟩
  [20979725,16973838,44106765,39977005,54527020] Kq

theorem step14_00000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 14-11)∣T (PD000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 14 11 5148 ⟨8,5,1,0⟩
  [18948109,176422926,461505549,1386414125,2999058508,1092682796,599785610,2401304683,654312523] Kq

theorem step16_00000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 16-12)∣T (PD000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 16 12 2574 ⟨8,5,1,0⟩
  [1071783949,277151758,11068777484,10034939916,2768438285,8453693484,3462660141,1637883979,11995906124,1310722091,1201668265,7797276810,15596650603,12431983691,3600811114] Kq

theorem step17_00000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 17-13)∣T (PD000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 17 13 18018 ⟨8,5,1,0⟩
  [5509234700,767762445,956694542,1417677835,11723218988,6230966317,17995735115,5998116940,11450459179,7853901867,5997863018,601948329] Kq

theorem step11_000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 11-10)∣T (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 11 10 60060 ⟨9,5,1,0⟩
  [33685519,65077294] Kq

theorem step13_000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 13-11)∣T (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 13 11 20020 ⟨9,5,1,0⟩
  [104865806,100859919,232850446,211943470,293602349] Kq

theorem step15_000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 15-12)∣T (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 15 12 4004 ⟨9,5,1,0⟩
  [10559502,126091279,276956174,925040686,1937899597,648086573,381681803,1528889452,381682764] Kq

theorem step17_000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 17-13)∣T (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 17 13 20020 ⟨9,5,1,0⟩
  [6461464590,2214920207,70464316429,64300845069,17993761806,54905610285,25377898542,9544147020,83970162765,7635732524,8399093930,53435498635,106873094252,78244807756,22902998123] Kq

theorem step12_0000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 12-11)∣T (PD00 (PD000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 12 11 96096 ⟨10,5,1,0⟩
  [37879824,69271599] Kq

theorem step14_0000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 14-12)∣T (PD00 (PD000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 14 12 48048 ⟨10,5,1,0⟩
  [167780367,188940304,404816911,371327023,503317550] Kq

theorem step16_0000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 16-13)∣T (PD00 (PD000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 16 13 24024 ⟨10,5,1,0⟩
  [35725327,692322320,1308754959,4800577583,9814802510,3022062638,1908408460,7635796077,1761608781] Kq

theorem step17_0000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (PD00 (PD000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 17 14 32032 ⟨10,5,1,0⟩
  [1946296335,692387856,6377448462,7214270478,3491955727,3691061294,1478754351,2350909485] Kq

theorem step13_00000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 13-12)∣T (PD00 (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 13 12 148512 ⟨11,5,1,0⟩
  [42074129,73465904] Kq

theorem step15_00000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 15-13)∣T (PD00 (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 15 13 148512 ⟨11,5,1,0⟩
  [356524048,461570065,929104912,857866288,1140851759] Kq

theorem step17_00000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (PD00 (PD0000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 17 14 8736 ⟨11,5,1,0⟩
  [10559504,230948881,381813776,1529020464,3053584463,874578991,587202701,2350973038,503317582] Kq

theorem step17_111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 17-6)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨0,1,3,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩] ⟨ht,hm,h1222,h11113,h11122,True.intro⟩ 17 6 8 ⟨0,5,1,0⟩
  [16842944,18875552,83968004,23339013,44050435,23076993,125897731,85986338,83888225,65078401,170009604,84090916,83959906,38077445,86122563,19267621] Kq


end Seven
end Triple
end Aster71.Contact
end
