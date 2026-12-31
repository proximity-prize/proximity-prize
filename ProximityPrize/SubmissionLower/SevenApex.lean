import ProximityPrize.SubmissionLower.SevenSide1111111
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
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
section
namespace Triple
local notation "pd" => MvPolynomial.pderiv (R:=Polynomial k) (σ:=Fin 4)
variable[CharP k 2130706433]
namespace Seven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
section
-- Fix the types of the ring operations throughout these identities.
local infixl:65 (priority := high) " + " => @HAdd.hAdd (Form k) (Form k) (Form k) _
local infixl:70 (priority := high) " * " => @HMul.hMul (Form k) (Form k) (Form k) _
local infixr:80 (priority := high) " ^ " => @HPow.hPow (Form k) ℕ (Form k) _
-- PD and PL record derivative indices from the outside in.
local notation "PD00000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))
local notation "PD0000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))))))
local notation "PD000000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))))))))
local notation "PD0000000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))))))))
local notation "PD0000000000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))))))))))
local notation "PD00000000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))))))))
local notation "PD000000000011" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t))))))))))))
local notation "PD0000000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t))))))))))
local notation "PD00000000011" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t)))))))))))
local notation "PD0000000011" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t))))))))))
local notation "PD000000011" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t)))))))))
local notation "PL00000" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 t)))))
local notation "PL0000000" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 t)))))))
local notation "PL00000000" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 t))))))))
local notation "PL000001" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 t))))))
local notation "PL003" t:max => (partial_local 0 (partial_local 0 (partial_local 3 t)))
local notation "PL1" t:max => (partial_local 1 t)
local notation "PL13" t:max => (partial_local 1 (partial_local 3 t))
local notation "PL2" t:max => (partial_local 2 t)
-- End of the local derivative notation.
theorem apex8_0000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000001111111:(pd 0 (PD00000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (PD000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨6,7,0,0⟩] ⟨ht,hm,h0000001111111,True.intro⟩ 8 7 1584 ⟨7,5,1,0⟩
  [6291500] Kq

theorem apex12_0000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000001111111:(pd 0 (PD00000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0)
  (h:z^m∣T H):z^(min m 12-10)∣T (PD000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨6,7,0,0⟩] ⟨ht,hm,h0000001111111,True.intro⟩ 12 10 792 ⟨7,5,1,0⟩
  [4268044,25174059,19071020] Kq

theorem apex14_0000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000001111111:(pd 0 (PD00000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0)
  (h:z^m∣T H):z^(min m 14-11)∣T (PD000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨6,7,0,0⟩] ⟨ht,hm,h0000001111111,True.intro⟩ 14 11 20592 ⟨7,5,1,0⟩
  [711073804,470089741,5234565163,1965293612,7199531082,3600812074,7197492298] Kq

theorem apex9_00000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (PD0000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩] ⟨ht,hm,h00000001111111,True.intro⟩ 9 8 2574 ⟨8,5,1,0⟩
  [6291501] Kq

theorem apex13_00000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 13-11)∣T (PD0000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩] ⟨ht,hm,h00000001111111,True.intro⟩ 13 11 2574 ⟨8,5,1,0⟩
  [8462349,54534188,40042541] Kq

theorem apex15_00000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 15-12)∣T (PD0000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩] ⟨ht,hm,h00000001111111,True.intro⟩ 15 12 6006 ⟨8,5,1,0⟩
  [149037069,100990990,1145118764,442761261,1528832075,765462571,1526793291] Kq

theorem apex10_000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD00000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩] ⟨ht,hm,h000000001111111,True.intro⟩ 10 9 4004 ⟨9,5,1,0⟩
  [6291502] Kq

theorem apex14_000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 14-12)∣T (PD00000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩] ⟨ht,hm,h000000001111111,True.intro⟩ 14 12 2002 ⟨9,5,1,0⟩
  [4268046,29368365,23265326] Kq

theorem apex16_000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 16-13)∣T (PD00000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩] ⟨ht,hm,h000000001111111,True.intro⟩ 16 13 4004 ⟨9,5,1,0⟩
  [73539598,50659343,587276333,233046062,765468748,383780908,763429964] Kq

theorem apex11_0000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 11-10)∣T (PD000000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩] ⟨ht,hm,h0000000001111111,True.intro⟩ 11 10 6006 ⟨10,5,1,0⟩
  [6291503] Kq

theorem apex15_0000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 15-13)∣T (PD000000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩] ⟨ht,hm,h0000000001111111,True.intro⟩ 15 13 6006 ⟨10,5,1,0⟩
  [8462351,62922798,48431151] Kq

theorem apex17_0000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (PD000000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩] ⟨ht,hm,h0000000001111111,True.intro⟩ 17 14 24024 ⟨10,5,1,0⟩
  [321003535,231014416,2768314414,1109655599,3525320781,1763706925,3523281997] Kq

theorem apex12_00000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000000001111111:(PD000000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 12-11)∣T (pd 0 (PD000000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨10,7,0,0⟩] ⟨ht,hm,h00000000001111111,True.intro⟩ 12 11 8736 ⟨11,5,1,0⟩
  [6291504] Kq

theorem apex16_00000000000111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000000001111111:(PD000000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 16-14)∣T (pd 0 (PD000000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨10,7,0,0⟩] ⟨ht,hm,h00000000001111111,True.intro⟩ 16 14 4368 ⟨11,5,1,0⟩
  [4268048,33562671,27459632] Kq

theorem apex10_00000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000111112:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)(h00000000111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD00000000011 (pd 1 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩,⟨8,5,1,0⟩,⟨8,6,0,0⟩] ⟨ht,hm,h00000001111111,h00000000111112,h00000000111111,True.intro⟩ 10 9 880 ⟨9,3,2,0⟩
  [4194380] Kq

theorem apex14_00000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000111112:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 14-12)∣T (PD00000000011 (pd 1 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩,⟨8,5,1,0⟩] ⟨ht,hm,h00000001111111,h00000000111112,True.intro⟩ 14 12 440 ⟨9,3,2,0⟩
  [10559532,27271243,21168204] Kq

theorem apex16_00000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000111112:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)(h00000000111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 16-13)∣T (PD00000000011 (pd 1 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩,⟨8,5,1,0⟩,⟨8,6,0,0⟩] ⟨ht,hm,h00000001111111,h00000000111112,h00000000111111,True.intro⟩ 16 13 411840 ⟨9,3,2,0⟩
  [4800397324,261070397484,137709813805,294442311755,107961647180,107961393258,5398069448,21594439849] Kq

theorem apex11_000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h000000000111112:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)(h000000000111111:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 11-10)∣T (PD000000000011 (pd 1 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩,⟨9,5,1,0⟩,⟨9,6,0,0⟩] ⟨ht,hm,h000000001111111,h000000000111112,h000000000111111,True.intro⟩ 11 10 1144 ⟨10,3,2,0⟩
  [4194381] Kq

theorem apex15_000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h000000000111112:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 15-13)∣T (PD000000000011 (pd 1 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩,⟨9,5,1,0⟩] ⟨ht,hm,h000000001111111,h000000000111112,True.intro⟩ 15 13 1144 ⟨10,3,2,0⟩
  [18948141,56631372,46334029] Kq

theorem apex17_000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h000000000111112:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)(h000000000111111:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (PD000000000011 (pd 1 (pd 2 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩,⟨9,5,1,0⟩,⟨9,6,0,0⟩] ⟨ht,hm,h000000001111111,h000000000111112,h000000000111111,True.intro⟩ 17 14 3243240 ⟨10,3,2,0⟩
  [54641311757,1865542672429,994908110894,2078258831436,770263220301,755729703019,37786484937,151148101802] Kq

theorem apex12_0000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h0000000000111112:(PD000000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)(h0000000000111111:(PD000000000011 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 12-11)∣T (pd 0 (PD000000000011 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩,⟨10,5,1,0⟩,⟨10,6,0,0⟩] ⟨ht,hm,h0000000001111111,h0000000000111112,h0000000000111111,True.intro⟩ 12 11 1456 ⟨11,3,2,0⟩
  [4194382] Kq

theorem apex16_0000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h0000000000111112:(PD000000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)
  (h:z^m∣T H):z^(min m 16-14)∣T (pd 0 (PD000000000011 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩,⟨10,5,1,0⟩] ⟨ht,hm,h0000000001111111,h0000000000111112,True.intro⟩ 16 14 728 ⟨11,3,2,0⟩
  [10559534,31465549,25362510] Kq

theorem apex13_00000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000000001111111:(PD000000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000000111112:(pd 0 (PD000000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0)(h00000000000111111:(pd 0 (PD000000000011 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 13-12)∣T (PD00000 (PD000000011 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨10,7,0,0⟩,⟨11,5,1,0⟩,⟨11,6,0,0⟩] ⟨ht,hm,h00000000001111111,h00000000000111112,h00000000000111111,True.intro⟩ 13 12 1820 ⟨12,3,2,0⟩
  [4194383] Kq

theorem apex17_00000000000011122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000000001111111:(PD000000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000000111112:(pd 0 (PD000000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0)
  (h:z^m∣T H):z^(min m 17-15)∣T (PD00000 (PD000000011 (pd 1 (pd 2 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨10,7,0,0⟩,⟨11,5,1,0⟩] ⟨ht,hm,h00000000001111111,h00000000000111112,True.intro⟩ 17 15 1820 ⟨12,3,2,0⟩
  [18948143,65019982,54722639] Kq

theorem apex10_00000000011112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000111112:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)(h00000000111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD00000000011 (pd 1 (pd 1 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩,⟨8,5,1,0⟩,⟨8,6,0,0⟩] ⟨ht,hm,h00000001111111,h00000000111112,h00000000111111,True.intro⟩ 10 9 1430 ⟨9,4,1,0⟩
  [6291501] Kq

theorem apex14_00000000011112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000111112:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)(h00000000111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 14-12)∣T (PD00000000011 (pd 1 (pd 1 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩,⟨8,5,1,0⟩,⟨8,6,0,0⟩] ⟨ht,hm,h00000001111111,h00000000111112,h00000000111111,True.intro⟩ 14 12 1430 ⟨9,4,1,0⟩
  [8462349,54534188,44236845] Kq

theorem apex16_00000000011112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000111112:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)(h00000000111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 16-13)∣T (PD00000000011 (pd 1 (pd 1 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩,⟨8,5,1,0⟩,⟨8,6,0,0⟩] ⟨ht,hm,h00000001111111,h00000000111112,h00000000111111,True.intro⟩ 16 13 10010 ⟨9,4,1,0⟩
  [501358605,377815054,3816890412,1617166381,4582285387,2292189227,4580246603] Kq

theorem apex11_000000000011112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h000000000111112:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)(h000000000111111:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 11-10)∣T (PD000000000011 (pd 1 (pd 1 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩,⟨9,5,1,0⟩,⟨9,6,0,0⟩] ⟨ht,hm,h000000001111111,h000000000111112,h000000000111111,True.intro⟩ 11 10 2002 ⟨10,4,1,0⟩
  [6291502] Kq

theorem apex15_000000000011112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h000000000111112:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)(h000000000111111:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 15-13)∣T (PD000000000011 (pd 1 (pd 1 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩,⟨9,5,1,0⟩,⟨9,6,0,0⟩] ⟨ht,hm,h000000001111111,h000000000111112,h000000000111111,True.intro⟩ 15 13 2002 ⟨10,4,1,0⟩
  [8462350,58728493,48431150] Kq

theorem apex17_000000000011112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD0000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h000000000111112:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)(h000000000111111:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (PD000000000011 (pd 1 (pd 1 (pd 2 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩,⟨9,5,1,0⟩,⟨9,6,0,0⟩] ⟨ht,hm,h000000001111111,h000000000111112,h000000000111111,True.intro⟩ 17 14 6006 ⟨10,4,1,0⟩
  [241311758,184877071,1937842221,832831534,2292195404,1147144236,2290156620] Kq

theorem apex12_0000000000011112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h0000000000111112:(PD000000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)(h0000000000111111:(PD000000000011 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 12-11)∣T (pd 0 (PD000000000011 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩,⟨10,5,1,0⟩,⟨10,6,0,0⟩] ⟨ht,hm,h0000000001111111,h0000000000111112,h0000000000111111,True.intro⟩ 12 11 2730 ⟨11,4,1,0⟩
  [6291503] Kq

theorem apex16_0000000000011112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(PD00000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h0000000000111112:(PD000000000011 (pd 1 (pd 1 (pd 1 (pd 2 H)))))=0)(h0000000000111111:(PD000000000011 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 16-14)∣T (pd 0 (PD000000000011 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩,⟨10,5,1,0⟩,⟨10,6,0,0⟩] ⟨ht,hm,h0000000001111111,h0000000000111112,h0000000000111111,True.intro⟩ 16 14 2730 ⟨11,4,1,0⟩
  [8462351,62922798,52625455] Kq

theorem apex13_00000000000011112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000000001111111:(PD000000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000000111112:(pd 0 (PD000000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0)(h00000000000111111:(pd 0 (PD000000000011 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 13-12)∣T (PD00000 (PD000000011 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨10,7,0,0⟩,⟨11,5,1,0⟩,⟨11,6,0,0⟩] ⟨ht,hm,h00000000001111111,h00000000000111112,h00000000000111111,True.intro⟩ 13 12 3640 ⟨12,4,1,0⟩
  [6291504] Kq

theorem apex17_00000000000011112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000000001111111:(PD000000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000000111112:(pd 0 (PD000000000011 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0)(h00000000000111111:(pd 0 (PD000000000011 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 17-15)∣T (PD00000 (PD000000011 (pd 1 (pd 1 (pd 2 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨10,7,0,0⟩,⟨11,5,1,0⟩,⟨11,6,0,0⟩] ⟨ht,hm,h00000000001111111,h00000000000111112,h00000000000111111,True.intro⟩ 17 15 3640 ⟨12,4,1,0⟩
  [8462352,67117103,56819760] Kq


end
end Seven
end Triple
end
section
namespace Triple
local notation "pd" => MvPolynomial.pderiv (R:=Polynomial k) (σ:=Fin 4)
variable[CharP k 2130706433]
namespace Seven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
section
-- Fix the types of the ring operations throughout these identities.
local infixl:65 (priority := high) " + " => @HAdd.hAdd (Form k) (Form k) (Form k) _
local infixl:70 (priority := high) " * " => @HMul.hMul (Form k) (Form k) (Form k) _
local infixr:80 (priority := high) " ^ " => @HPow.hPow (Form k) ℕ (Form k) _
-- PD and PL record derivative indices from the outside in.
local notation "PD00000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))
local notation "PD000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))
local notation "PD00000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))))))
local notation "PD0000000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))))))))
local notation "PD00000000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))))))))))
local notation "PD000000000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t))))))))))))
local notation "PD0000000011" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t))))))))))
local notation "PD00000000111" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 t)))))))))))
local notation "PD000000011" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t)))))))))
local notation "PL00000" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 t)))))
local notation "PL000000" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 t))))))
local notation "PL00000000" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 t))))))))
local notation "PL00000001" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 t))))))))
local notation "PL2" t:max => (partial_local 2 t)
local notation "PL3" t:max => (partial_local 3 t)
-- End of the local derivative notation.
theorem apex6_000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 6-5)∣T (PD00000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 6 5 792 ⟨5,7,0,0⟩
  [4194316] Kq

theorem apex10_000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 10-8)∣T (PD00000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 10 8 132 ⟨5,7,0,0⟩
  [10493963,4390924] Kq

theorem apex12_000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 12-9)∣T (PD00000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 12 9 264 ⟨5,7,0,0⟩
  [102834187,29622284,92276746,184557610,186713130] Kq

theorem apex7_0000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 7-6)∣T (PD000000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 7 6 1716 ⟨6,7,0,0⟩
  [4194317] Kq

theorem apex11_0000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 11-9)∣T (PD000000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 11 9 1716 ⟨6,7,0,0⟩
  [56631308,29556749] Kq

theorem apex13_0000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 13-10)∣T (PD000000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 13 10 1716 ⟨6,7,0,0⟩
  [383852556,117702669,327157771,654319659,656475179] Kq

theorem apex8_00000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 8-7)∣T (PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 8 7 3432 ⟨7,7,0,0⟩
  [4194318] Kq

theorem apex12_00000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 12-10)∣T (PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 12 10 1716 ⟨7,7,0,0⟩
  [31465485,16973838] Kq

theorem apex14_00000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 14-11)∣T (PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 14 11 3432 ⟨7,7,0,0⟩
  [471932941,151257102,381683724,763371564,765527084] Kq

theorem apex9_000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 9-8)∣T (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 9 8 6435 ⟨8,7,0,0⟩
  [4194319] Kq

theorem apex13_000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 13-11)∣T (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 13 11 2145 ⟨8,7,0,0⟩
  [23076878,12779535] Kq

theorem apex15_000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 15-12)∣T (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 15 12 429 ⟨8,7,0,0⟩
  [39919630,12845071,29362189,58728493,60884013] Kq

theorem apex10_0000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 10 9 11440 ⟨9,7,0,0⟩
  [4194320] Kq

theorem apex14_0000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 14-12)∣T (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 14 12 5720 ⟨9,7,0,0⟩
  [35659791,21168144] Kq

theorem apex16_0000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 16-13)∣T (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 16 13 2288 ⟨9,7,0,0⟩
  [136388623,46399504,100665358,201334830,203490350] Kq

theorem apex11_00000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 11-10)∣T (pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 11 10 19448 ⟨10,7,0,0⟩
  [4194321] Kq

theorem apex15_00000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 15-13)∣T (pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 15 13 19448 ⟨10,7,0,0⟩
  [73408528,46333969] Kq

theorem apex17_00000000001111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 17-14)∣T (pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩] ⟨ht,hm,True.intro⟩ 17 14 19448 ⟨10,7,0,0⟩
  [786505744,277086225,570427407,1140858927,1143014447] Kq

theorem apex8_0000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000001111111:(PD000000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨6,7,0,0⟩] ⟨ht,hm,h0000001111111,True.intro⟩ 8 7 1716 ⟨7,6,0,0⟩
  [4194317] Kq

theorem apex12_0000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000001111111:(PD000000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))=0)
  (h:z^m∣T H):z^(min m 12-10)∣T (PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨6,7,0,0⟩] ⟨ht,hm,h0000001111111,True.intro⟩ 12 10 1716 ⟨7,6,0,0⟩
  [56631308,33751053] Kq

theorem apex14_0000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000001111111:(PD000000 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))=0)
  (h:z^m∣T H):z^(min m 14-11)∣T (PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨6,7,0,0⟩] ⟨ht,hm,h0000001111111,True.intro⟩ 14 11 858 ⟨7,6,0,0⟩
  [220274700,75759629,163579915,327163947,329319467] Kq

theorem apex9_00000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (PD00000000111 (pd 1 (pd 1 (pd 1 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩] ⟨ht,hm,h00000001111111,True.intro⟩ 9 8 3003 ⟨8,6,0,0⟩
  [4194318] Kq

theorem apex13_00000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 13-11)∣T (PD00000000111 (pd 1 (pd 1 (pd 1 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩] ⟨ht,hm,h00000001111111,True.intro⟩ 13 11 3003 ⟨8,6,0,0⟩
  [60825613,37945358] Kq

theorem apex15_00000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 15-12)∣T (PD00000000111 (pd 1 (pd 1 (pd 1 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩] ⟨ht,hm,h00000001111111,True.intro⟩ 15 12 3003 ⟨8,6,0,0⟩
  [530653197,189005838,381683724,763371564,765527084] Kq

theorem apex10_000000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩] ⟨ht,hm,h000000001111111,True.intro⟩ 10 9 5005 ⟨9,6,0,0⟩
  [4194319] Kq

theorem apex14_000000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 14-12)∣T (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩] ⟨ht,hm,h000000001111111,True.intro⟩ 14 12 1001 ⟨9,6,0,0⟩
  [14688270,8585231] Kq

theorem apex16_000000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 16-13)∣T (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩] ⟨ht,hm,h000000001111111,True.intro⟩ 16 13 1001 ⟨9,6,0,0⟩
  [128000014,46399503,88082445,176169005,178324525] Kq

theorem apex11_0000000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 11-10)∣T (pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩] ⟨ht,hm,h0000000001111111,True.intro⟩ 11 10 8008 ⟨10,6,0,0⟩
  [4194320] Kq

theorem apex15_0000000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 15-13)∣T (pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩] ⟨ht,hm,h0000000001111111,True.intro⟩ 15 13 8008 ⟨10,6,0,0⟩
  [69214223,46333968] Kq

theorem apex17_0000000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩] ⟨ht,hm,h0000000001111111,True.intro⟩ 17 14 4004 ⟨10,6,0,0⟩
  [371269647,138674192,251660302,503324718,505480238] Kq

theorem apex12_00000000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000000001111111:(pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0)
  (h:z^m∣T H):z^(min m 12-11)∣T (PD000000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨10,7,0,0⟩] ⟨ht,hm,h00000000001111111,True.intro⟩ 12 11 12376 ⟨11,6,0,0⟩
  [4194321] Kq

theorem apex16_00000000000111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000000001111111:(pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0)
  (h:z^m∣T H):z^(min m 16-14)∣T (PD000000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨10,7,0,0⟩] ⟨ht,hm,h00000000001111111,True.intro⟩ 16 14 12376 ⟨11,6,0,0⟩
  [73408528,50528273] Kq

theorem apex10_00000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000111111:(PD00000000111 (pd 1 (pd 1 (pd 1 H))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (PD00000000111 (pd 1 (pd 3 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩,⟨8,6,0,0⟩] ⟨ht,hm,h00000001111111,h00000000111111,True.intro⟩ 10 9 4290 ⟨9,4,0,1⟩
  [4195341] Kq

theorem apex14_00000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000111111:(PD00000000111 (pd 1 (pd 1 (pd 1 H))))=0)
  (h:z^m∣T H):z^(min m 14-12)∣T (pd 0 (PD00000000111 (pd 1 (pd 3 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩,⟨8,6,0,0⟩] ⟨ht,hm,h00000001111111,h00000000111111,True.intro⟩ 14 12 4290 ⟨9,4,0,1⟩
  [56632332,42140685] Kq

theorem apex16_00000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000111111:(PD00000000111 (pd 1 (pd 1 (pd 1 H))))=0)
  (h:z^m∣T H):z^(min m 16-13)∣T (pd 0 (PD00000000111 (pd 1 (pd 3 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩,⟨8,6,0,0⟩] ⟨ht,hm,h00000001111111,h00000000111111,True.intro⟩ 16 13 102960 ⟨9,4,0,1⟩
  [2562736140,2617248779,13088400396,5536744461] Kq

theorem apex11_000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)(h000000000111111:(pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 11-10)∣T (pd 0 (pd 0 (PD00000000111 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩,⟨9,6,0,0⟩] ⟨ht,hm,h000000001111111,h000000000111111,True.intro⟩ 11 10 6006 ⟨10,4,0,1⟩
  [4195342] Kq

theorem apex15_000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)(h000000000111111:(pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 15-13)∣T (pd 0 (pd 0 (PD00000000111 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩,⟨9,6,0,0⟩] ⟨ht,hm,h000000001111111,h000000000111111,True.intro⟩ 15 13 6006 ⟨10,4,0,1⟩
  [60826637,46334990] Kq

theorem apex17_000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)(h000000000111111:(pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (pd 0 (pd 0 (PD00000000111 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩,⟨9,6,0,0⟩] ⟨ht,hm,h000000001111111,h000000000111111,True.intro⟩ 17 14 18018 ⟨10,4,0,1⟩
  [411058189,381684748,1939940365,830735374] Kq

theorem apex12_0000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h0000000000111111:(pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 12-11)∣T (PD000000000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩,⟨10,6,0,0⟩] ⟨ht,hm,h0000000001111111,h0000000000111111,True.intro⟩ 12 11 8190 ⟨11,4,0,1⟩
  [4195343] Kq

theorem apex16_0000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h0000000000111111:(pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 16-14)∣T (PD000000000001 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩,⟨10,6,0,0⟩] ⟨ht,hm,h0000000001111111,h0000000000111111,True.intro⟩ 16 14 2730 ⟨11,4,0,1⟩
  [23077902,16974863] Kq

theorem apex13_00000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000000001111111:(pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0)(h00000000000111111:(PD000000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 13-12)∣T (PD00000 (PD000000011 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨10,7,0,0⟩,⟨11,6,0,0⟩] ⟨ht,hm,h00000000001111111,h00000000000111111,True.intro⟩ 13 12 10920 ⟨12,4,0,1⟩
  [4195344] Kq

theorem apex17_00000000000011113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000000001111111:(pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0)(h00000000000111111:(PD000000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 17-15)∣T (PD00000 (PD000000011 (pd 1 (pd 1 (pd 3 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨10,7,0,0⟩,⟨11,6,0,0⟩] ⟨ht,hm,h00000000001111111,h00000000000111111,True.intro⟩ 17 15 10920 ⟨12,4,0,1⟩
  [69215247,54723600] Kq

theorem apex10_00000000011111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000111111:(PD00000000111 (pd 1 (pd 1 (pd 1 H))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (PD00000000111 (pd 1 (pd 1 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩,⟨8,6,0,0⟩] ⟨ht,hm,h00000001111111,h00000000111111,True.intro⟩ 10 9 2002 ⟨9,5,0,0⟩
  [4194318] Kq

theorem apex14_00000000011111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000111111:(PD00000000111 (pd 1 (pd 1 (pd 1 H))))=0)
  (h:z^m∣T H):z^(min m 14-12)∣T (pd 0 (PD00000000111 (pd 1 (pd 1 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩,⟨8,6,0,0⟩] ⟨ht,hm,h00000001111111,h00000000111111,True.intro⟩ 14 12 1001 ⟨9,5,0,0⟩
  [31465485,21168142] Kq

theorem apex16_00000000011111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000001111111:(PD000000011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h00000000111111:(PD00000000111 (pd 1 (pd 1 (pd 1 H))))=0)
  (h:z^m∣T H):z^(min m 16-13)∣T (pd 0 (PD00000000111 (pd 1 (pd 1 H)))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨7,7,0,0⟩,⟨8,6,0,0⟩] ⟨ht,hm,h00000001111111,h00000000111111,True.intro⟩ 16 13 2002 ⟨9,5,0,0⟩
  [589373453,230948878,381683724,763371564,765527084] Kq

theorem apex11_000000000011111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)(h000000000111111:(pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 11-10)∣T (pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩,⟨9,6,0,0⟩] ⟨ht,hm,h000000001111111,h000000000111111,True.intro⟩ 11 10 3003 ⟨10,5,0,0⟩
  [4194319] Kq

theorem apex15_000000000011111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)(h000000000111111:(pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 15-13)∣T (pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩,⟨9,6,0,0⟩] ⟨ht,hm,h000000001111111,h000000000111111,True.intro⟩ 15 13 3003 ⟨10,5,0,0⟩
  [65019918,46333967] Kq

theorem apex17_000000000011111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h000000001111111:(PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))=0)(h000000000111111:(pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H)))))=0)
  (h:z^m∣T H):z^(min m 17-14)∣T (pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨8,7,0,0⟩,⟨9,6,0,0⟩] ⟨ht,hm,h000000001111111,h000000000111111,True.intro⟩ 17 14 1001 ⟨10,5,0,0⟩
  [232857614,92536847,146802701,293609517,295765037] Kq

theorem apex12_0000000000011111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h0000000000111111:(pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 12-11)∣T (PD000000000001 (pd 1 (pd 1 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩,⟨10,6,0,0⟩] ⟨ht,hm,h0000000001111111,h0000000000111111,True.intro⟩ 12 11 4368 ⟨11,5,0,0⟩
  [4194320] Kq

theorem apex16_0000000000011111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h0000000001111111:(pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)(h0000000000111111:(pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 16-14)∣T (PD000000000001 (pd 1 (pd 1 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨9,7,0,0⟩,⟨10,6,0,0⟩] ⟨ht,hm,h0000000001111111,h0000000000111111,True.intro⟩ 16 14 1092 ⟨11,5,0,0⟩
  [18882575,12779536] Kq

theorem apex13_00000000000011111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000000001111111:(pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0)(h00000000000111111:(PD000000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 13-12)∣T (PD00000 (PD000000011 (pd 1 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨10,7,0,0⟩,⟨11,6,0,0⟩] ⟨ht,hm,h00000000001111111,h00000000000111111,True.intro⟩ 13 12 6188 ⟨12,5,0,0⟩
  [4194321] Kq

theorem apex17_00000000000011111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h00000000001111111:(pd 0 (pd 0 (PD00000000111 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0)(h00000000000111111:(PD000000000001 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))=0)
  (h:z^m∣T H):z^(min m 17-15)∣T (PD00000 (PD000000011 (pd 1 (pd 1 (pd 1 H))))):=
 earned α β hi h [⟨0,0,0,2⟩,⟨0,0,1,1⟩,⟨10,7,0,0⟩,⟨11,6,0,0⟩] ⟨ht,hm,h00000000001111111,h00000000000111111,True.intro⟩ 17 15 6188 ⟨12,5,0,0⟩
  [73408528,54722577] Kq


end
end Seven
end Triple
end
section
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
namespace Seven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
-- PD and PL record derivative indices from the outside in.
local notation "PD0000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 t))))
local notation "PD000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))
local notation "PD000000011111" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 t))))))))))))
local notation "PD111" t:max => (pd 1 (pd 1 (pd 1 t)))
local notation "PD1111" t:max => (pd 1 (pd 1 (pd 1 (pd 1 t))))
-- End of the local derivative notation.

def apexDue(a m:ℕ):=
 let lag:=m-a
 if 6<lag then 3 else if 4<lag then 2 else if 0<lag then 1 else 0

theorem coneZero(a b c d:ℕ)(hs:topSlope H<a+2*(b+c+d)):
  iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0:=by
 by_contra hn
 obtain⟨x,hx⟩:=support_nonempty.mpr hn
 have hx':=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hx)))
 have hl:=Finset.le_sup (f:=Finsupp.weight slope) hx'
 have ht:=lt_of_le_of_lt hl hs
 rw[slope_eq,deg_eq] at ht
 simp only[Finsupp.add_apply,Finsupp.single_apply] at ht
 norm_num at ht
 omega

theorem apexTail1111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)
  (h:z^m∣T H)(hb:b≤17)(a:ℕ)(ha:5≤a)(ha':a≤10)
  (hs:topSlope H=a+14):
  z^apexDue a (min b m)∣T (iter 0 a (PD111 (PD1111 H))):=by
 have h₁:=dvd_trans (pow_dvd_pow _ (min_le_right b m)) h
 have hn:=(min_le_left b m).trans hb
 interval_cases a
 · have hv:=(maxPower (maxPower (apex6_000001111111 α β hi ht hm  h₁) (apex10_000001111111 α β hi ht hm  h₁)) (apex12_000001111111 α β hi ht hm  h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 5) (fun n=>(max (max (min n 6-5) (min n 10-8)) (min n 12-9))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (apex7_0000001111111 α β hi ht hm  h₁) (apex11_0000001111111 α β hi ht hm  h₁)) (apex13_0000001111111 α β hi ht hm  h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 6) (fun n=>(max (max (min n 7-6) (min n 11-9)) (min n 13-10))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (apex8_00000001111111 α β hi ht hm  h₁) (apex12_00000001111111 α β hi ht hm  h₁)) (apex14_00000001111111 α β hi ht hm  h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 7) (fun n=>(max (max (min n 8-7) (min n 12-10)) (min n 14-11))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (apex9_000000001111111 α β hi ht hm  h₁) (apex13_000000001111111 α β hi ht hm  h₁)) (apex15_000000001111111 α β hi ht hm  h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 8) (fun n=>(max (max (min n 9-8) (min n 13-11)) (min n 15-12))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (apex10_0000000001111111 α β hi ht hm  h₁) (apex14_0000000001111111 α β hi ht hm  h₁)) (apex16_0000000001111111 α β hi ht hm  h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 9) (fun n=>(max (max (min n 10-9) (min n 14-12)) (min n 16-13))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (apex11_00000000001111111 α β hi ht hm  h₁) (apex15_00000000001111111 α β hi ht hm  h₁)) (apex17_00000000001111111 α β hi ht hm  h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 10) (fun n=>(max (max (min n 11-10) (min n 15-13)) (min n 17-14))) Kq)).trans hv

theorem apexTail111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)
  (h:z^m∣T H)(hb:b≤17)(a:ℕ)(ha:7≤a)(ha':a≤11)
  (hs:topSlope H=a+12):
  z^apexDue a (min b m)∣T (iter 0 a (pd 1 (PD1111 (pd 2 H)))):=by
 have h₁:=dvd_trans (pow_dvd_pow _ (min_le_right b m)) h
 have hn:=(min_le_left b m).trans hb
 interval_cases a
 · have h0000001111111:(PD000000 (PD111 (PD1111 H)))=0:=coneZero 6 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex8_0000000111112 α β hi ht hm h0000001111111 h₁) (apex12_0000000111112 α β hi ht hm h0000001111111 h₁)) (apex14_0000000111112 α β hi ht hm h0000001111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 7) (fun n=>(max (max (min n 8-7) (min n 12-10)) (min n 14-11))) Kq)).trans hv
 · have h00000001111111:(PD000000011111 (pd 1 (pd 1 H)))=0:=coneZero 7 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex9_00000000111112 α β hi ht hm h00000001111111 h₁) (apex13_00000000111112 α β hi ht hm h00000001111111 h₁)) (apex15_00000000111112 α β hi ht hm h00000001111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 8) (fun n=>(max (max (min n 9-8) (min n 13-11)) (min n 15-12))) Kq)).trans hv
 · have h000000001111111:(PD0000 (PD0000 (PD111 (PD1111 H))))=0:=coneZero 8 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex10_000000000111112 α β hi ht hm h000000001111111 h₁) (apex14_000000000111112 α β hi ht hm h000000001111111 h₁)) (apex16_000000000111112 α β hi ht hm h000000001111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 9) (fun n=>(max (max (min n 10-9) (min n 14-12)) (min n 16-13))) Kq)).trans hv
 · have h0000000001111111:(pd 0 (PD0000 (PD0000 (PD111 (PD1111 H)))))=0:=coneZero 9 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex11_0000000000111112 α β hi ht hm h0000000001111111 h₁) (apex15_0000000000111112 α β hi ht hm h0000000001111111 h₁)) (apex17_0000000000111112 α β hi ht hm h0000000001111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 10) (fun n=>(max (max (min n 11-10) (min n 15-13)) (min n 17-14))) Kq)).trans hv
 · have h00000000001111111:(PD0000 (PD000000 (PD111 (PD1111 H))))=0:=coneZero 10 7 0 0 (by omega)
   have hv:=(maxPower (apex12_00000000000111112 α β hi ht hm h00000000001111111 h₁) (apex16_00000000000111112 α β hi ht hm h00000000001111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 11) (fun n=>(max (min n 12-11) (min n 16-14))) Kq)).trans hv

theorem apexTail111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)
  (h:z^m∣T H)(hb:b≤17)(a:ℕ)(ha:7≤a)(ha':a≤11)
  (hs:topSlope H=a+12):
  z^apexDue a (min b m)∣T (iter 0 a (PD111 (PD111 H))):=by
 have h₁:=dvd_trans (pow_dvd_pow _ (min_le_right b m)) h
 have hn:=(min_le_left b m).trans hb
 interval_cases a
 · have h0000001111111:(PD000000 (PD111 (PD1111 H)))=0:=coneZero 6 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex8_0000000111111 α β hi ht hm h0000001111111 h₁) (apex12_0000000111111 α β hi ht hm h0000001111111 h₁)) (apex14_0000000111111 α β hi ht hm h0000001111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 7) (fun n=>(max (max (min n 8-7) (min n 12-10)) (min n 14-11))) Kq)).trans hv
 · have h00000001111111:(PD000000011111 (pd 1 (pd 1 H)))=0:=coneZero 7 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex9_00000000111111 α β hi ht hm h00000001111111 h₁) (apex13_00000000111111 α β hi ht hm h00000001111111 h₁)) (apex15_00000000111111 α β hi ht hm h00000001111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 8) (fun n=>(max (max (min n 9-8) (min n 13-11)) (min n 15-12))) Kq)).trans hv
 · have h000000001111111:(PD0000 (PD0000 (PD111 (PD1111 H))))=0:=coneZero 8 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex10_000000000111111 α β hi ht hm h000000001111111 h₁) (apex14_000000000111111 α β hi ht hm h000000001111111 h₁)) (apex16_000000000111111 α β hi ht hm h000000001111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 9) (fun n=>(max (max (min n 10-9) (min n 14-12)) (min n 16-13))) Kq)).trans hv
 · have h0000000001111111:(pd 0 (PD0000 (PD0000 (PD111 (PD1111 H)))))=0:=coneZero 9 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex11_0000000000111111 α β hi ht hm h0000000001111111 h₁) (apex15_0000000000111111 α β hi ht hm h0000000001111111 h₁)) (apex17_0000000000111111 α β hi ht hm h0000000001111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 10) (fun n=>(max (max (min n 11-10) (min n 15-13)) (min n 17-14))) Kq)).trans hv
 · have h00000000001111111:(PD0000 (PD000000 (PD111 (PD1111 H))))=0:=coneZero 10 7 0 0 (by omega)
   have hv:=(maxPower (apex12_00000000000111111 α β hi ht hm h00000000001111111 h₁) (apex16_00000000000111111 α β hi ht hm h00000000001111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 11) (fun n=>(max (min n 12-11) (min n 16-14))) Kq)).trans hv

theorem apexTail11122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)
  (h:z^m∣T H)(hb:b≤17)(a:ℕ)(ha:9≤a)(ha':a≤12)
  (hs:topSlope H=a+10):
  z^apexDue a (min b m)∣T (iter 0 a (PD111 (pd 2 (pd 2 H)))):=by
 have h₁:=dvd_trans (pow_dvd_pow _ (min_le_right b m)) h
 have hn:=(min_le_left b m).trans hb
 interval_cases a
 · have h00000000111111:(pd 0 (PD000000011111 (pd 1 H)))=0:=coneZero 8 6 0 0 (by omega)
   have h00000000111112:(pd 0 (PD000000011111 (pd 2 H)))=0:=coneZero 8 5 1 0 (by omega)
   have h00000001111111:(PD000000011111 (pd 1 (pd 1 H)))=0:=coneZero 7 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex10_00000000011122 α β hi ht hm h00000001111111 h00000000111112 h00000000111111 h₁) (apex14_00000000011122 α β hi ht hm h00000001111111 h00000000111112 h₁)) (apex16_00000000011122 α β hi ht hm h00000001111111 h00000000111112 h00000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 9) (fun n=>(max (max (min n 10-9) (min n 14-12)) (min n 16-13))) Kq)).trans hv
 · have h000000000111111:(pd 0 (pd 0 (PD000000011111 (pd 1 H))))=0:=coneZero 9 6 0 0 (by omega)
   have h000000000111112:(pd 0 (pd 0 (PD000000011111 (pd 2 H))))=0:=coneZero 9 5 1 0 (by omega)
   have h000000001111111:(PD0000 (PD0000 (PD111 (PD1111 H))))=0:=coneZero 8 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex11_000000000011122 α β hi ht hm h000000001111111 h000000000111112 h000000000111111 h₁) (apex15_000000000011122 α β hi ht hm h000000001111111 h000000000111112 h₁)) (apex17_000000000011122 α β hi ht hm h000000001111111 h000000000111112 h000000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 10) (fun n=>(max (max (min n 11-10) (min n 15-13)) (min n 17-14))) Kq)).trans hv
 · have h0000000000111111:(PD0000 (PD000000 (PD111 (PD111 H))))=0:=coneZero 10 6 0 0 (by omega)
   have h0000000000111112:(PD0000 (PD000000 (pd 1 (PD1111 (pd 2 H)))))=0:=coneZero 10 5 1 0 (by omega)
   have h0000000001111111:(pd 0 (PD0000 (PD0000 (PD111 (PD1111 H)))))=0:=coneZero 9 7 0 0 (by omega)
   have hv:=(maxPower (apex12_0000000000011122 α β hi ht hm h0000000001111111 h0000000000111112 h0000000000111111 h₁) (apex16_0000000000011122 α β hi ht hm h0000000001111111 h0000000000111112 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 11) (fun n=>(max (min n 12-11) (min n 16-14))) Kq)).trans hv
 · have h00000000000111111:(PD0000 (PD000000011111 (pd 1 H)))=0:=coneZero 11 6 0 0 (by omega)
   have h00000000000111112:(PD0000 (PD000000011111 (pd 2 H)))=0:=coneZero 11 5 1 0 (by omega)
   have h00000000001111111:(PD0000 (PD000000 (PD111 (PD1111 H))))=0:=coneZero 10 7 0 0 (by omega)
   have hv:=(maxPower (apex13_00000000000011122 α β hi ht hm h00000000001111111 h00000000000111112 h00000000000111111 h₁) (apex17_00000000000011122 α β hi ht hm h00000000001111111 h00000000000111112 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 12) (fun n=>(max (min n 13-12) (min n 17-15))) Kq)).trans hv

theorem apexTail11113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)
  (h:z^m∣T H)(hb:b≤17)(a:ℕ)(ha:9≤a)(ha':a≤12)
  (hs:topSlope H=a+10):
  z^apexDue a (min b m)∣T (iter 0 a (PD1111 (pd 3 H))):=by
 have h₁:=dvd_trans (pow_dvd_pow _ (min_le_right b m)) h
 have hn:=(min_le_left b m).trans hb
 interval_cases a
 · have h00000000111111:(pd 0 (PD000000011111 (pd 1 H)))=0:=coneZero 8 6 0 0 (by omega)
   have h00000001111111:(PD000000011111 (pd 1 (pd 1 H)))=0:=coneZero 7 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex10_00000000011113 α β hi ht hm h00000001111111 h00000000111111 h₁) (apex14_00000000011113 α β hi ht hm h00000001111111 h00000000111111 h₁)) (apex16_00000000011113 α β hi ht hm h00000001111111 h00000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 9) (fun n=>(max (max (min n 10-9) (min n 14-12)) (min n 16-13))) Kq)).trans hv
 · have h000000000111111:(pd 0 (pd 0 (PD000000011111 (pd 1 H))))=0:=coneZero 9 6 0 0 (by omega)
   have h000000001111111:(PD0000 (PD0000 (PD111 (PD1111 H))))=0:=coneZero 8 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex11_000000000011113 α β hi ht hm h000000001111111 h000000000111111 h₁) (apex15_000000000011113 α β hi ht hm h000000001111111 h000000000111111 h₁)) (apex17_000000000011113 α β hi ht hm h000000001111111 h000000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 10) (fun n=>(max (max (min n 11-10) (min n 15-13)) (min n 17-14))) Kq)).trans hv
 · have h0000000000111111:(PD0000 (PD000000 (PD111 (PD111 H))))=0:=coneZero 10 6 0 0 (by omega)
   have h0000000001111111:(pd 0 (PD0000 (PD0000 (PD111 (PD1111 H)))))=0:=coneZero 9 7 0 0 (by omega)
   have hv:=(maxPower (apex12_0000000000011113 α β hi ht hm h0000000001111111 h0000000000111111 h₁) (apex16_0000000000011113 α β hi ht hm h0000000001111111 h0000000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 11) (fun n=>(max (min n 12-11) (min n 16-14))) Kq)).trans hv
 · have h00000000000111111:(PD0000 (PD000000011111 (pd 1 H)))=0:=coneZero 11 6 0 0 (by omega)
   have h00000000001111111:(PD0000 (PD000000 (PD111 (PD1111 H))))=0:=coneZero 10 7 0 0 (by omega)
   have hv:=(maxPower (apex13_00000000000011113 α β hi ht hm h00000000001111111 h00000000000111111 h₁) (apex17_00000000000011113 α β hi ht hm h00000000001111111 h00000000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 12) (fun n=>(max (min n 13-12) (min n 17-15))) Kq)).trans hv

theorem apexTail11112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)
  (h:z^m∣T H)(hb:b≤17)(a:ℕ)(ha:9≤a)(ha':a≤12)
  (hs:topSlope H=a+10):
  z^apexDue a (min b m)∣T (iter 0 a (PD1111 (pd 2 H))):=by
 have h₁:=dvd_trans (pow_dvd_pow _ (min_le_right b m)) h
 have hn:=(min_le_left b m).trans hb
 interval_cases a
 · have h00000000111111:(pd 0 (PD000000011111 (pd 1 H)))=0:=coneZero 8 6 0 0 (by omega)
   have h00000000111112:(pd 0 (PD000000011111 (pd 2 H)))=0:=coneZero 8 5 1 0 (by omega)
   have h00000001111111:(PD000000011111 (pd 1 (pd 1 H)))=0:=coneZero 7 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex10_00000000011112 α β hi ht hm h00000001111111 h00000000111112 h00000000111111 h₁) (apex14_00000000011112 α β hi ht hm h00000001111111 h00000000111112 h00000000111111 h₁)) (apex16_00000000011112 α β hi ht hm h00000001111111 h00000000111112 h00000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 9) (fun n=>(max (max (min n 10-9) (min n 14-12)) (min n 16-13))) Kq)).trans hv
 · have h000000000111111:(pd 0 (pd 0 (PD000000011111 (pd 1 H))))=0:=coneZero 9 6 0 0 (by omega)
   have h000000000111112:(pd 0 (pd 0 (PD000000011111 (pd 2 H))))=0:=coneZero 9 5 1 0 (by omega)
   have h000000001111111:(PD0000 (PD0000 (PD111 (PD1111 H))))=0:=coneZero 8 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex11_000000000011112 α β hi ht hm h000000001111111 h000000000111112 h000000000111111 h₁) (apex15_000000000011112 α β hi ht hm h000000001111111 h000000000111112 h000000000111111 h₁)) (apex17_000000000011112 α β hi ht hm h000000001111111 h000000000111112 h000000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 10) (fun n=>(max (max (min n 11-10) (min n 15-13)) (min n 17-14))) Kq)).trans hv
 · have h0000000000111111:(PD0000 (PD000000 (PD111 (PD111 H))))=0:=coneZero 10 6 0 0 (by omega)
   have h0000000000111112:(PD0000 (PD000000 (pd 1 (PD1111 (pd 2 H)))))=0:=coneZero 10 5 1 0 (by omega)
   have h0000000001111111:(pd 0 (PD0000 (PD0000 (PD111 (PD1111 H)))))=0:=coneZero 9 7 0 0 (by omega)
   have hv:=(maxPower (apex12_0000000000011112 α β hi ht hm h0000000001111111 h0000000000111112 h0000000000111111 h₁) (apex16_0000000000011112 α β hi ht hm h0000000001111111 h0000000000111112 h0000000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 11) (fun n=>(max (min n 12-11) (min n 16-14))) Kq)).trans hv
 · have h00000000000111111:(PD0000 (PD000000011111 (pd 1 H)))=0:=coneZero 11 6 0 0 (by omega)
   have h00000000000111112:(PD0000 (PD000000011111 (pd 2 H)))=0:=coneZero 11 5 1 0 (by omega)
   have h00000000001111111:(PD0000 (PD000000 (PD111 (PD1111 H))))=0:=coneZero 10 7 0 0 (by omega)
   have hv:=(maxPower (apex13_00000000000011112 α β hi ht hm h00000000001111111 h00000000000111112 h00000000000111111 h₁) (apex17_00000000000011112 α β hi ht hm h00000000001111111 h00000000000111112 h00000000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 12) (fun n=>(max (min n 13-12) (min n 17-15))) Kq)).trans hv

theorem apexTail11111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)
  (h:z^m∣T H)(hb:b≤17)(a:ℕ)(ha:9≤a)(ha':a≤12)
  (hs:topSlope H=a+10):
  z^apexDue a (min b m)∣T (iter 0 a (pd 1 (PD1111 H))):=by
 have h₁:=dvd_trans (pow_dvd_pow _ (min_le_right b m)) h
 have hn:=(min_le_left b m).trans hb
 interval_cases a
 · have h00000000111111:(pd 0 (PD000000011111 (pd 1 H)))=0:=coneZero 8 6 0 0 (by omega)
   have h00000001111111:(PD000000011111 (pd 1 (pd 1 H)))=0:=coneZero 7 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex10_00000000011111 α β hi ht hm h00000001111111 h00000000111111 h₁) (apex14_00000000011111 α β hi ht hm h00000001111111 h00000000111111 h₁)) (apex16_00000000011111 α β hi ht hm h00000001111111 h00000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 9) (fun n=>(max (max (min n 10-9) (min n 14-12)) (min n 16-13))) Kq)).trans hv
 · have h000000000111111:(pd 0 (pd 0 (PD000000011111 (pd 1 H))))=0:=coneZero 9 6 0 0 (by omega)
   have h000000001111111:(PD0000 (PD0000 (PD111 (PD1111 H))))=0:=coneZero 8 7 0 0 (by omega)
   have hv:=(maxPower (maxPower (apex11_000000000011111 α β hi ht hm h000000001111111 h000000000111111 h₁) (apex15_000000000011111 α β hi ht hm h000000001111111 h000000000111111 h₁)) (apex17_000000000011111 α β hi ht hm h000000001111111 h000000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 10) (fun n=>(max (max (min n 11-10) (min n 15-13)) (min n 17-14))) Kq)).trans hv
 · have h0000000000111111:(PD0000 (PD000000 (PD111 (PD111 H))))=0:=coneZero 10 6 0 0 (by omega)
   have h0000000001111111:(pd 0 (PD0000 (PD0000 (PD111 (PD1111 H)))))=0:=coneZero 9 7 0 0 (by omega)
   have hv:=(maxPower (apex12_0000000000011111 α β hi ht hm h0000000001111111 h0000000000111111 h₁) (apex16_0000000000011111 α β hi ht hm h0000000001111111 h0000000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 11) (fun n=>(max (min n 12-11) (min n 16-14))) Kq)).trans hv
 · have h00000000000111111:(PD0000 (PD000000011111 (pd 1 H)))=0:=coneZero 11 6 0 0 (by omega)
   have h00000000001111111:(PD0000 (PD000000 (PD111 (PD1111 H))))=0:=coneZero 10 7 0 0 (by omega)
   have hv:=(maxPower (apex13_00000000000011111 α β hi ht hm h00000000001111111 h00000000000111111 h₁) (apex17_00000000000011111 α β hi ht hm h00000000001111111 h00000000000111111 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (apexDue 12) (fun n=>(max (min n 13-12) (min n 17-15))) Kq)).trans hv


theorem apex(hi:Raw.index H=7)(ht:Clipped.endWeight H≤1)
  (hm:pd 2 (pd 3 H)=0)(hb:H.totalDegree=b)(hl:14≤b)(hr:b≤17)
  (hg:5≤v)(hs:topSlope H=b+v)(hx:x∈H.support)
  (hx':Finsupp.weight slope x=topSlope H)(h:z^m∣T H):
  z^apexDue (x 0) (min b m)∣T (cut x H):=by
 have hd:x.degree≤H.totalDegree:=le_totalDegree hx
 have hw:ord x≤7:=(Finset.le_sup (f:=ord) hx).trans hi.le
 have he:=(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hx).trans ht
 have ht':=two_zero ht
 rw[Clipped.tag_eq] at he
 rw[slope_eq,deg_eq] at hx'
 rw[deg_eq] at hd
 rw[ord_eq] at hw
 have hall:(x 1=7∧x 2=0∧x 3=0)∨(x 1=5∧x 2=1∧x 3=0)∨(x 1=6∧x 2=0∧x 3=0)∨(x 1=3∧x 2=2∧x 3=0)∨(x 1=4∧x 2=0∧x 3=1)∨(x 1=4∧x 2=1∧x 3=0)∨(x 1=5∧x 2=0∧x 3=0):=by omega
 unfold cut
 rcases hall with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
 · rw[p,q,r]
   exact apexTail1111111 α β hi.le ht' hm h hr (x 0) (by omega) (by omega) (by omega)
 · rw[p,q,r]
   exact apexTail111112 α β hi.le ht' hm h hr (x 0) (by omega) (by omega) (by omega)
 · rw[p,q,r]
   exact apexTail111111 α β hi.le ht' hm h hr (x 0) (by omega) (by omega) (by omega)
 · rw[p,q,r]
   exact apexTail11122 α β hi.le ht' hm h hr (x 0) (by omega) (by omega) (by omega)
 · rw[p,q,r]
   exact apexTail11113 α β hi.le ht' hm h hr (x 0) (by omega) (by omega) (by omega)
 · rw[p,q,r]
   exact apexTail11112 α β hi.le ht' hm h hr (x 0) (by omega) (by omega) (by omega)
 · rw[p,q,r]
   exact apexTail11111 α β hi.le ht' hm h hr (x 0) (by omega) (by omega) (by omega)

end Seven
end Triple
end
end Aster71.Contact
end
