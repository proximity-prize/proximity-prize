import ProximityPrize.SubmissionBinaryLower.TJoin60Core
import ProximityPrize.SubmissionBinaryLower.TJoin60CutA
import ProximityPrize.SubmissionBinaryLower.TJoin60CutB
import ProximityPrize.SubmissionBinaryLower.TJoin60CutC
import ProximityPrize.SubmissionBinaryLower.TJoin60CutD
import ProximityPrize.SubmissionBinaryLower.TJoin60J
import ProximityPrize.SubmissionBinaryLower.TJoin60FNF1
import ProximityPrize.SubmissionBinaryLower.TJoin60FNF2
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Scalar77 BetaKernel.Table ube T60
variable {x : Point} {q : ℕ → ℚ} {z : ℚ}
variable {ι : Type*} {A : Finset ι} {v : ι → Site}
open ugh
theorem Common.finishHighTax77 {x:Point} (g:Common x) (u:Unpaid x)
 (r12:(-1)*x.x7<=0) (row:((-40036)*x.x4+((-42292)*x.x5+(39992*x.x6+((-6566)*x.x10+((-6896)*x.x14+((-11697)*x.x15+((-19964)*x.x17+(9800*x.x18+((-6370)*x.x19))))))))<=-10487857152))
 {ι : Type*} {S:Finset ι} {v : ι->Site} {J:ℕ}
 (t0:uAQK_0_h512Totals S v x) (t1:uAQK_1Totals S v x)
 (r : ∀ a ∈ S,AQKFrame (v a)) (s : ∀ a ∈ S,AQKSecond (v a))
 (p : ∀ a ∈ S,Pole77 (v a)) (t : ∀ a ∈ S,Tax77 J (v a))
 (h:512<=(2:ℤ)^J) (data:HighTax77 x):False:=by
 rcases data with width | ⟨width,fresh⟩ | ⟨width,fresh⟩
 ·have row124:(-53)*x.x4+((-53)*x.x5+(96*x.x6+((-26)*x.x10+((-26)*x.x11+(26*x.x13+(51*x.x14+((-24)*x.x15+((-2)*x.x17+46*x.x19))))))))<=-27262976:=
   uAQK_1Sites t1 (fun a ha => (s a ha).q44 (t a ha))
  exact g.finishTaxThin77 u r12 row124 width row
 ·have row137:(-4096)*x.x4+((-2860)*x.x5+(4096*x.x6+((-576)*x.x10+(1380*x.x11+((-1380)*x.x13+((-2944)*x.x14+((-2495)*x.x15+((-2316)*x.x17+(2042*x.x18+632*x.x19)))))))))<=-700448768:=
   uAQK_0_h512Sites t0 (fun a ha => (r a ha).q11 (t a ha) (p a ha) h)
  exact g.finishTax512Lo77 u r12 row137 width fresh
 ·have row137:(-4096)*x.x4+((-2860)*x.x5+(4096*x.x6+((-576)*x.x10+(1380*x.x11+((-1380)*x.x13+((-2944)*x.x14+((-2495)*x.x15+((-2316)*x.x17+(2042*x.x18+632*x.x19)))))))))<=-700448768:=
   uAQK_0_h512Sites t0 (fun a ha => (r a ha).q11 (t a ha) (p a ha) h)
  rcases fresh with a | b
  ·exact g.finishTax512Hi77 u r12 row137 width a
  ·exact g.finishTax1024Hi77 u r12 row137 width b
theorem Common.close_uACp_0 (g:Common x) (cor:Cor77 x) (u:Unpaid x) {J:ℕ} (tot:uACp_0Totals A v x)
 (r : ∀ i ∈ A,RiseFrame (v i)) (t : ∀ i ∈ A,Rise77 J (v i))
 (r12:(-1)*x.x7<=0):False:=
 uACp_0Close tot r t
  ⟨⟨⟨g.r0,⟨g.r1,g.r2⟩⟩,⟨⟨g.r46,g.r17⟩,⟨g.r3,g.r4⟩⟩⟩,⟨⟨g.r6,⟨g.r18,g.r113⟩⟩,⟨⟨cor,g.r10⟩,⟨r12,g.r115⟩⟩⟩⟩
  u.uACp_0Unpaid
theorem Common.close_uACp_1 (g:Common x) (u:Unpaid x) (b:Second x) {J:ℕ} (tot:uACp_1Totals A v x)
 (r : ∀ i ∈ A,RiseFrame (v i)) (t : ∀ i ∈ A,Rise77 J (v i))
 (r12:(-1)*x.x7<=0)
 (r118:(-11662751360)*x.x4+((-11662751360)*x.x5+(11240274902*x.x6+(714420860*x.z+((-714420860)*x.x8+((-2617931920)*x.x10+((-3034596860)*x.x14+((-2752550465)*x.x15+((-3987802500)*x.x17+(2458419820*x.x18+((-941121390)*x.x19))))))))))<=-2925032395243520):False:=
 uACp_1Close tot r t
  ⟨⟨⟨g.r0,⟨g.r1,g.r17⟩⟩,⟨⟨g.r3,g.r4⟩,⟨g.r18,g.r7⟩⟩⟩,⟨⟨g.r19,⟨g.r10,g.r103⟩⟩,⟨⟨r12,b.r41⟩,⟨b.r42,r118⟩⟩⟩⟩
  u.uACp_1Unpaid
theorem Common.close_uAQK_0 (g:Common x) (cor:Cor77 x) (u:Unpaid x) {J:ℕ} (hj:6<=J)
 (r : ∀ i ∈ A,AQKFrame (v i)) (p : ∀ i ∈ A,Pole77 (v i))
 (t : ∀ i ∈ A,Tax77 J (v i))
 (h64:(2:ℤ)^J=64->uAQK_0_h64Totals A v x)
 (h128:(2:ℤ)^J=128->uAQK_0_h128Totals A v x)
 (h256:(2:ℤ)^J=256->uAQK_0_h256Totals A v x)
 (h512:512<=(2:ℤ)^J->uAQK_0_h512Totals A v x)
 (r12:(-1)*x.x7<=0)
 (r83:(-1)*x.degreeGate+(x.x25)<=0)
 (r105:(-1)*x.x20<=0):False:=
 uAQK_0 hj r p t
  (fun hx => ⟨h64 hx,⟨⟨⟨g.r0,⟨g.r46,g.r17⟩⟩,⟨g.r3,⟨g.r4,g.r6⟩⟩⟩,⟨⟨g.r18,⟨g.r113,cor⟩⟩,⟨g.r10,⟨r12,g.r115⟩⟩⟩⟩,u.uAQK_0_h64Unpaid⟩)
  (fun hx => ⟨h128 hx,⟨⟨⟨g.r0,⟨g.r1,g.r17⟩⟩,⟨⟨g.r3,g.r4⟩,⟨g.r6,g.r18⟩⟩⟩,⟨⟨⟨g.r7,g.r19⟩,⟨g.r10,g.r54⟩⟩,⟨⟨r12,r83⟩,⟨r105,g.r123⟩⟩⟩⟩,u.uAQK_0_h128Unpaid⟩)
  (fun hx => ⟨h256 hx,⟨⟨⟨g.r0,⟨g.r1,g.r46⟩⟩,⟨g.r17,⟨g.r3,g.r4⟩⟩⟩,⟨⟨g.r6,⟨g.r18,g.r19⟩⟩,⟨⟨cor,g.r10⟩,⟨r12,g.r115⟩⟩⟩⟩,u.uAQK_0_h256Unpaid⟩)
  (fun hx => ⟨h512 hx,⟨⟨⟨g.r0,⟨g.r1,g.r2⟩⟩,⟨⟨g.r46,g.r17⟩,⟨g.r3,g.r4⟩⟩⟩,⟨⟨g.r6,⟨g.r18,g.r7⟩⟩,⟨⟨g.r19,cor⟩,⟨r12,g.r123⟩⟩⟩⟩,u.uAQK_0_h512Unpaid⟩)
theorem Common.close_uAQK_1 (g:Common x) (u:Unpaid x) (b:Second x) {J:ℕ} (tot:uAQK_1Totals A v x)
 (r : ∀ i ∈ A,AQKSecond (v i)) (t : ∀ i ∈ A,Tax77 J (v i))
 (r12:(-1)*x.x7<=0)
 (r122:(-40036)*x.x4+((-42292)*x.x5+(39992*x.x6+((-6566)*x.x10+((-6896)*x.x14+((-11697)*x.x15+((-19964)*x.x17+(9800*x.x18+((-6370)*x.x19))))))))<=-10487857152):False:=
 uAQK_1Close tot r t
  ⟨⟨⟨g.r0,⟨g.r1,g.r17⟩⟩,⟨⟨g.r3,g.r4⟩,⟨g.r6,g.r18⟩⟩⟩,⟨⟨g.r7,⟨g.r10,r12⟩⟩,⟨⟨b.r41,b.r42⟩,⟨r122,g.r123⟩⟩⟩⟩
  u.uAQK_1Unpaid
theorem Common.close_hPayYes73_0 (g:Common x) (cor:Cor77 x) (u:Unpaid x) (t:hPayYes73_0Totals A v x)
 (r : ∀ i ∈ A,MiddleFrame (v i)) (p : ∀ i ∈ A,Pole77 (v i))
 (r12:(-1)*x.x7<=0)
 (r125:(-600)*x.x4+((-600)*x.x5+(750*x.x6+(14*x.x9+((-160)*x.x10+((-26)*x.x14+((-130)*x.x15+((-246)*x.x17+(167*x.x18+((-153)*x.x19)))))))))<=-175112192):False:=
 hPayYes73_0Close t r p
  ⟨⟨⟨g.r0,⟨g.r1,g.r46⟩⟩,⟨⟨g.r17,g.r3⟩,⟨g.r4,g.r6⟩⟩⟩,⟨⟨g.r18,⟨g.r7,g.r19⟩⟩,⟨⟨cor,r12⟩,⟨r125,g.r123⟩⟩⟩⟩
  u.hPayYes73_0Unpaid
theorem Common.close_hPayYes73_1 (g:Common x) (u:Unpaid x) (b:Second x) (t:hPayYes73_1Totals A v x)
 (p45 : ∀ a ∈ A,Q45.Facts (v a))
 (r12:(-1)*x.x7<=0)
 (r125:(-600)*x.x4+((-600)*x.x5+(750*x.x6+(14*x.x9+((-160)*x.x10+((-26)*x.x14+((-130)*x.x15+((-246)*x.x17+(167*x.x18+((-153)*x.x19)))))))))<=-175112192):False:=
 hPayYes73_1 t p45
  ⟨⟨⟨g.r0,⟨g.r1,g.r46⟩⟩,⟨⟨g.r17,g.r3⟩,⟨g.r4,g.r6⟩⟩⟩,⟨⟨⟨g.r18,g.r7⟩,⟨g.r19,r12⟩⟩,⟨⟨b.r41,b.r42⟩,⟨r125,g.r123⟩⟩⟩⟩
  u.hPayYes73_1Unpaid
theorem Common.close_uAQG_0 (g:Common x) (u:Unpaid x) (t:uAQG_0Totals A v x)
 (p46 : ∀ a ∈ A,Q46.Facts (v a))
 (r127:(-164)*x.x4+((-84)*x.x5+(76*x.x6+((-24)*x.x10+((-16)*x.x14+((-31)*x.x15+((-16)*x.x17+(10*x.x18+36*x.x19)))))))<=-20971520)
 (r128:(-3936)*x.x4+((-2016)*x.x5+(1824*x.x6+((-576)*x.x10+((-384)*x.x14+(453*x.x15+((-384)*x.x17+(126*x.x18+((-1416)*x.x19))))))))<=-463470592):False:=
 uAQG_0 t p46
  ⟨⟨⟨g.r0,⟨g.r46,g.r17⟩⟩,⟨g.r3,⟨g.r4,g.r6⟩⟩⟩,⟨⟨g.r18,⟨g.r19,g.r10⟩⟩,⟨⟨g.r54,r127⟩,⟨r128,g.r115⟩⟩⟩⟩
  u.uAQG_0Unpaid
theorem Common.close_uAQG_1 (g:Common x) (u:Unpaid x) (b:Second x) (t:uAQG_1Totals A v x)
 (p46 : ∀ a ∈ A,Q46.Facts (v a))
 (r12:(-1)*x.x7<=0)
 (r127:(-164)*x.x4+((-84)*x.x5+(76*x.x6+((-24)*x.x10+((-16)*x.x14+((-31)*x.x15+((-16)*x.x17+(10*x.x18+36*x.x19)))))))<=-20971520)
 (r128:(-3936)*x.x4+((-2016)*x.x5+(1824*x.x6+((-576)*x.x10+((-384)*x.x14+(453*x.x15+((-384)*x.x17+(126*x.x18+((-1416)*x.x19))))))))<=-463470592):False:=
 uAQG_1 t p46
  ⟨⟨⟨g.r0,⟨g.r46,g.r17⟩⟩,⟨⟨g.r3,g.r4⟩,⟨g.r18,g.r19⟩⟩⟩,⟨⟨⟨g.r103,g.r54⟩,⟨r12,b.r41⟩⟩,⟨⟨b.r42,r127⟩,⟨r128,g.r115⟩⟩⟩⟩
  u.uAQG_1Unpaid
theorem Common.close_uAQF_0 (g:Common x) (u:Unpaid x) (t:uAQF_0Totals A v x)
 (r : ∀ i ∈ A,FlatFrame (v i))
 (a : ∀ i ∈ A,let s:=v i;Vanishing77 s.G s.bb s.u s.n s.D)
 (p : ∀ i ∈ A,Pole77 (v i))
 (r68:(-1)*x.x7+(x.x20)<=0)
 (r105:(-1)*x.x20<=0)
 (r140:(-1540)*x.x4+((-956)*x.x5+(900*x.x6+(4*x.z+((-8)*x.x20+((-4)*x.x8+((-307)*x.x10+((-286)*x.x14+(339*x.x15+((-156)*x.x17+(173*x.x18+((-1007)*x.x19)))))))))))<=-212860928)
 (fee:Flat77 x):False:=
 uAQF_0Close t r a p
  ⟨⟨⟨⟨g.r0,g.r1⟩,⟨g.r46,g.r17⟩⟩,⟨⟨g.r3,g.r4⟩,⟨g.r6,⟨g.r18,g.r7⟩⟩⟩⟩,⟨⟨⟨g.r19,g.r8⟩,⟨g.r9,⟨r68,g.r10⟩⟩⟩,⟨⟨g.r54,r140⟩,⟨r105,⟨g.r115,g.r123⟩⟩⟩⟩⟩
  fee u.uAQF_0BasePrices u.sharp1d6dfb8eb9
theorem Common.close_uAQF_1 (g:Common x) (u:Unpaid x) (b:Second x) (t:uAQF_1Totals A v x)
 (r : ∀ i ∈ A,FlatFrame (v i))
 (a : ∀ i ∈ A,let s:=v i;Vanishing77 s.G s.bb s.u s.n s.D)
 (p : ∀ i ∈ A,Pole77 (v i))
 (r68:(-1)*x.x7+(x.x20)<=0)
 (r105:(-1)*x.x20<=0)
 (r140:(-1540)*x.x4+((-956)*x.x5+(900*x.x6+(4*x.z+((-8)*x.x20+((-4)*x.x8+((-307)*x.x10+((-286)*x.x14+(339*x.x15+((-156)*x.x17+(173*x.x18+((-1007)*x.x19)))))))))))<=-212860928)
 (fee:Flat77 x):False:=
 uAQF_1Close t r a p
  ⟨⟨⟨⟨g.r0,g.r1⟩,⟨g.r46,⟨g.r17,g.r3⟩⟩⟩,⟨⟨g.r4,g.r18⟩,⟨g.r7,⟨g.r19,g.r9⟩⟩⟩⟩,⟨⟨⟨r68,g.r103⟩,⟨g.r54,⟨b.r41,b.r42⟩⟩⟩,⟨⟨b.r24,r140⟩,⟨r105,⟨g.r115,g.r123⟩⟩⟩⟩⟩
  fee u.uAQF_1BasePrices u.sharp1d6dfb8eb9
theorem Common.close_u3lo63_0 (g:Common x) (u:Unpaid x) (t:u3lo63_0Totals A v x)
 (r : ∀ i ∈ A,ThirdFrame (v i))
 (a : ∀ i ∈ A,let s:=v i;Nonzero77 s.G s.bb s.u s.n s.D s.ht)
 (r12:(-1)*x.x7<=0)
 (r14:(-2)*x.x1+(2*x.x11+((-1)*x.x12+((-2)*x.x13)))<=-7)
 (r68:(-1)*x.x7+(x.x20)<=0)
 (r76:(-1)*x.x25<=0)
 (r83:(-1)*x.degreeGate+(x.x25)<=0)
 (r105:(-1)*x.x20<=0)
 (r114:(-2)*x.x4+((-2)*x.x5+((-2)*x.x6+(3*x.z+((-2)*x.x20+((-3)*x.x8+((-2)*x.x9+(4*x.x15+((-2)*x.x25))))))))<=0)
 (r147:((x.x8+(x.x9+((-3)*x.x15+((-4)*x.x16+2*x.x18)))<=0/\(-1)*x.x8+((-1)*x.x9+(3*x.x15+(4*x.x16+((-2)*x.x18))))<=0/\(-1)*x.x8+((-1)*x.x9+(2*x.x15+(2*x.x17+((-2)*x.x18))))<=0)\/(x.x8+(x.x9+((-2)*x.x15+((-2)*x.x17+2*x.x18)))<=0/\(-1)*x.x8+((-1)*x.x9+(2*x.x15+(2*x.x17+((-2)*x.x18))))<=0/\(-1)*x.x8+((-1)*x.x9+(3*x.x15+(4*x.x16+((-2)*x.x18))))<=0)\/(x.x15+(4*x.x16+((-2)*x.x17))<=0/\(-1)*x.x15+((-4)*x.x16+2*x.x17)<=0/\x.x8+(x.x9+((-3)*x.x15+((-4)*x.x16+2*x.x18)))<=0)))
 (r148:(((-13632)*x.x4+((-9744)*x.x5+(9552*x.x6+(80*x.z+((-80)*x.x8+((-2296)*x.x10+((-2288)*x.x14+((-4105)*x.x15+((-3472)*x.x17+(1526*x.x18+3212*x.x19)))))))))<=-2608857088/\(-81792)*x.x4+((-58464)*x.x5+(57312*x.x6+(480*x.z+((-480)*x.x8+((-13776)*x.x10+((-13728)*x.x14+((-8313)*x.x15+((-20832)*x.x17+(8120*x.x18+((-12326)*x.x19))))))))))<=-15109980160/\(-32000288)*x.x4+((-24300544)*x.x5+(22764576*x.x6+((-5469824)*x.x10+((-5436192)*x.x14+((-3242767)*x.x15+((-8255232)*x.x17+(4662674*x.x18+((-6432372)*x.x19+((-6528160)*x.j8)))))))))<=-6210438823936)\/((-320288)*x.x4+((-247200)*x.x5+(231712*x.x6+((-44704)*x.x10+((-73088)*x.x14+((-169431)*x.x15+((-105696)*x.x17+(39346*x.x18+193820*x.x19)))))))<=-65531805696)))
 (r152:(-39536)*x.x4+((-30384)*x.x5+(28464*x.x6+((-6500)*x.x10+((-7000)*x.x14+(12125*x.x15+((-11000)*x.x17+(5750*x.x18+((-41000)*x.x19+((-28464)*x.j8)))))))))<=-7864320000)
 (fee:Shared77 x):False:=
 u3lo63_0Close t r a
  ⟨⟨⟨⟨g.r0,⟨g.r1,g.r46⟩⟩,⟨⟨g.r17,g.r3⟩,⟨g.r4,g.r146⟩⟩⟩,⟨⟨g.r6,⟨g.r18,g.r113⟩⟩,⟨⟨g.r7,g.r19⟩,⟨g.r8,r68⟩⟩⟩⟩,⟨⟨⟨r76,⟨r147,g.r10⟩⟩,⟨⟨g.r103,g.r54⟩,⟨r12,r14⟩⟩⟩,⟨⟨r148,⟨r152,r83⟩⟩,⟨⟨r105,r114⟩,⟨g.r115,g.r123⟩⟩⟩⟩⟩
  fee u.u3lo63_0BasePrices u.sharp6d7d2435cf
theorem Common.close_u3lo63_1 (g:Common x) (u:Unpaid x) (b:Second x) (t:u3lo63_1Totals A v x)
 (r : ∀ i ∈ A,ThirdFrame (v i))
 (a : ∀ i ∈ A,let s:=v i;Nonzero77 s.G s.bb s.u s.n s.D s.ht)
 (r12:(-1)*x.x7<=0)
 (r68:(-1)*x.x7+(x.x20)<=0)
 (r83:(-1)*x.degreeGate+(x.x25)<=0)
 (r105:(-1)*x.x20<=0)
 (r114:(-2)*x.x4+((-2)*x.x5+((-2)*x.x6+(3*x.z+((-2)*x.x20+((-3)*x.x8+((-2)*x.x9+(4*x.x15+((-2)*x.x25))))))))<=0)
 (r148:(((-13632)*x.x4+((-9744)*x.x5+(9552*x.x6+(80*x.z+((-80)*x.x8+((-2296)*x.x10+((-2288)*x.x14+((-4105)*x.x15+((-3472)*x.x17+(1526*x.x18+3212*x.x19)))))))))<=-2608857088/\(-81792)*x.x4+((-58464)*x.x5+(57312*x.x6+(480*x.z+((-480)*x.x8+((-13776)*x.x10+((-13728)*x.x14+((-8313)*x.x15+((-20832)*x.x17+(8120*x.x18+((-12326)*x.x19))))))))))<=-15109980160/\(-32000288)*x.x4+((-24300544)*x.x5+(22764576*x.x6+((-5469824)*x.x10+((-5436192)*x.x14+((-3242767)*x.x15+((-8255232)*x.x17+(4662674*x.x18+((-6432372)*x.x19+((-6528160)*x.j8)))))))))<=-6210438823936)\/((-320288)*x.x4+((-247200)*x.x5+(231712*x.x6+((-44704)*x.x10+((-73088)*x.x14+((-169431)*x.x15+((-105696)*x.x17+(39346*x.x18+193820*x.x19)))))))<=-65531805696)))
 (r152:(-39536)*x.x4+((-30384)*x.x5+(28464*x.x6+((-6500)*x.x10+((-7000)*x.x14+(12125*x.x15+((-11000)*x.x17+(5750*x.x18+((-41000)*x.x19+((-28464)*x.j8)))))))))<=-7864320000)
 (fee:Shared77 x):False:=
 u3lo63_1Close t r a
  ⟨⟨⟨⟨g.r0,⟨g.r1,g.r46⟩⟩,⟨g.r17,⟨g.r3,g.r4⟩⟩⟩,⟨⟨g.r18,⟨g.r113,g.r7⟩⟩,⟨g.r19,⟨r68,g.r10⟩⟩⟩⟩,⟨⟨⟨g.r103,⟨g.r54,r12⟩⟩,⟨b.r41,⟨b.r42,b.r24⟩⟩⟩,⟨⟨r148,⟨r152,r83⟩⟩,⟨⟨r105,r114⟩,⟨g.r115,g.r123⟩⟩⟩⟩⟩
  fee u.u3lo63_1BasePrices u.sharp6d7d2435cf
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ugh
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
set_option maxHeartbeats 9500000 in
theorem FNFNative77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
 (df₂:(J*e).derivative≠0)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^2)):NativeBill77 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=rationalDerivative v₀/v₀
 let S:=why A B ∪ terminalSupport (rationalDerivative f/f) ∪ (mpol ((alphaY (C A.eta) B.num B.den).map (algebraMap K L)) f⁻¹).roots.toFinset ∪ terminalSupport (ext (planeMap B.den)) ∪ terminalSupport l ∪ terminalSupport Λ
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S ((((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)<=4 by decide) (wnJ f fn df S ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left))
 have hp:=flex_frame false data input 3 2 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 3 J x=g-g%16:=zmW 3 (by decide) J Jn gPow x
 have nn (x:L):0<=u4H D x:=by unfold u4H;split<;>decide
 have tag (x:L):=uAXn data input x (hp x)
 have mn (x:L):0<=zEr D x:=by unfold zEr;split<;>decide
 have alt:E8Alt77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree:=by
  unfold E8Alt77
  have zd:=zGl A B r S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  have jy:=(uDCN input J e Jn en gPow dPow S).1
  rcases zKj A B f df S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
  ·left
   apply ac.pe8c1 dn zd jy
   have pt (x:L):=jbi (hp x) (uqy data input x (hp x)) (tw4 x) (tag x).node (tag x).width
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
   simp only[<-eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
   exact pay
  right
  by_cases hi:59920<=yDegree (terminalCoordinates A B r)
  ·left
   refine ⟨hi,?_⟩
   apply ac.pe8d dn zd jy (qzd (A:=A) (B:=B) (r:=r) S)
   have pt (x:L):=VgV (hp x) (uqy data input x (hp x)) (uBOC data input x) (uBBw data input x) (hua x).2.2 (nn x) (qp9 data input x)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
   simp only[<-eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
   exact pay
  right
  refine ⟨le_of_not_ge hi,?_⟩
  have jf:=(uCAS input J e Jn en gPow dPow S).resolve_left hi
  have lc:terminalSupport l⊆S:=(Finset.subset_union_right.trans Finset.subset_union_left)
  have nddeg:=ucP.udu
  have nz0:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:=plane_ne input.bn
  have nn':=plane_ne nz0
  have ql:((∑x∈S,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
   rw[ucW l S lc]
   unfold l
   rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
    spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
   rfl
  let mark4 (x:L):ℤ:=
   wl4 (uem D x) (ord x (ext A.terminalK))
    (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
    (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
    (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
  let purePaid (x:L):ℤ:=
   wk2 (ucY D x) (udQ D x) (ord x (ext A.terminalK))
    (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
    (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
    (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
  let outerPaid (x:L):ℤ:=
   wkj (ord x (ext A.terminalK))
    (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
    (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B))))
    (ord x (ext (planeMap (D.gj 2))))
  have siteBudget (x:L):=qia (hp x)
  have mark4non (x:L):0<=mark4 x:=(siteBudget x).1
  have purePaidNon (x:L):0<=purePaid x:=(siteBudget x).2.1
  have outerPaidNon (x:L):0<=outerPaid x:=(siteBudget x).2.2.1
  have mark4le (x:L):mark4 x<=zEr D x:=by
   unfold mark4 wl4
   split
   ·rename_i h
    rcases h with ⟨hb,hk,hr,hw,hg,ha⟩
    exact jMF data input x hb hk hr hw hg ha
   ·unfold zEr
    split<;>decide
  have purePaidLe (x:L):purePaid x<=wzO D x:=by
   unfold purePaid wk2
   split
   ·rename_i h
    rcases h with ⟨hi,hv,hk,hr,he,hw,hg,ha⟩
    exact jZk data input x hk hr he hw hg ha hi hv
   ·unfold wzO
    split<;>decide
  have outerPaidLe (x:L):outerPaid x<=zlj D x:=by
   unfold outerPaid wkj
   split
   ·rename_i h
    rcases h with ⟨hk,hr,he,hg,ha⟩
    exact jBc data input x hk hr he hg ha
   ·unfold zlj
    split<;>decide
  have purePaidCr (x:L):purePaid x<=u4H D x:=by
   unfold purePaid wk2
   split
   ·rename_i h
    rcases h with ⟨hi,hv,hk,hr,he,hw,hg,ha⟩
    exact qp9 data input x (by omega) he (by omega) hi hv
   ·unfold u4H
    split<;>decide
  have markCap:((∑x∈S,mark4 x:ℤ):ℚ)<=terminalCoordinates A B r 22:=
   le_trans (Int.cast_le.mpr (Finset.sum_le_sum fun x _ =>mark4le x))
    (uCWr (A:=A) (B:=B) (r:=r) S)
  have pureCap:((∑x∈S,purePaid x:ℤ):ℚ)<=terminalCoordinates A B r 24:=
   le_trans (Int.cast_le.mpr (Finset.sum_le_sum fun x _ =>purePaidLe x))
    (uDAh (A:=A) (B:=B) (r:=r) S)
  have outerCap:((∑x∈S,outerPaid x:ℤ):ℚ)<=terminalCoordinates A B r 25:=
   le_trans (Int.cast_le.mpr (Finset.sum_le_sum fun x _ =>outerPaidLe x))
    (uCdN (A:=A) (B:=B) (r:=r) S)
  have pureCrCap:((∑x∈S,purePaid x:ℤ):ℚ)<=terminalCoordinates A B r 20:=
   le_trans (Int.cast_le.mpr (Finset.sum_le_sum fun x _ =>purePaidCr x))
    (qzd (A:=A) (B:=B) (r:=r) S)
  have mnon:0<=∑x∈S,mark4 x:=Finset.sum_nonneg fun x _ =>mark4non x
  have pnon:0<=∑x∈S,purePaid x:=Finset.sum_nonneg fun x _ =>purePaidNon x
  have onon:0<=∑x∈S,outerPaid x:=Finset.sum_nonneg fun x _ =>outerPaidNon x
  have leadBudget:(4:ℚ)*(∑x∈S,mark4 x:ℤ)+2*(∑x∈S,purePaid x:ℤ)<=
   terminalCoordinates A B r 8-((uby.denominator (D.gj 2)).natDegree:ℚ):=by
   have ph (x:L):4*mark4 x+2*purePaid x<=
    ord x (ext (planeMap (D.gj 2)))-ord x (ext (planeMap (D.gj 2)))%2:=
    (siteBudget x).2.2.2.1
   have hh:=Finset.sum_le_sum (s:=S) fun x _ =>ph x
   simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at hh
   have hq:=Int.cast_le (R:=ℚ).mpr hh
   have ha:=ac.ia
   have hz:=ac.iz
   change ((∑x∈S,ord x (ext (planeMap (D.gj 2))):ℤ):ℚ)=terminalCoordinates A B r 8 at ha
   change ((∑x∈S,ord x (ext (planeMap (D.gj 2)))%2:ℤ):ℚ)=
    ((uby.denominator (D.gj 2)).natDegree:ℚ) at hz
   push_cast at hq ha hz ⊢
   linarith only [hq,ha,hz]
  have mark4cap:((∑x∈S,mark4 x:ℤ):ℚ)<=
   min (terminalCoordinates A B r 22)
    ((terminalCoordinates A B r 8-((uby.denominator (D.gj 2)).natDegree:ℚ))/4):=
   le_min markCap (by
    have pn:(0:ℚ)<=((∑x∈S,purePaid x:ℤ):ℚ):=by exact_mod_cast pnon
    linarith only [leadBudget,pn])
  have resultBudget:((∑x∈S,mark4 x:ℤ):ℚ)+2*(∑x∈S,purePaid x:ℤ)+3*(∑x∈S,outerPaid x:ℤ)<=
   e8JointBudget (terminalCoordinates A B r):=by
   have ph (x:L):4*udQ D x-3*ucY D x+uem D x+mark4 x+2*purePaid x+3*outerPaid x<=
    2*ord x (ext A.terminalK)-
     (ord x (ext (planeMap (A.secondG B)))-ord x (ext R)):=
    (siteBudget x).2.2.2.2
   have hh:=Finset.sum_le_sum (s:=S) fun x _ =>ph x
   simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at hh
   have hq:=Int.cast_le (R:=ℚ).mpr hh
   have si:=ac.ii
   have sb:=ac.ib
   have sv:=ac.iv
   have sk:=ac.ik
   have sw:=ac.iw
   have sg:=ac.ig
   change ((∑x∈S,ucY D x:ℤ):ℚ)<=_ at si
   change ((∑x∈S,uem D x:ℤ):ℚ)=_ at sb
   change ((∑x∈S,udQ D x:ℤ):ℚ)=_ at sv
   change 2*((∑x∈S,ord x (ext A.terminalK):ℤ):ℚ)=_ at sk
   change ((∑x∈S,ord x (ext R):ℤ):ℚ)=_ at sw
   change ((∑x∈S,ord x (ext (planeMap (A.secondG B))):ℤ):ℚ)=_ at sg
   push_cast at hq si sb sv sk sw sg ⊢
   unfold e8JointBudget
   linarith only [hq,si,sb,sv,sk,sw,sg]
  let paidCr (x:L):ℤ:=
   if 0<ord x (ext (planeMap (A.secondG B)))/\ord x (ext (A.terminalY B))=1/\
    0<ord x (ext (planeMap (D.gj 2)))/\ucY D x=0/\udQ D x=0 then 1 else 0
  have paidNon (x:L):0<=paidCr x:=by unfold paidCr;split<;>decide
  have paidReady (x:L)
   (hg:0<ord x (ext (planeMap (A.secondG B)))) (he:ord x (ext (A.terminalY B))=1)
   (ha:0<ord x (ext (planeMap (D.gj 2)))) (hi:ucY D x=0) (hv:udQ D x=0):
   1<=paidCr x:=by unfold paidCr;rw[if_pos ⟨hg,he,ha,hi,hv⟩]
  have paidCap:((∑x∈S,paidCr x:ℤ):ℚ)<=terminalCoordinates A B r 20:=by
   apply le_trans (Int.cast_le.mpr (Finset.sum_le_sum ?_)) (qzd (A:=A) (B:=B) (r:=r) S)
   intro x _
   unfold paidCr
   split
   ·rename_i hx
    exact qp9 data input x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
   ·exact nn x
  have paidOverlap:((∑x∈S,paidCr x:ℤ):ℚ)<=(ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℚ):=by
   apply Int.cast_le.mpr
   unfold ucG.Mass
   apply Finset.sum_le_sum
   intro x _
   unfold paidCr
   split
   ·rename_i hx
    rw[if_pos hx.1]
    exact hx.2.1.ge
   ·split
    ·exact (hp x).st.en
    ·omega
  have ptCt (x:L):
   let k:=ord x (ext A.terminalK)
   let e:=ord x (ext (A.terminalY B))
   let r:=2*ord x (ext (A.terminalD B))+e
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let a:=ord x (ext (planeMap (D.gj 2)))
   let z:=ord x (ext (planeMap B.den))
   let i:=ucY D x
   let b:=uem D x
   let v:=udQ D x
   let δ:=ord x (rationalDerivative f/f)
   let M:=ord x l
   let ch:=ord x Λ+M
   let cr:=u4H D x
   let paid:=paidCr x
   let mark:=mark4 x
   let pure:=purePaid x
   let out:=outerPaid x
   (rationalDerivative v₀=0->0<=4*k+8*r-6*e-5*w-g+12*i-11*v+a-(a%2)+(4*δ)+2*(g-g%16)+6*(if 0<g then e else 0)-3*M)/\
   (rationalDerivative v₀≠0->0<=31262*k+16234*r-15905*e-23567*w-6077*g+67175*i-4356*b-62481*v+2735*a-2735*(a%2)+6077*(4*δ)+7118*(g-g%16)+2*z+11640*(if 0<g then e else 0)+8791*cr+3687*mark+6722*pure+1201*out+1636*ch/\0<=(1000009)*i+(-387640)*b+(-360789)*v+(370936)*k+(121473)*r+(-43360)*e+(-312004)*w+(-101)*g+(44984)*(a-a%2)+(103)*(4*δ)+(121310)*(g-g%16)+(396578)*cr+(316209)*mark+(13869)*out+(10455)*ch/\0<=(10009)*i+(-6585)*b+(-9998)*v+(5827)*k+(2478)*r+(4881)*e+(-4177)*w+(-801)*g+(67)*(a-a%2)+(803)*(4*δ)+(1265)*(g-g%16)+(3146)*(mark4 x)/\0<=(10009)*i+(2)*b+(9640)*v+(1879)*k+(1883)*r+(-2499)*e+(-1875)*w+(-623)*g+(625)*(4*δ)+(938)*(g-g%16)+(3750)*cr+(10000)*pure+(3750)*out/\0<=(100009)*i+(-367)*b+(-93929)*v+(49647)*k+(24851)*r+(-7194)*e+(-38486)*w+(-8028)*g+(6822)*(a-a%2)+(8030)*(4*δ)+(12798)*(g-g%16)+(23780)*cr+(175)*pure+(7546)*out+(1734)*ch/\0<=(127)*i+(-24)*b+(-122)*v+(61)*k+(28)*r+(-29)*e+(-42)*w+(-11)*g+(1)*(a-a%2)+(11)*(4*δ)+(13)*(g-g%16)+(14)*(if 0<g then e else 0)+(22)*cr+(24)*mark+(8)*pure/\0<=(127)*i+(-22)*b+(-142)*v+(63)*k+(32)*r+(-21)*e+(-45)*w+(-13)*g+(8)*(a-a%2)+(13)*(4*δ)+(13)*(g-g%16)+(23)*(if 0<g then e else 0)+(1)*paid+(7)*mark+(13)*pure+(2)*ch/\0<=(127)*i+(-18)*b+(-132)*v+(61)*k+(31)*r+(-26)*e+(-44)*w+(-12)*g+(5)*(a-a%2)+(12)*(4*δ)+(14)*(g-g%16)+(22)*(if 0<g then e else 0)+(13)*paid+(7)*mark+(6)*pure+(6)*out+(1)*ch/\0<=(2405928125)*i+(-153185516)*b+(-2199133944)*v+(1130744506)*k+(596444673)*r+(-163895825)*e+(-843997431)*w+(-221549490)*g+(85480000)*(a-a%2)+(221549490)*(4*δ)+(264120438)*(g-g%16)+(373373934)*paid+(153185516)*mark+(199762774)*pure+(187600720)*out+(29009481)*ch):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x atx
   let N:=data.pointNumbers x m
   have ft:=hp x
   have mid:=uqy data input x ft
   have me:ord x l=N.middle:=u38 data input x m
   have mm:=uA8z data input x
   have low:-ucY D x<=N.firstCoefficient:=by rw[atx.site_values.2.1];exact pr.uiX
   have fo:N.leading+N.middle=2*N.firstCoefficient+N.initialSource:=pr.first_factor
   have fr:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
   have sr:N.finalSource=0\/N.finalSource=1:=pr.second_source_simple
   have ds:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
   have cn:0<=N.crossPolynomial:=pr.cross_polynomial_nonneg
   have par:N.firstCoefficient%2=N.finalSource:=by clear*-fr sr;omega
   have hi:N.firstCoefficient<=2*N.terminalDenominator+N.finalSource:=by clear*-fr ds cn;omega
   have si:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have s0:0<=N.initialSource:=by omega
   have s1:N.initialSource<=1:=by omega
   have fe:=contactFeeE874 data input x e dPow hf pr ft.gd ft.zd
   have sx:=zAK data x atx pr
   dsimp only at sx
   rw[<-atx.site_values.2.1] at sx
   dsimp only
   rw[me]
   constructor
   ·intro dn0
    obtain ⟨a0,b0⟩:=fe.1 dn0
    exact jyi ft mid mm fo low par hi s0 s1 a0 b0
   intro dn0
   obtain ⟨a0,b0⟩:=fe.2 dn0
   change min _ _<=ord x Λ+ord x l at a0
   rw[me] at a0
   change _<=ord x Λ+ord x l at b0
   rw[me] at b0
   have vm:udQ D x=1->N.leading=1/\2<=N.middle:=by
    rw[atx.site_values.2.2]
    intro he
    have hk:kind=.three:=by clear*-he;cases kind<;>simp [TerminalSiteKind.threeCredit] at he ⊢
    exact ⟨pr.three_leading hk,pr.three_middle hk⟩
   refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   ·exact jI6 ft mid (tag x).width mm (nn x) (qp9 data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha =>by unfold mark4 wl4;rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha =>by unfold purePaid wk2;rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha =>by unfold outerPaid wkj;rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact jlA ft mid (tag x).width mm (nn x) (qp9 data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha =>by unfold mark4 wl4;rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha =>by unfold purePaid wk2;rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha =>by unfold outerPaid wkj;rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
     (uBOC data input x) (uBBw data input x) (xOC (hp x) (u26 data input x)) (tag x).node vm
   ·exact jpf ft mid (tag x).width mm (nn x) (qp9 data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha =>by unfold mark4 wl4;rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha =>by unfold purePaid wk2;rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha =>by unfold outerPaid wkj;rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
     (uBOC data input x) (uBBw data input x) (xOC (hp x) (u26 data input x)) (tag x).node vm
   ·exact jl5 ft mid (tag x).width mm (nn x) (qp9 data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha =>by unfold mark4 wl4;rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha =>by unfold purePaid wk2;rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha =>by unfold outerPaid wkj;rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
     (uBOC data input x) (uBBw data input x) (xOC (hp x) (u26 data input x)) (tag x).node vm
   ·exact jgv ft mid (tag x).width mm (nn x) (qp9 data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha =>by unfold mark4 wl4;rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha =>by unfold purePaid wk2;rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha =>by unfold outerPaid wkj;rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
     (uBOC data input x) (uBBw data input x) (xOC (hp x) (u26 data input x)) (tag x).node vm
   ·exact jyY ft mid (tag x).width mm (nn x) (qp9 data input x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha =>by unfold mark4 wl4;rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha =>by unfold purePaid wk2;rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha =>by unfold outerPaid wkj;rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact zWj ft mid (tag x).width mm (paidNon x) (paidReady x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha =>by unfold mark4 wl4;rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha =>by unfold purePaid wk2;rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha =>by unfold outerPaid wkj;rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact zWw ft mid (tag x).width mm (paidNon x) (paidReady x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha =>by unfold mark4 wl4;rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha =>by unfold purePaid wk2;rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha =>by unfold outerPaid wkj;rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact zCF ft mid (tag x).width mm (paidNon x) (paidReady x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha =>by unfold mark4 wl4;rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha =>by unfold purePaid wk2;rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha =>by unfold outerPaid wkj;rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
  by_cases dlog:rationalDerivative v₀=0
  ·left
   apply ac.pe8df dn jy ql
   have pt (x:L):=(ptCt x).1 dlog
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
   simp only[<-eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
   exact pay
  right
  constructor
  ·have hΛ:=wnJ v₀ (Z5.nz dlog) dlog S Finset.subset_union_right
   change (∑x∈S,ord x Λ)<=0 at hΛ
   have qln:((∑x∈S,ord x Λ+∑x∈S,ord x l:ℤ):ℚ)<=terminalCoordinates A B r 9:=by
    rw[<-ql]
    exact_mod_cast (show (∑x∈S,ord x Λ)+(∑x∈S,ord x l)<=(∑x∈S,ord x l) by omega)
   refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   ·apply (ac.pe8dn dn zd jy jf (qzd (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln ?_).1
    have pt (x:L):=((ptCt x).2 dlog).1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply (ac.pe8dn dn zd jy jf (qzd (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln ?_).2
    have pt (x:L):=((ptCt x).2 dlog).1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.pe8dn189 dn zd jy jf (qzd (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln
    have pt (x:L):=((ptCt x).2 dlog).2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.pe8dn191 dn zd jy jf (qzd (A:=A) (B:=B) (r:=r) S) mark4cap pureCap outerCap qln
    have pt (x:L):=((ptCt x).2 dlog).2.2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.pe8dn192 dn zd jy jf (qzd (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln
    have pt (x:L):=((ptCt x).2 dlog).2.2.2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.pe8dn193 dn zd jy jf (qzd (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln
    have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.e8PayJoint dn zd (qzd (A:=A) (B:=B) (r:=r) S) qln jf mnon pnon onon
     pureCrCap leadBudget resultBudget
    have pt (x:L):=
     add_nonneg (mul_nonneg (show (0:ℤ)<=2 by decide) ((ptCt x).2 dlog).1)
      (mul_nonneg (show (0:ℤ)<=3 by decide) ((ptCt x).2 dlog).2.2.1)
    have pay:=Finset.sum_le_sum (s:=S) fun x _ =>pt x
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
    convert pay using 1<;>ring
   ·apply ac.pe8GlobalPrice dn (qzd (A:=A) (B:=B) (r:=r) S) mnon markCap pureCap outerCap qln jf
    have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
    convert pay using 1<;>ring
   ·apply ac.pe8Integral77 dn paidCap mnon paidOverlap jy qln jf leadBudget resultBudget markCap pureCap outerCap
    ·have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.2.1
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
     simp only[<-eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
     simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
     convert pay using 1<;>ring
    ·have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.2.2.1
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
     simp only[<-eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
     simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
     convert pay using 1<;>ring
    ·have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.2.2.2
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
     simp only[<-eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
     simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
     convert pay using 1<;>ring
  ·
   apply ac.pe8do jy jf (qzd (A:=A) (B:=B) (r:=r) S) (uCWr (A:=A) (B:=B) (r:=r) S) (uCdN (A:=A) (B:=B) (r:=r) S)
   have pt (x:L):=jBS (hp x) (uqy data input x (hp x)) (uBBw data input x) (xOC (hp x) (u26 data input x)) (tag x).node (tag x).width (nn x) (qp9 data input x) (mn x) (show 0<=zlj D x by unfold zlj;split<;>decide) (jBc data input x)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
   simp only[<-eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
   exact pay
 apply ac.e8lo63Native77 (sites:=alt) alt.forget dn (qzd (A:=A) (B:=B) (r:=r) S) (uCWr (A:=A) (B:=B) (r:=r) S)
  (uDAh (A:=A) (B:=B) (r:=r) S) (uCdN (A:=A) (B:=B) (r:=r) S)
  (by change 0<=((uo7 D).card:ℚ);positivity)
  (by change 0<=((uiU.spots D).card:ℚ);positivity)
  (by
   change ((u2S D).card:ℚ)<=D.n1
   let one:=Finset.univ.filter fun i:BinaryIRSProfile.Index =>D.k i=1
   have sub:u2S D ⊆ one:=by
    intro i hi
    change i∈Finset.univ.filter (fun i =>D.k i=1)
    apply Finset.mem_filter.mpr
    unfold u2S at hi
    exact ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
   unfold ubN.n1
   exact_mod_cast Finset.card_le_card sub)
 ·have pt (x:L):=uCHE (jfk data input x) (tag x).node (tag x).width (hp x) (nn x) (qp9 data input x) (mn x) ⟨jMF data input x⟩
   (show 0<=wzO D x by unfold wzO;split<;>decide)
   (show 0<=zlj D x by unfold zlj;split<;>decide)
   ⟨fun hi _ hv he hk hr hw hg ha=>jZk data input x hk hr he hw hg ha hi hv⟩
   ⟨fun _ _ _ he hk hr _ hg ha=>jBc data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCHF (jfk data input x) (tag x).node (tag x).width (hp x) (nn x) (qp9 data input x) (mn x) ⟨jMF data input x⟩
   (show 0<=wzO D x by unfold wzO;split<;>decide)
   (show 0<=zlj D x by unfold zlj;split<;>decide)
   ⟨fun hi _ hv he hk hr hw hg ha=>jZk data input x hk hr he hw hg ha hi hv⟩
   ⟨fun _ _ _ he hk hr _ hg ha=>jBc data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCHG (jfk data input x) (tag x).node (tag x).width (hp x) (nn x) (qp9 data input x) (mn x) ⟨jMF data input x⟩
   (show 0<=wzO D x by unfold wzO;split<;>decide)
   (show 0<=zlj D x by unfold zlj;split<;>decide)
   ⟨fun hi _ hv he hk hr hw hg ha=>jZk data input x hk hr he hw hg ha hi hv⟩
   ⟨fun _ _ _ he hk hr _ hg ha=>jBc data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCHH (jfk data input x) (tag x).node (tag x).width (hp x) (nn x) (qp9 data input x) (mn x) ⟨jMF data input x⟩
   (show 0<=wzO D x by unfold wzO;split<;>decide)
   (show 0<=zlj D x by unfold zlj;split<;>decide)
   ⟨fun hi _ hv he hk hr hw hg ha=>jZk data input x hk hr he hw hg ha hi hv⟩
   ⟨fun _ _ _ he hk hr _ hg ha=>jBc data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCHI (jfk data input x) (tag x).node (tag x).width (hp x) (nn x) (qp9 data input x) (mn x) ⟨jMF data input x⟩
   (show 0<=wzO D x by unfold wzO;split<;>decide)
   (show 0<=zlj D x by unfold zlj;split<;>decide)
   ⟨fun hi _ hv he hk hr hw hg ha=>jZk data input x hk hr he hw hg ha hi hv⟩
   ⟨fun _ _ _ he hk hr _ hg ha=>jBc data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  exact pay
theorem FNF (data:A.TerminalData B r) (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
 (df₂:(J*e).derivative≠0)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^2)):NativeBill77 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=
 FNFNative77 data input J e Jn en gPow dPow df₂ f df hf
theorem FUM (data:A.TerminalData B r) (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
 (df₂:(J*e).derivative≠0)
 (f:EL) (hf:rho data=f^(8)):NativeBill77 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let S:=why A B
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S (Finset.Subset.refl S)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have pt (x:L):
  let i:=ucY D x
  let b:=uem D x
  let v:=udQ D x
  let k:=ord x (ext A.terminalK)
  let t:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
  let y:=ord x (ext (A.terminalY B))
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let a:=ord x (ext (planeMap (D.gj 2)))
  let c:=uf0 3 J x
  0<=3*k+10*t-5*y-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=uk9 3 J Jn x
  have hz:=uk9 3 e en x
  dsimp only at hg hz
  rw[<- gPow] at hg
  rw[<- dPow] at hz
  have dg:n.secondNumerator%8=0:=hg.2.1
  have dz:n.secondDenominator%8=0:=hz.2.1
  have hc:uf0 3 J x=n.secondNumerator-n.secondNumerator%16:=
   zmW 3 (by decide) J Jn gPow x
  have h:=rho_order data x m pr
  rw[hf,ord_pow x fn] at h
  change ((8:ℕ):ℤ)*ord x f=n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection) at h
  have td:(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection))%8=0:=by omega
  have st:=u6G data input atSite pr
  have es:=qbB (c:=uf0 3 J x) (P:=8) pr st (.inl rfl)
   (Int.dvd_iff_emod_eq_zero.mpr dg) (by omega) (by omega)
  dsimp only
  rw[ai,av]
  rcases es.cases with wi|⟨wm,wv,wp,gg⟩
  ·exact pd80 st es.an es.cn td wi
  exact pd81 st es.an (by clear*-gg;omega) dg hc td wm wv wp
 apply ac.d8Native77
 have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
 exact pay
end
end
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" =>algebraMap K L
section
set_option maxHeartbeats 2800000 in
private theorem uAaZ {H g c:ℤ} (hp:0<H) (mo:g%H=0)
 (cost:c=H*(g/H-(g/H)%2)) (upper:g<=H\/2*H<=g):
 (g<=2*H\/3*H<=g)/\(g<=3*H\/4*H<=g)/\(g<=H\/3*H<=g\/g<=c):=by
 have dv:=Int.dvd_iff_emod_eq_zero.mpr mo
 have gt3:g<=2*H\/3*H<=g:=by
  by_cases le:g<=2*H
  ·exact Or.inl le
  have t:=Int.le_of_dvd (show 0<g-2*H by omega) (dvd_sub dv (dvd_mul_left _ 2))
  omega
 refine ⟨gt3,?_,?_⟩
 ·by_cases le:g<=3*H
  ·exact Or.inl le
  have t:=Int.le_of_dvd (show 0<g-3*H by omega) (dvd_sub dv (dvd_mul_left _ 3))
  omega
 ·rcases upper with le|ge
  ·exact Or.inl le
  obtain le|gt:=gt3
  ·have eq:=le_antisymm le ge
   rw [eq,Int.mul_ediv_cancel _ hp.ne'] at cost
   norm_num at cost
   omega
  ·exact Or.inr (Or.inl gt)
private theorem uDzJ {p g d:ℤ} (pd:d∣p) (gd:d∣g):
 (p<=g\/g+d<=p)/\(p<=g+d\/g+2*d<=p):=by
 constructor
 ·by_cases pl:p<=g
  ·exact Or.inl pl
  have:=Int.le_of_dvd (show 0<p-g by omega) (dvd_sub pd gd)
  omega
 ·by_cases pl:p<=g+d
  ·exact Or.inl pl
  have:=Int.le_of_dvd (show 0<p-(g+d) by omega) (dvd_sub pd (dvd_add gd (dvd_refl _)))
  omega
section
set_option maxHeartbeats 4600000
set_option maxRecDepth 15000
structure NativeLedger77 (data : A.TerminalData B r) (j : ℕ) (J : K[X]) : Prop where
 input:NativeInputs A r
 factor : ∃ e:K[X],J ≠ 0/\e ≠ 0/\A.secondG B=J^(2^j)/\
  B.den=e^(2^j)/\(J*e).derivative ≠ 0
 orders : ∀ a:L,∃ (k:TerminalSiteKind) (m:ℤ),
  TerminalSiteAt D a k/\TerminalPointRows k (data.pointNumbers a m)/\
  ∀ c:Bill77.Charges,Bill77.LocalRows (Bill77.siteOf k (data.pointNumbers a m) c)/\
   Bill77.Pole77 (Bill77.siteOf k (data.pointNumbers a m) c)
 sums : ∀ sites:Finset L,why A B ⊆ sites->
  let g:=ext (planeMap (A.secondG B))
  let rv:=ext R
  let k:=ext A.terminalK
  let d:=ext (A.terminalD B)
  let y:=ext (A.terminalY B)
  let lead:=ext (planeMap (D.gj 2))
  Account (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)
   (∑ x∈sites,ucY D x) (∑ x∈sites,uem D x)
   (∑ x∈sites,udQ D x) (∑ x∈sites,ord x k) (∑ x∈sites,ord x d)
   (∑ x∈sites,ord x y) (∑ x∈sites,ord x rv) (∑ x∈sites,ord x g)
   (∑ x∈sites,ord x lead) (∑ x∈sites,ord x lead%2) (∑ x∈sites,uf0 j J x)
theorem nativeLedger77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J ≠ 0) (en:e ≠ 0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df:(J*e).derivative ≠ 0):NativeLedger77 data j J:=by
 refine ⟨input,⟨e,Jn,en,gPow,dPow,df⟩,?_,account data input j J e Jn en gPow dPow df⟩
 intro a
 obtain ⟨k,site⟩:=ujT D input.cap a
 obtain ⟨m,rows,pole⟩:=data.poleRows77 input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive a site
 exact ⟨k,m,site,rows,fun c => ⟨Bill77.localRows rows c,pole c⟩⟩
private theorem oneAt77 {D:ubN} {j:BinaryIRSProfile.Index} {x:L}
 (jx:x=jK (BinaryIRSProfile.domain j)):
 uem D x=(if D.k j=1 then 1 else 0):=by
 unfold uem
 have e:x∈ui8 D↔D.k j=1:=by
  constructor
  ·intro hit
   obtain ⟨i,im,ix⟩:=Finset.mem_map.mp hit
   have ix':jK (BinaryIRSProfile.domain i)=x:=ix
   rw[jx] at ix'
   have ij:=BinaryIRSProfile.domain.injective ((jK).injective ix')
   subst i
   exact (Finset.mem_filter.mp im).2
  ·intro l
   exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩,jx.symm⟩
 simp only[e]
private def oneIndicator77:TerminalSiteKind->ℤ
 | .one => 1
 | _ => 0
private theorem oneKind77 {a:L} {k:TerminalSiteKind} (site:TerminalSiteAt D a k) :
 uem D a=oneIndicator77 k:=by
 cases site with
 | exterior away =>
  apply if_neg
  intro h
  obtain ⟨i,_,he⟩:=Finset.mem_map.mp h
  exact away ⟨i,he.symm⟩
 | high i hi hi2 _ => rw [oneAt77 hi,hi2];decide
 | exception i hi he => rw [oneAt77 hi,he.1];decide
 | three i hi hi3 => rw [oneAt77 hi,hi3];decide
 | one i hi hi1 => rw [oneAt77 hi,hi1];decide
 | zero i hi hi0 => rw [oneAt77 hi,hi0];decide
/-- Enlarge a branch support before summing. The order and charge coordinates
are tied to one site map, including the middle term and the cross polynomial. -/
theorem NativeLedger77.ledger {data:A.TerminalData B r} {j:ℕ} {J:K[X]}
 (bill:NativeLedger77 data j J)
 {x:Scalar77.Point}
 (c:Bill77.Coordinates x (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree)
 (start:Finset L) :
 ∃ (S:Finset L) (k:L->TerminalSiteKind) (m:L->ℤ),
  start ⊆ S/\why A B ⊆ S/\
  (∀ a,TerminalSiteAt D a (k a)/\TerminalPointRows (k a) (data.pointNumbers a (m a)))/\
  ∀ ch:L->Bill77.Charges,(∀ a ∈ S,(ch a).zc=uf0 j J a)->
   let v:=fun a => Bill77.siteOf (k a) (data.pointNumbers a (m a)) (ch a)
   Bill77.Ledger S v x/\∀ a,Bill77.LocalRows (v a)/\Bill77.Pole77 (v a):=by
 have input:=bill.input
 have base:=u7r data input
 have pn:A.P ≠ 0:=by
  intro hz
  have eq:=A.cross_eq B
  rw [hz] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (plane_ne data.cross_ne)) eq.symm
 choose k m info using bill.orders
 let S:=(start ∪ why A B) ∪ terminalSupport (ext A.P) ∪
  (terminalSupport (ext (planeMap (D.gj 1))) ∪ terminalSupport (ext (planeMap Ndom)))
 have hs:why A B ⊆ S:=by intro a h;simp [S,h]
 refine ⟨S,k,m,?_,hs,fun a => ⟨(info a).1,(info a).2.1⟩,?_⟩
 ·intro a h
  simp [S,h]
 intro ch cost v
 refine ⟨?_,fun a => (info a).2.2 (ch a)⟩
 have point (a:L):=(info a).2.1
 refine c.ledger ?_ base.p13 (by simpa only [BetaKernel.Table.terminalSmall.uhj,sub_eq_add_neg] using base.p16) ?_ ?_ ?_ ?_
 ·have ac:=bill.sums S hs
  have low:(∑ a ∈ S,(v a).i)=∑ a ∈ S,ucY D a:=
   Finset.sum_congr rfl fun a _ => ((info a).1.site_values).2.1.symm
  have one:(∑ a ∈ S,(v a).b)=∑ a ∈ S,uem D a:=
   Finset.sum_congr rfl fun a _ => (oneKind77 (info a).1).symm
  have three:(∑ a ∈ S,(v a).H)=∑ a ∈ S,udQ D a:=
   Finset.sum_congr rfl fun a _ => ((info a).1.site_values).2.2.symm
  have den:(∑ a ∈ S,((v a).d+(v a).C))=∑ a ∈ S,ord a (ext (A.terminalD B)):=
   Finset.sum_congr rfl fun a _ => (point a).D_eq.symm
  have zc:(∑ a ∈ S,(v a).zc)=∑ a ∈ S,uf0 j J a:=
   Finset.sum_congr rfl cost
  rw [low,one,three,den,zc]
  exact ac
 ·have eq:(∑ a ∈ S,((v a).d+2*(v a).C))=∑ a ∈ S,ord a (ext A.P):=
   Finset.sum_congr rfl fun a _ => (point a).umD.symm
  rw [eq,ucW _ _ (Finset.subset_union_right.trans Finset.subset_union_left:terminalSupport (ext A.P) ⊆ S)]
  rw [uec _ _ pn]
  have h:=c.c17
  simp only [terminalCoordinates] at h
  exact Int.cast_injective h.symm
 ·have cover1:terminalSupport (ext (planeMap (D.gj 1))) ⊆ S:=
   Finset.subset_union_left.trans Finset.subset_union_right
  have cover0:terminalSupport (ext (planeMap Ndom)) ⊆ S:=
   Finset.subset_union_right.trans Finset.subset_union_right
  have nz:Ndom ≠ 0:=by
   intro h
   have hd:=ucP.udu
   rw [h,natDegree_zero] at hd
   contradiction
  change (∑ a ∈ S,(ord a (ext (planeMap (D.gj 1)))-ord a (ext (planeMap Ndom))))=x.x9
  rw [Finset.sum_sub_distrib,ucW _ _ cover1,ucW _ _ cover0,uec _ _ (plane_ne input.bn),
   uec _ _ (plane_ne nz),spatialDegree_algebraMap,spatialDegree_algebraMap,ucP.udu]
  have h:=c.c9
  simp only [terminalCoordinates] at h
  have eq:=Int.cast_injective h.symm
  simpa using eq
 ·exact fun a _ => (point a).second_factor
 ·exact fun a _ => ((info a).2.2 (ch a)).1.h35
/-- Use the logarithmic derivative and the two orders from the very same
site as the booked cost. Only the route's auxiliary charges are free. -/
def logCharges77 (p:Site77.Point) (aux:Bill77.Charges):Bill77.Charges:=
 { aux with D:=p.D,u:=p.u,n:=p.n,chi:=p.chi,zc:=p.c }
theorem NativeLedger77.charged {data:A.TerminalData B r} {j l:ℕ} {J:K[X]}
 {st:Bool} {f:EL} (bill:NativeLedger77 data j J)
 (log:LogSites77 data st j l J f) {x:Scalar77.Point}
 (c:Bill77.Coordinates x (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree)
 (χ δ : EL) (start:Finset L) :
 ∃ (S:Finset L) (k:L->TerminalSiteKind) (m:L->ℤ),
  start ⊆ S/\why A B ⊆ S/\
  (∀ a,TerminalSiteAt D a (k a)/\TerminalPointRows (k a) (data.pointNumbers a (m a)))/\
  ∀ aux:L->Bill77.Charges,
   let p:=sitePoint77 A B j J f χ δ
   let v:=fun a => Bill77.siteOf (k a) (data.pointNumbers a (m a)) (logCharges77 (p a) (aux a))
   Bill77.Ledger S v x/\(∑ a ∈ S,(v a).D)<=0/\
    (∀ a,Bill77.LocalRows (v a)/\(p a).frame st j l/\(p a).place/\(p a).mid/\Bill77.Pole77 (v a)):=by
 obtain ⟨S,k,m,cover,wh,ord,build⟩:=
  bill.ledger c (start ∪ terminalSupport (rationalDerivative f/f))
 refine ⟨S,k,m,Finset.subset_union_left.trans cover,wh,ord,?_⟩
 intro aux p v
 obtain ⟨totals,localRows⟩:=build (fun a => logCharges77 (p a) (aux a)) (fun _ _ => rfl)
 have pay:=log.charge χ δ S wh (Finset.subset_union_right.trans cover)
 exact ⟨totals,pay.2,fun a => ⟨(localRows a).1,(log.sites χ δ a).1,
  (log.sites χ δ a).2.1,(log.sites χ δ a).2.2,(localRows a).2⟩⟩
/-- The extra relations specific to the square-root cut. The frame and
the common point rows discharge all other fields of Q46. -/
structure SquareOrders77 (s : Bill77.Site) : Prop where
 h61:((s.g=0)\/(s.aa=0))
 h28:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))
 h31:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))
 h63:(((s.u=s.n)/\(s.u<=0))\/((s.n=0)/\(s.n<=s.u))\/((s.u=0)/\(s.u<=s.n)))
 h49:(if ((s.u%2)=1) then (s.D=(-1)) else ((s.D%2)=0))
 h50:(((s.n > 0)/\(s.u=0))->(s.D>=(s.n-(s.n%2))))
 h120:(((s.G=8)/\(s.bb=0)/\(s.u=0)/\(s.n>=4))->(s.D>=6))
theorem squareRows77 {s:Bill77.Site}
 (loc:Bill77.LocalRows s)
 (fr:EFrame true 3 1 s.i s.b s.H s.K (s.j+2*s.C) s.f (s.G-s.R) s.G s.a s.bb s.u s.n s.D)
 (special:SquareOrders77 s):Bill77.Q46.Facts s:=by
 constructor
 ·exact loc.h0
 ·exact loc.h1
 ·exact fr.st.bi
 ·exact loc.h2
 ·exact loc.h3
 ·exact loc.h4
 ·exact loc.h5
 ·exact loc.h6
 ·exact loc.h7
 ·exact loc.h8
 ·exact loc.h9
 ·exact loc.h10
 ·exact loc.h11
 ·exact loc.h12
 ·exact loc.h13
 ·exact loc.h14
 ·exact loc.h15
 ·exact loc.h16
 ·exact loc.h17
 ·exact loc.h18
 ·exact loc.h19
 ·exact loc.h20
 ·exact loc.h21
 ·exact loc.h22
 ·exact special.h61
 ·exact loc.h24
 ·exact loc.h25
 ·exact loc.h26
 ·exact special.h28
 ·exact loc.h29
 ·exact loc.h30
 ·exact special.h31
 ·exact loc.h33
 ·exact loc.h34
 ·exact loc.h35
 ·exact loc.h36
 ·exact loc.h37
 ·exact loc.h38
 ·exact loc.h39
 ·exact fr.st.so
 ·exact fr.st.rn
 ·exact Int.emod_eq_zero_of_dvd (by simpa using fr.gd)
 ·simpa only [pow_one] using fr.ord
 ·exact special.h63
 ·exact fr.lo
 ·simpa only [pow_one,cond_true,<- mul_assoc,show (2:ℤ)*2=4 by decide] using fr.cases
 ·exact special.h49
 ·exact special.h50
 ·exact special.h120
 ·exact loc.h64
 ·exact loc.h65
/-- The order map in the square-root case supplies the ledger and the
cost modulo sixteen simultaneously. -/
theorem NativeLedger77.squareSupport {data:A.TerminalData B r} {J:K[X]} {f:EL}
 (bill:NativeLedger77 data 3 J) (log:LogSites77 data true 3 1 J f)
 {x:Scalar77.Point}
 (c:Bill77.Coordinates x (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree)
 (special : ∀ a k m,TerminalSiteAt D a k->TerminalPointRows k (data.pointNumbers a m)->
  SquareOrders77 (Bill77.siteOf k (data.pointNumbers a m)
   (logCharges77 (sitePoint77 A B 3 J f 0 0 a) ⟨0,0,0,0,0,0,0,0,0⟩))) :
 ∃ (S:Finset L) (v:L->Bill77.Site),
  Bill77.uAQG_0Totals S v x/\Bill77.uAQG_1Totals S v x/\
   ∀ a ∈ S,Bill77.Q46.Facts (v a):=by
 obtain ⟨S,k,m,_,_,orders,build⟩:=bill.charged log c 0 0 ∅
 let p:=sitePoint77 A B 3 J f 0 0
 let zero:Bill77.Charges:=⟨0,0,0,0,0,0,0,0,0⟩
 let v:=fun a => Bill77.siteOf (k a) (data.pointNumbers a (m a)) (logCharges77 (p a) zero)
 obtain ⟨l,dn,pts⟩:=build (fun _ => zero)
 obtain ⟨e,Jn,_,gp,_⟩:=bill.factor
 have cost:4*(∑ a ∈ S,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19:=by
  have eq:(∑ a ∈ S,(v a).zc)=∑ a ∈ S,((v a).G-(v a).G%16):=
   Finset.sum_congr rfl fun a _ => zmW 3 (by decide) J Jn gp a
  rw [<- eq]
  exact l.sumcost
 refine ⟨S,v,l.uAQG_0 dn cost,l.uAQG_1 dn cost,?_⟩
 intro a _
 have site:=(orders a).1
 have rows:=(orders a).2
 refine squareRows77 (pts a).1 ?_ (special a (k a) (m a) site rows)
 have fr:=(pts a).2.1
 have ri:(p a).i=(v a).i:=by
  dsimp only [p,sitePoint77,v,Bill77.siteOf]
  exact site.site_values.2.1
 have rb:(p a).b=(v a).b:=by
  dsimp only [p,sitePoint77,v,Bill77.siteOf]
  exact oneKind77 site
 have rh:(p a).v=(v a).H:=by
  dsimp only [p,sitePoint77,v,Bill77.siteOf]
  exact site.site_values.2.2
 have rr:(p a).r=(v a).j+2*(v a).C:=by
  change 2*(data.pointNumbers a (m a)).terminalDenominator+(data.pointNumbers a (m a)).finalSource=
   (data.pointNumbers a (m a)).firstCoefficient+2*(data.pointNumbers a (m a)).crossPolynomial
  rw [rows.D_eq,rows.second_factor]
  ring
 change (p a).frame true 3 1 at fr
 unfold Site77.Point.frame at fr
 rw [ri,rb,rh,rr] at fr
 dsimp only [p,sitePoint77,v,Bill77.siteOf,logCharges77,Site77.Point.w,NativeAlphaData.TerminalData.pointNumbers,NativeAlphaData.terminalY] at fr ⊢
 exact fr
private def tri77 (a b c:ℤ):Prop:=
 (a=b/\a<=c)\/(b=c/\b<=a)\/(a=c/\a<=b)
private theorem addOrders77 (x:L) {u v w:EL} (hu:u ≠ 0) (hv:v ≠ 0)
 (hw:w ≠ 0) (eq:u+v=w) :
 tri77 (ord x u) (ord x v) (ord x w):=by
 obtain ⟨p,q,r⟩:=u44 x hu hv hw eq
 unfold tri77
 omega
private theorem logOrders77 (x:L) {f:EL} (fn:f ≠ 0) (df:rationalDerivative f ≠ 0) :
 let u:=ord x f
 let n:=ord x (f+1)
 let d:=ord x (rationalDerivative f/f)
 tri77 u n 0/\(if u%2=1 then d=-1 else d%2=0)/\
  (n > 0/\u=0->d>=n-n%2):=by
 have one:rationalDerivative (1:EL)=0:=by
  rw [<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
 have fd:rationalDerivative (f+1)=rationalDerivative f:=by rw [ufR,one,add_zero]
 have an:f+1 ≠ 0:=by
  intro h
  apply df
  rw [(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _),one]
 dsimp only
 rw [ord_div x df fn]
 refine ⟨?_,?_,?_⟩
 ·have h:=addOrders77 x fn one_ne_zero an rfl
  rw [ord_one] at h
  unfold tri77 at *
  omega
 ·split
  next odd =>
   rw [(uq2 x fn odd).2]
   omega
  next even =>
   have nz:rationalOdd f ≠ 0:=by
    intro h
    apply df
    rw [rationalDerivative,h,zero_pow (by decide)]
   rw [rationalDerivative,ord_pow x nz]
   norm_num
   <;> omega
 ·rintro ⟨_,u⟩
  have h:=ugV x an (by rw [fd];exact df)
  rw [fd] at h
  omega
private theorem firstCoprime77 (A:NativeAlphaData s p q R T) (x:L) :
 ord x (ext (planeMap A.G))=0\/ord x (ext (planeMap A.layer.den))=0:=by
 have cp:IsCoprime A.G A.layer.den:=by
  obtain ⟨u,v,h⟩:=A.layer.coprime
  let iv:=C A.gamma⁻¹
  have unit:iv*C A.gamma=1:=by
   rw [show iv=C A.gamma⁻¹ from rfl,<- C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine ⟨u*iv,v-u*iv*A.nu,?_⟩
  unfold NativeAlphaData.G alphaG
  calc
   _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
   _=_:=by rw [unit,mul_one,h]
 rw [ucj,ucj]
 by_cases gm:(A.G.map jK).eval x=0
 ·right
  have dm:(A.layer.den.map jK).eval x ≠ 0:=by
   intro en
   obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
   have t:=congrArg (eval x) h
   change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at t
   simp only [eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at t
   exact zero_ne_one t
  rw [rootMultiplicity_eq_zero dm,Nat.cast_zero]
 ·left
  rw [rootMultiplicity_eq_zero gm,Nat.cast_zero]
private theorem sourceTriangles77 (data:A.TerminalData B r) (x:L) :
 let e:=ord x (ext (planeMap Ndom))
 let a:=ord x (ext (planeMap A.layer.den))
 let b:=ord x (ext (planeMap B.den))
 let f:=ord x (ext (A.terminalY B))
 let g:=ord x (ext (planeMap (A.secondG B)))
 let y:=ord x (ext (planeMap A.Y))
 let c:=ord x (ext (A.terminalCross B))
 tri77 e (f-4*b) (4*(g-b))/\tri77 (y-4*a) (f-4*b) (4*c-4*a-4*b):=by
 have ne {p:K[X]} (pn:p ≠ 0):ext (planeMap p) ≠ 0:=
  (_root_.map_ne_zero ext).mpr (plane_ne pn)
 have nn:Ndom ≠ 0:=by
  intro h
  have e:=ucP.udu
  rw [h,natDegree_zero] at e
  omega
 have cy:A.Y ≠ 0:=(uic A.layer.coprime).ne_zero
 have cf:alphaY (C A.eta) B.num B.den ≠ 0:=(uic B.coprime).ne_zero
 have cn:=ne (C_ne_zero.mpr A.gamma_ne)
 have f1:=ne cf
 have a1:=ne A.layer.den_ne
 have b1:=ne B.den_ne
 have c1:=ne data.cross_ne
 have g1:=ne data.secondG_ne
 have l:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=
  B.locator
 have t:=congrArg ext (congrArg planeMap l)
 simp only [map_mul,map_add,map_pow] at t
 have o:=addOrders77 x (mul_ne_zero (pow_ne_zero 4 cn) f1) (pow_ne_zero 4 g1)
  (mul_ne_zero (ne nn) (pow_ne_zero 4 b1)) t.symm
 rw [ord_mul x (pow_ne_zero 4 cn) f1,ord_pow x cn,uiZ,ord_pow x g1,
  ord_mul x (ne nn) (pow_ne_zero 4 b1),ord_pow x b1] at o
 have h:B.den^4*A.Y+alphaY (C A.eta) B.num B.den*A.layer.den^4=(A.cross B)^4:=by
  unfold NativeAlphaData.Y NativeAlphaData.cross alphaY
  rw [show ∀ x y:K[X],(x+y)^4=x^4+y^4 from fun x y => add_pow_char_pow x y 2 2]
  linear_combination CharTwo.two_eq_zero (R:=K[X])*B.den^4*A.layer.den^4*(Polynomial.X+(C A.eta)^2*Polynomial.X^2)
 have q:=congrArg ext (congrArg planeMap h)
 simp only [map_mul,map_add,map_pow] at q
 have p:=addOrders77 x (mul_ne_zero (pow_ne_zero 4 b1) (ne cy))
  (mul_ne_zero f1 (pow_ne_zero 4 a1)) (pow_ne_zero 4 c1) q
 rw [ord_mul x (pow_ne_zero 4 b1) (ne cy),ord_pow x b1,ord_mul x f1 (pow_ne_zero 4 a1),
  ord_pow x a1,ord_pow x c1] at p
 dsimp only [NativeAlphaData.terminalCross,NativeAlphaData.terminalY]
 rw [map_mul,ord_mul x cn c1,uiZ]
 clear * - o p
 unfold tri77 at *
 norm_num only [Nat.cast_ofNat] at o p
 constructor <;> omega
theorem NativeLedger77.squareSites77 {data:A.TerminalData B r} {J:K[X]} {f:EL}
 (bill:NativeLedger77 data 3 J) (log:LogSites77 data true 3 1 J f)
 (fn:f ≠ 0) (df:rationalDerivative f ≠ 0)
 (flat : ∀ a:L,ord a (ext (planeMap (A.secondG B)))=8->
  ord a (ext (planeMap B.den))=0->ord a f=0->
  2<=ord a (rationalDerivative f/f)/\(4<=ord a (f+1)->6<=ord a (rationalDerivative f/f))) :
 Bill77.SquareSites77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree:=by
 intro x c _
 obtain ⟨S,v,t0,t1,p⟩:=bill.squareSupport log c (by
  intro a k m site _rows
  obtain ⟨h28,h31⟩:=sourceTriangles77 data a
  rw [site.site_values.1] at h28
  obtain ⟨h63,h49,h50⟩:=logOrders77 a fn df
  exact ⟨firstCoprime77 A a,h28,h31,h63,h49,h50,
   fun ⟨gh,bh,z,n⟩ => (flat a gh bh z).2 n⟩)
 exact ⟨L,S,v,t0,t1,p⟩
private theorem firstTriangle77 (A:NativeAlphaData s p q R T) (qn:q ≠ 0) (x:L) :
 let a:=ord x (ext (planeMap A.layer.den))
 tri77 (ord x (ext (planeMap Ndom))) (ord x (ext (planeMap A.Y))-4*a)
  (4*(ord x (ext (planeMap A.G))-a)):=by
 have ne {p:K[X]} (pn:p ≠ 0):ext (planeMap p) ≠ 0:=
  (_root_.map_ne_zero ext).mpr (plane_ne pn)
 have nn:Ndom ≠ 0:=by
  intro h
  have e:=ucP.udu
  rw [h,natDegree_zero] at e
  omega
 have gn:planeMap A.G ≠ 0:=by
  have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  intro z
  exact plane_ne qn (by rw [h,z];ring)
 have g1:=(_root_.map_ne_zero ext).mpr gn
 have cy:A.Y ≠ 0:=(uic A.layer.coprime).ne_zero
 have cn:=ne (C_ne_zero.mpr A.gamma_ne)
 have a1:=ne A.layer.den_ne
 have l:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
 have t:=congrArg ext (congrArg planeMap l)
 simp only [map_mul,map_add,map_pow] at t
 have o:=addOrders77 x (mul_ne_zero (pow_ne_zero 4 cn) (ne cy)) (pow_ne_zero 4 g1)
  (mul_ne_zero (ne nn) (pow_ne_zero 4 a1)) t.symm
 rw [ord_mul x (pow_ne_zero 4 cn) (ne cy),ord_pow x cn,uiZ,ord_pow x g1,
  ord_mul x (ne nn) (pow_ne_zero 4 a1),ord_pow x a1] at o
 clear * - o
 dsimp only
 unfold tri77 at *
 norm_num only [Nat.cast_ofNat] at o
 omega
private theorem costResidue77 {j:ℕ} {a:K[X]} (an:a ≠ 0) (x:L) :
 let g:=ord x (ext (planeMap (a^(2^j))))
 uf0 j a x=g-g%(2*(2:ℤ)^j):=by
 dsimp only
 rw [map_pow,map_pow,ord_pow x ((_root_.map_ne_zero ext).mpr (plane_ne an)),ucj]
 unfold uf0
 rw [Nat.cast_pow,Nat.cast_ofNat,mul_comm 2 ((2:ℤ)^j),Int.mul_emod_mul_of_pos _ _ (by positivity)]
 ring
private structure OrderFrame77 (st:Bool) (j l:ℕ) (s:Bill77.Site):Prop where
 fr:EFrame st j l s.i s.b s.H s.K (s.j+2*s.C) s.f (s.G-s.R) s.G s.a s.bb s.u s.n s.D
 md:Middle69 s.i s.H s.K (s.j+2*s.C) s.f (s.G-s.R) s.G s.a
 pl:Site77.Place s.i s.H s.K (s.j+2*s.C) s.f (s.G-s.R) s.G s.a
 h61:s.g=0\/s.aa=0
 h62:tri77 s.e (s.yVal-4*s.aa) (4*(s.g-s.aa))
 h28:tri77 s.e (s.f-4*s.bb) (4*(s.G-s.bb))
 h31:tri77 (s.yVal-4*s.aa) (s.f-4*s.bb) (4*s.C-4*s.aa-4*s.bb)
 h63:tri77 s.u s.n 0
 h49:if s.u%2=1 then s.D=-1 else s.D%2=0
 h50:s.n > 0/\s.u=0->s.D>=s.n-s.n%2
private theorem orderFrame77 {data:A.TerminalData B r} {a:L} {k:TerminalSiteKind}
 {m:ℤ} {st:Bool} {j l:ℕ} {J:K[X]} {f:EL}
 (site:TerminalSiteAt D a k) (rows:TerminalPointRows k (data.pointNumbers a m))
 (input:NativeInputs A r) (log:LogSites77 data st j l J f)
 (fn:f ≠ 0) (df:rationalDerivative f ≠ 0) (χ δ : EL) (aux:Bill77.Charges) :
 OrderFrame77 st j l (Bill77.siteOf k (data.pointNumbers a m)
  (logCharges77 (sitePoint77 A B j J f χ δ a) aux)):=by
 let p:=sitePoint77 A B j J f χ δ a
 let v:=Bill77.siteOf k (data.pointNumbers a m) (logCharges77 p aux)
 have ri:p.i=v.i:=by
  dsimp only [p,sitePoint77,v,Bill77.siteOf]
  exact site.site_values.2.1
 have rb:p.b=v.b:=by
  dsimp only [p,sitePoint77,v,Bill77.siteOf]
  exact oneKind77 site
 have rh:p.v=v.H:=by
  dsimp only [p,sitePoint77,v,Bill77.siteOf]
  exact site.site_values.2.2
 have rr:p.r=v.j+2*v.C:=by
  change 2*(data.pointNumbers a m).terminalDenominator+(data.pointNumbers a m).finalSource=
   (data.pointNumbers a m).firstCoefficient+2*(data.pointNumbers a m).crossPolynomial
  rw [rows.D_eq,rows.second_factor]
  ring
 have fr:p.frame st j l/\p.place/\p.mid:=log.sites χ δ a
 unfold Site77.Point.frame Site77.Point.place Site77.Point.mid at fr
 rw [ri,rb,rh,rr] at fr
 have h62:=firstTriangle77 A input.qn a
 obtain ⟨h28,h31⟩:=sourceTriangles77 data a
 rw [site.site_values.1] at h28 h62
 obtain ⟨h63,h49,h50⟩:=logOrders77 a fn df
 dsimp only [p,sitePoint77,v,Bill77.siteOf,logCharges77,Site77.Point.w,NativeAlphaData.TerminalData.pointNumbers,NativeAlphaData.terminalY] at fr ⊢
 exact ⟨fr.1,fr.2.2,fr.2.1,firstCoprime77 A a,h62,h28,h31,h63,h49,h50⟩
private theorem OrderFrame77.toRiseFrame {s:Bill77.Site} {j:ℕ}
 (ofr:OrderFrame77 true j 0 s) (loc:Bill77.LocalRows s) (tw:(s.f+s.u)%4<=1) :
 Bill77.RiseFrame s:=by
 obtain ⟨fr,md,pl,h61,h62,h28,h31,h63,h49,h50⟩:=ofr
 constructor
 ·exact loc.h0
 ·exact loc.h1
 ·exact loc.h2
 ·exact loc.h3
 ·exact loc.h4
 ·exact loc.h5
 ·exact loc.h6
 ·exact loc.h7
 ·exact loc.h8
 ·exact loc.h10
 ·exact loc.h11
 ·exact loc.h12
 ·exact loc.h13
 ·exact loc.h14
 ·exact loc.h15
 ·exact loc.h16
 ·exact loc.h17
 ·exact loc.h18
 ·exact loc.h19
 ·exact loc.h20
 ·exact loc.h21
 ·exact loc.h22
 ·exact loc.h23
 ·exact loc.h24
 ·exact loc.h25
 ·exact loc.h26
 ·exact loc.h27
 ·exact h28
 ·exact loc.h29
 ·exact loc.h30
 ·exact h31
 ·exact loc.h32
 ·exact loc.h33
 ·exact loc.h34
 ·exact loc.h35
 ·exact loc.h36
 ·exact loc.h37
 ·exact loc.h38
 ·exact loc.h39
 ·exact fr.st.so
 ·exact fr.st.rn
 ·exact by simpa only [pow_zero] using fr.ord
 ·exact fr.lo
 ·exact by simpa only [pow_zero,one_mul,cond_true] using fr.cases
 ·exact md.shift
 ·exact fun ⟨a,b,c⟩ => md.small a b c
 ·exact h49
 ·exact h50
 ·exact tw
 ·exact by intro h;have:=pl.tight h;omega
 ·exact h61
 ·exact h62
 ·exact h63
 ·exact loc.h64
 ·exact loc.h65
private theorem OrderFrame77.toQ40 {s:Bill77.Site}
 (ofr:OrderFrame77 true 2 0 s) (loc:Bill77.LocalRows s) :
 Bill77.Q40.Facts s:=by
 obtain ⟨fr,md,pl,h61,h62,h28,h31,h63,h49,h50⟩:=ofr
 constructor
 ·exact loc.h0
 ·exact loc.h1
 ·exact fr.st.bi
 ·exact loc.h2
 ·exact loc.h3
 ·exact loc.h4
 ·exact loc.h5
 ·exact loc.h6
 ·exact loc.h7
 ·exact loc.h8
 ·exact loc.h9
 ·exact loc.h10
 ·exact loc.h11
 ·exact loc.h12
 ·exact loc.h13
 ·exact loc.h14
 ·exact loc.h15
 ·exact loc.h16
 ·exact loc.h17
 ·exact loc.h18
 ·exact loc.h19
 ·exact loc.h20
 ·exact loc.h21
 ·exact loc.h22
 ·exact loc.h23
 ·exact h61
 ·exact loc.h24
 ·exact loc.h25
 ·exact loc.h26
 ·exact h62
 ·exact h28
 ·exact loc.h29
 ·exact loc.h30
 ·exact h31
 ·exact loc.h32
 ·exact loc.h33
 ·exact loc.h34
 ·exact loc.h35
 ·exact loc.h36
 ·exact loc.h38
 ·exact loc.h39
 ·exact fr.st.so
 ·exact fr.st.rn
 ·exact Int.emod_eq_zero_of_dvd (by simpa using fr.gd)
 ·exact by simpa only [pow_zero] using fr.ord
 ·exact fr.lo
 ·exact by simpa only [pow_zero,one_mul,cond_true] using fr.cases
 ·exact md.shift
 ·exact h49
 ·exact h50
 ·exact loc.h64
 ·exact by intro h;have:=pl.tight h;omega
section
variable {k l : Type*} [Field k] [Field l]
private theorem simpleRoot77 (x:l) (a:l[X]) (an:a ≠ 0) (m:a.rootMultiplicity x=1) :
 a.eval x=0/\a.derivative.eval x≠0:=by
 have h:a.eval x=0:=(rootMultiplicity_pos an).mp (by omega)
 refine ⟨h,?_⟩
 obtain ⟨u,hu⟩:=(dvd_iff_isRoot.mpr h:Polynomial.X-C x ∣ a)
 rw [hu,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
  eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
 intro hz
 obtain ⟨v,hv⟩:=(dvd_iff_isRoot.mpr hz:Polynomial.X-C x ∣ u)
 have tw:2<=a.rootMultiplicity x:=(le_rootMultiplicity_iff an).mpr
  ⟨v,by rw [hu,hv,sq,mul_assoc]⟩
 omega
private theorem bottomRoot77 (j:k →+* l) (x:l) (a b p q r:k[X])
 (ha:(a.map j).eval x=0) (hd:(a.map j).derivative.eval x≠0)
 (eq:p^2=(a*b).derivative) (hq:(q.map j).eval x=0)
 (h:0<((p^2+q*r).map j).rootMultiplicity x):(b.map j).eval x=0:=by
 have hn:(p^2+q*r).map j≠0:=fun z => by rw [z,rootMultiplicity_zero] at h;omega
 have ev:((p^2+q*r).map j).eval x=0:=(rootMultiplicity_pos hn).mp h
 rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,eval_add,eval_mul,eval_pow,
  hq,zero_mul,add_zero] at ev
 have hp:=sq_eq_zero_iff.mp ev
 have t:=congrArg (fun g:k[X] => (g.map j).eval x) eq
 rw [Polynomial.map_pow,<- derivative_map,Polynomial.map_mul,derivative_mul,eval_pow,hp,
  zero_pow (by decide),eval_add,eval_mul,eval_mul,ha,zero_mul,add_zero] at t
 exact (mul_eq_zero.mp t.symm).resolve_left hd
end
private theorem outerPositive77 {v:Bill77.Site} (t:Bill77.LocalRows v)
 (so:4*v.H-3*v.i+v.b<=2*v.K-(v.G-v.R))
 (e:v.e=0) (a:v.a=1) (h:0 < v.h):0 < 2*v.K/\0 < v.j+2*v.g:=by
 have:=t.h0
 have:=t.h1
 have:=t.h2
 have:=t.h3
 have:=t.h4
 have:=t.h8
 have:=t.h13
 have:=t.h16
 have:=t.h18
 have:=t.h20
 have:=t.h29
 have:=t.h36
 omega
private theorem outerRoot77 {data:A.TerminalData B r} (input:NativeInputs A r)
 {x:L} {k:TerminalSiteKind} {m:ℤ} {aux:Bill77.Charges}
 (site:TerminalSiteAt D x k) (rows:TerminalPointRows k (data.pointNumbers x m))
 (so:let v:=Bill77.siteOf k (data.pointNumbers x m) aux
  4*v.H-3*v.i+v.b<=2*v.K-(v.G-v.R))
 (en:k.isNode=0) (an:ord x (ext (planeMap (D.gj 2)))=1)
 (mn:0 < (data.pointNumbers x m).middle):x ∈ uiU.spots D:=by
 have zero:=site.site_values.1.trans en
 have away : ¬∃ i:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain i):=by
  cases site with
  | exterior away => exact away
  | _ => exact False.elim (one_ne_zero en)
 obtain ⟨vk,vq⟩:=outerPositive77 (Bill77.localRows rows aux) so en an mn
 change 0 < 2*(data.pointNumbers x m).determinantRoot at vk
 change 0 < (data.pointNumbers x m).firstCoefficient+2*(data.pointNumbers x m).firstNumerator at vq
 rw [<- rows.det_eq] at vk
 rw [<- rows.wronskian] at vq
 change 0 < ord x (ext (udG p q r)) at vk
 change 0 < ord x (ext (planeMap q)) at vq
 change 0 < ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)) at mn
 rw [zero,sub_zero] at mn
 rw [ucj] at an vq mn
 have nz (p:K[X]) (n:p ≠ 0):p.map jK ≠ 0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr n
 obtain ⟨az,ad⟩:=simpleRoot77 x _ (nz _ D.ucc) (by exact_mod_cast an)
 have bz:=(rootMultiplicity_pos (nz _ input.bn)).mp (by exact_mod_cast mn:0 < ((D.gj 1).map jK).rootMultiplicity x)
 have qz:=(rootMultiplicity_pos (nz _ input.qn)).mp (by exact_mod_cast vq:0 < (q.map jK).rootMultiplicity x)
 have dn:Ndom ≠ 0:=by
  intro z
  have d:=ucP.udu
  rw [z,natDegree_zero] at d
  exact (by decide:(0:ℕ) ≠ 2097152) d
 have nn:=(_root_.map_ne_zero ext).mpr (plane_ne dn)
 have kn:udG p q r ≠ 0:=by rw [data.det];exact pow_ne_zero _ data.root_ne
 have eq:ext (planeMap (p^2+q*r))=ext (udG p q r)*(ext (planeMap Ndom))^2:=by
  unfold udG
  rw [map_div₀,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ nn)]
  simp only [map_add,map_pow,map_mul]
 have pos:0 < ord x (ext (planeMap (p^2+q*r))):=by
  rw [eq,ord_mul x ((_root_.map_ne_zero ext).mpr kn) (pow_ne_zero _ nn),ord_pow x nn,zero]
  simpa using vk
 rw [ucj] at pos
 have cz:=bottomRoot77 jK x _ _ p q r az ad input.p2 qz (by exact_mod_cast pos)
 exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots (nz _ D.ucc)).mpr az),
  away,ad,bz,cz⟩
private theorem thinPoint77 {v:Bill77.Site} (t:Bill77.LocalRows v) :
 3*(v.a%2)+4*v.j<=3*v.a+2*v.h+2*(v.H+v.i+
  (if v.E=1/\(v.a ≠ 1\/v.h ≠ 0) then 1 else 0)+
  (if v.e=0/\v.a=1/\v.h > 0 then 1 else 0)):=by
 have:=t.h0
 have:=t.h2
 have:=t.h3
 have:=t.h4
 have:=t.h5
 have:=t.h6
 have:=t.h7
 have:=t.h12
 have:=t.h16
 have:=t.h27
 split_ifs <;> omega
private theorem thinLedger77 {x:Scalar77.Point} {S:Finset L} {v:L->Bill77.Site}
 (l:Bill77.Ledger S v x) (t : ∀ a ∈ S,Bill77.LocalRows (v a))
 (thin:(∑ a ∈ S,(if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ))<=x.x20)
 (spot:(∑ a ∈ S,(if (v a).e=0/\(v a).a=1/\(v a).h > 0 then 1 else 0:ℤ))<=x.x25) :
 Bill77.ThinBound77 x:=by
 have h:=Finset.sum_le_sum (s:=S) (fun a ha => thinPoint77 (t a ha))
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum,l.sumH,l.sumj,l.suma,l.sumz,l.sumh] at h
 have i:=l.sumi
 unfold Bill77.ThinBound77
 omega
private def marker77:BinaryIRSProfile.Index ↪ L:=
 ⟨fun i => jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
private theorem thinRoot77 {data:A.TerminalData B r} (input:NativeInputs A r)
 {x:L} {k:TerminalSiteKind} {m:ℤ} {aux:Bill77.Charges}
 (site:TerminalSiteAt D x k) (rows:TerminalPointRows k (data.pointNumbers x m))
 (thin:let v:=Bill77.siteOf k (data.pointNumbers x m) aux
  v.E=1/\(v.a ≠ 1\/v.h ≠ 0)):x ∈ (urW D).map marker77:=by
 have en:=site.site_values.1
 have ke:k=.exception:=by
  have eq:=thin.1
  cases k <;> first | rfl | exact False.elim (zero_ne_one eq)
 subst k
 cases site with
 | exception i hx ex =>
  have exc:i ∈ ujU D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩
  rw [urY] at exc
  obtain ⟨two,bad⟩:=(Finset.mem_filter.mp exc).2
  refine Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,bad,?_⟩,hx.symm⟩
  have lead:=rows.exception_leading rfl
  have mid:0<=(data.pointNumbers x m).middle:=by
   simpa only [TerminalSiteKind.lowAllowance,neg_zero] using rows.middle_lower
  have step:=thin.2
  change (data.pointNumbers x m).leading ≠ 1\/(data.pointNumbers x m).middle ≠ 0 at step
  rcases step with a | b
  ·right
   have l:2<=(data.pointNumbers x m).leading:=by omega
   change 2<=ord x (ext (planeMap (D.gj 2))) at l
   rw [hx,ucj,<- eq_rootMultiplicity_map (jK).injective] at l
   exact (FFt D _).2.trans (uAt2 _ _ D.ucc (by exact_mod_cast l)).2
  ·left
   have h:1<=(data.pointNumbers x m).middle:=by omega
   change 1<=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)) at h
   change ord x (ext (planeMap Ndom))=1 at en
   rw [en,hx,ucj,<- eq_rootMultiplicity_map (jK).injective] at h
   exact (FFt D _).1.trans (uAt2 _ _ input.bn (by omega)).2
private theorem countSites77 {S U:Finset L} {p:L->Prop} [DecidablePred p]
 (h : ∀ a,p a->a ∈ U) :
 (∑ a ∈ S,(if p a then 1 else 0:ℤ))<=(U.card:ℤ):=by
 rw [<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 exact Int.ofNat_le.mpr (Finset.card_le_card fun a t => h a (Finset.mem_filter.mp t).2)
private theorem markedSums77 {data:A.TerminalData B r} {x:Scalar77.Point}
 (input:NativeInputs A r)
 (c:Bill77.Coordinates x (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree)
 {k:L->TerminalSiteKind} {m:L->ℤ}
 (orders : ∀ a,TerminalSiteAt D a (k a)/\TerminalPointRows (k a) (data.pointNumbers a (m a)))
 (aux:L->Bill77.Charges) (S:Finset L)
 (so : ∀ a,let v:=Bill77.siteOf (k a) (data.pointNumbers a (m a)) (aux a)
  4*v.H-3*v.i+v.b<=2*v.K-(v.G-v.R)) :
 let v:=fun a => Bill77.siteOf (k a) (data.pointNumbers a (m a)) (aux a)
 (∑ a ∈ S,(if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ))<=x.x20/\
 (∑ a ∈ S,(if (v a).e=0/\(v a).a=1/\(v a).h > 0 then 1 else 0:ℤ))<=x.x25:=by
 intro v
 constructor
 ·have eq:x.x20=((urW D).map marker77).card:=by
   rw [Finset.card_map]
   exact Int.cast_injective (α:=ℚ) (by rw [c.c20,Int.cast_natCast];rfl)
  rw [eq]
  apply countSites77
  exact fun a h => thinRoot77 (aux:=aux a) input (orders a).1 (orders a).2 h
 ·have eq:x.x25=(uiU.spots D).card:=by
   exact Int.cast_injective (α:=ℚ) (by rw [c.c25,Int.cast_natCast];rfl)
  rw [eq]
  apply countSites77
  exact fun a h => outerRoot77 (aux:=aux a) input (orders a).1 (orders a).2 (so a) h.1 h.2.1 h.2.2
private theorem keepMass77 {g y:EL} {start S:Finset L}
 (cover:terminalSupport g ⊆ start) (sub:start ⊆ S) :
 (∑ a ∈ S,if 0 < ord a g then ord a y else 0)=
  ∑ a ∈ start,if 0 < ord a g then ord a y else 0:=by
 symm
 apply Finset.sum_subset sub
 intro a _ ha
 have t:=ucW g (insert a start) (cover.trans (Finset.subset_insert _ _))
 rw [Finset.sum_insert ha,ucW g start cover] at t
 exact if_neg (by omega)
theorem NativeLedger77.fourthSites77 {data:A.TerminalData B r} {J:K[X]} {f:EL}
 (bill:NativeLedger77 data 2 J) (log:LogSites77 data true 2 0 J f)
 (fn:f ≠ 0) (df:rationalDerivative f ≠ 0)
 (start:Finset L) (cover:terminalSupport (ext (planeMap (A.secondG B))) ⊆ start) :
 Bill77.FourthSites77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree
  (ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) start):=by
 refine ⟨_,rfl,?_⟩
 intro x c joint _ _
 obtain ⟨S,k,m,sub,_,orders,build⟩:=bill.charged log c 0 0 start
 let zero:Bill77.Charges:=⟨0,0,0,0,0,0,0,0,0⟩
 let aux:=fun a => logCharges77 (sitePoint77 A B 2 J f 0 0 a) zero
 let v:=fun a => Bill77.siteOf (k a) (data.pointNumbers a (m a)) (aux a)
 obtain ⟨l,d,pts⟩:=build (fun _ => zero)
 have ofr (a:L):OrderFrame77 true 2 0 (v a):=
  orderFrame77 (orders a).1 (orders a).2 bill.input log fn df 0 0 zero
 obtain ⟨thin,spot⟩:=markedSums77 bill.input c orders aux S (fun a => (ofr a).fr.st.so)
 have th:=thinLedger77 l (fun a _ => (pts a).1) thin spot
 obtain ⟨e,Jn,_,gp,_⟩:=bill.factor
 have cost:4*(∑ a ∈ S,((v a).G-(v a).G%8))<=2*(x.x18-x.x19)+x.x15-2*x.x19:=by
  have eq:(∑ a ∈ S,(v a).zc)=∑ a ∈ S,((v a).G-(v a).G%8):=
   Finset.sum_congr rfl fun a _ => zmW 2 (by decide) J Jn gp a
  rw [<- eq]
  exact l.sumcost
 have mass:(∑ a ∈ S,if (v a).G > 0 then (v a).f else 0)=x.j:=by
  rw [joint]
  exact keepMass77 (y:=ext (A.terminalY B)) cover sub
 exact ⟨th,L,S,v,l.uAE4_0 d cost mass,fun a _ => (ofr a).toQ40 (pts a).1⟩
private def exceptions77 (D:ubN):Finset L:=(ujU D).map marker77
private theorem exceptionSum77 {data:A.TerminalData B r} {x:Scalar77.Point}
 (c:Bill77.Coordinates x (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree)
 {k:L->TerminalSiteKind} {m:L->ℤ}
 (orders : ∀ a,TerminalSiteAt D a (k a)/\TerminalPointRows (k a) (data.pointNumbers a (m a)))
 (aux:L->Bill77.Charges) {S:Finset L} (cover:exceptions77 D ⊆ S) :
 (∑ a ∈ S,(Bill77.siteOf (k a) (data.pointNumbers a (m a)) (aux a)).E)=x.x7:=by
 let v:=fun a => Bill77.siteOf (k a) (data.pointNumbers a (m a)) (aux a)
 have gr {a:L} {i:BinaryIRSProfile.Index} (h:a=jK (BinaryIRSProfile.domain i)) :
  a ∈ exceptions77 D ↔ terminalExceptional D i:=by
  constructor
  ·intro t
   obtain ⟨l,hl,e⟩:=Finset.mem_map.mp t
   have ei:l=i:=marker77.injective (e.trans h)
   subst l
   exact (Finset.mem_filter.mp hl).2
  ·intro t
   exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩,h.symm⟩
 have eq (a:L):(v a).E=if a ∈ exceptions77 D then 1 else 0:=by
  have g:=(orders a).1
  dsimp only [v,Bill77.siteOf]
  generalize k a=w at g ⊢
  cases g with
  | exterior away =>
   rw [if_neg (by
    intro hit
    obtain ⟨i,_,e⟩:=Finset.mem_map.mp hit
    exact away ⟨i,e.symm⟩)]
  | high i h _ reg => rw [if_neg (mt (gr h).mp reg)]
  | exception i h u => rw [if_pos ((gr h).mpr u)]
  | three i h u | one i h u | zero i h u =>
   rw [if_neg (mt (gr h).mp (fun ex => by have:=ex.1;omega))]
 change (∑ a ∈ S,(v a).E)=x.x7
 simp only [eq]
 rw [<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (· ∈ exceptions77 D)=exceptions77 D:=
  Finset.ext fun i => by simp only [Finset.mem_filter];exact ⟨And.right,fun t => ⟨cover t,t⟩⟩
 rw [sub,exceptions77,Finset.card_map,urY]
 symm
 exact Int.cast_injective (α:=ℚ) (by rw [c.c7,Int.cast_natCast];rfl)
private theorem exceptionOrders77 {data:A.TerminalData B r} {a:L} {k:TerminalSiteKind}
 {m:ℤ} (rows:TerminalPointRows k (data.pointNumbers a m)) (aux:Bill77.Charges) :
 let v:=Bill77.siteOf k (data.pointNumbers a m) aux
 (v.E=1->v.a>=1)/\(v.G > 0/\v.f=1/\v.a > 0/\v.i=0/\v.H=0->v.E=1):=by
 intro v
 constructor
 ·intro h
  exact rows.exception_leading (by cases k <;> first | rfl | exact False.elim (zero_ne_one h))
 ·rintro ⟨g,f,a,i,h⟩
  have node:k.isNode=1:=by
   by_contra hn
   have e:k.isNode=0:=by cases k <;> first | rfl | exact False.elim (hn rfl)
   exact zero_ne_one ((rows.exteriorY1 e g).symm.trans f)
  have z:=(Bill77.localRows rows aux).h27
  have he:v.E ≠ 0:=fun t => (ne_of_gt a) (z ⟨node,i,h,t⟩)
  cases k <;> first | rfl | exact False.elim (he rfl)
theorem NativeLedger77.risingSites77 {data:A.TerminalData B r} {j:ℕ} {J:K[X]} {f M:EL}
 (bill:NativeLedger77 data j J) (log:LogSites77 data true j 0 J f)
 (level:5<=j) (fn:f ≠ 0) (df:rationalDerivative f ≠ 0)
 (tw : ∀ a:L,(ord a (ext (A.terminalY B))+ord a f)%4 ≤ 1)
 (mn:M ≠ 0) (dn:rationalDerivative M ≠ 0)
 (mo : ∀ a:L,ord a M=ord a (ext (A.terminalY B))+ord a f)
 (power : ∀ a:L,(2:ℤ)^(j-1) ∣ ord a (rationalDerivative M)) :
 Bill77.RisingSites77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree:=by
 intro x c _
 obtain ⟨S,k,m,cover,_,orders,build⟩:=bill.charged log c 0 0
  ((terminalSupport (rationalDerivative M) ∪ terminalSupport M) ∪ exceptions77 D)
 let aux:=fun a:L => (⟨0,0,2^j,0,0,0,0,ord a (rationalDerivative M)-ord a M,0⟩ : Bill77.Charges)
 let v:=fun a => Bill77.siteOf (k a) (data.pointNumbers a (m a))
  (logCharges77 (sitePoint77 A B j J f 0 0 a) (aux a))
 obtain ⟨l,d,pts⟩:=build aux
 have y:(∑ a ∈ S,(v a).y0)<=0:=u3X.sum_first mn dn S
  (Finset.subset_union_left.trans (Finset.subset_union_left.trans cover))
  (Finset.subset_union_right.trans (Finset.subset_union_left.trans cover))
 let ca:=fun a => logCharges77 (sitePoint77 A B j J f 0 0 a) (aux a)
 have count:=exceptionSum77 c orders ca (Finset.subset_union_right.trans cover)
 have frames (a:L):Bill77.RiseFrame (v a):=by
  have ofr:=orderFrame77 (orders a).1 (orders a).2 bill.input log fn df 0 0 (aux a)
  exact ofr.toRiseFrame (pts a).1 (tw a)
 have rt (a:L):Bill77.Rise77 j (v a):=by
  have ofr:=orderFrame77 (orders a).1 (orders a).2 bill.input log fn df 0 0 (aux a)
  have cost:(v a).zc=(v a).G-(v a).G%(2*(v a).ht):=by
   obtain ⟨e,Jn,_,gp,_⟩:=bill.factor
   change uf0 j J a=ord a (ext (planeMap (A.secondG B))) -
    ord a (ext (planeMap (A.secondG B)))%(2*(2:ℤ)^j)
   rw [gp]
   exact costResidue77 Jn a
  exact Bill77.riseOfOrders77 a M mn dn j (v a) level rfl (pts a).1.h9 ofr.fr.gd
   ofr.fr.zd cost (mo a) rfl (power a)
 refine ⟨l.cutRise77 d y count ?_,L,S,v,j,l.uACp_0 d y,l.uACp_1 d y,fun a _ => frames a,fun a _ => rt a⟩
 intro a _
 have ofr:=orderFrame77 (orders a).1 (orders a).2 bill.input log fn df 0 0 (aux a)
 exact Bill77.CutRise77.make (pts a).1 ofr.fr ofr.md (pts a).2.2.2.2
  (exceptionOrders77 (orders a).2 (ca a)).2 (frames a) (rt a)
private theorem OrderFrame77.toThirdFrame {s:Bill77.Site}
 (ofr:OrderFrame77 true 3 1 s) (loc:Bill77.LocalRows s)
 (h90:((s.E=1)->(s.a>=1))) (h96:(((2*(s.G-s.R))<=((s.j+2*s.C)+2*s.i))\/(((s.G-s.R)+s.f)<=(((s.j+2*s.C)+s.G)+s.i)))) :
 Bill77.ThirdFrame s:=by
 obtain ⟨fr,md,pl,h61,h62,h28,h31,h63,h49,h50⟩:=ofr
 constructor
 ·exact loc.h0
 ·exact loc.h1
 ·exact loc.h2
 ·exact loc.h3
 ·exact loc.h4
 ·exact loc.h5
 ·exact loc.h6
 ·exact loc.h7
 ·exact loc.h8
 ·exact loc.h9
 ·exact loc.h10
 ·exact loc.h11
 ·exact loc.h12
 ·exact loc.h13
 ·exact loc.h14
 ·exact loc.h15
 ·exact loc.h16
 ·exact loc.h17
 ·exact loc.h18
 ·exact loc.h19
 ·exact loc.h20
 ·exact loc.h21
 ·exact loc.h22
 ·exact loc.h23
 ·exact loc.h24
 ·exact loc.h25
 ·exact loc.h26
 ·exact loc.h27
 ·exact h28
 ·exact loc.h29
 ·exact loc.h30
 ·exact h31
 ·exact loc.h32
 ·exact loc.h33
 ·exact loc.h34
 ·exact loc.h35
 ·exact loc.h36
 ·exact loc.h37
 ·exact loc.h38
 ·exact loc.h39
 ·exact fr.st.so
 ·exact fr.st.rn
 ·exact fr.lo
 ·exact md.shift
 ·exact fun ⟨a,b,c⟩ => md.small a b c
 ·exact h49
 ·exact h50
 ·exact by intro h;have:=pl.tight h;omega
 ·exact h61
 ·exact h62
 ·exact h63
 ·exact loc.h64
 ·exact loc.h65
 ·exact by have:=loc.h18;have:=loc.h20;omega
 ·exact fr.st.bi
 ·exact h90
 ·exact md.large
 ·exact h96
 ·exact Int.emod_eq_zero_of_dvd (by simpa using fr.gd)
 ·exact Int.emod_eq_zero_of_dvd (by simpa using fr.zd)
 ·exact by simpa only [pow_one] using fr.ord
 ·exact by simpa only [pow_one,cond_true,<- mul_assoc,show (2:ℤ)*2=4 by decide] using fr.cases
private theorem OrderFrame77.toFlatFrame {s:Bill77.Site}
 (ofr:OrderFrame77 true 3 1 s) (loc:Bill77.LocalRows s)
 (h90:((s.E=1)->(s.a>=1))) (h121:(((s.G > 0)/\(s.f=1)/\(s.a > 0)/\(s.i=0)/\(s.H=0))->(s.E=1))) :
 Bill77.FlatFrame s:=by
 obtain ⟨fr,md,pl,h61,h62,h28,h31,h63,h49,h50⟩:=ofr
 constructor
 ·exact loc.h0
 ·exact loc.h1
 ·exact loc.h2
 ·exact loc.h3
 ·exact loc.h4
 ·exact loc.h5
 ·exact loc.h6
 ·exact loc.h7
 ·exact loc.h8
 ·exact loc.h9
 ·exact loc.h10
 ·exact loc.h11
 ·exact loc.h12
 ·exact loc.h13
 ·exact loc.h14
 ·exact loc.h15
 ·exact loc.h16
 ·exact loc.h17
 ·exact loc.h18
 ·exact loc.h19
 ·exact loc.h20
 ·exact loc.h21
 ·exact loc.h22
 ·exact loc.h23
 ·exact loc.h24
 ·exact loc.h25
 ·exact loc.h26
 ·exact loc.h27
 ·exact h28
 ·exact loc.h29
 ·exact loc.h30
 ·exact h31
 ·exact loc.h32
 ·exact loc.h33
 ·exact loc.h34
 ·exact loc.h35
 ·exact loc.h36
 ·exact loc.h37
 ·exact loc.h38
 ·exact loc.h39
 ·exact fr.st.so
 ·exact fr.st.rn
 ·exact fr.lo
 ·exact md.shift
 ·exact fun ⟨a,b,c⟩ => md.small a b c
 ·exact h49
 ·exact h50
 ·exact by intro h;have:=pl.tight h;omega
 ·exact h61
 ·exact h62
 ·exact h63
 ·exact loc.h64
 ·exact loc.h65
 ·exact fr.st.bi
 ·exact h90
 ·exact Int.emod_eq_zero_of_dvd (by simpa using fr.gd)
 ·exact Int.emod_eq_zero_of_dvd (by simpa using fr.zd)
 ·exact by simpa only [pow_one] using fr.ord
 ·exact by simpa only [pow_one,cond_true,<- mul_assoc,show (2:ℤ)*2=4 by decide] using fr.cases
 ·exact h121
private theorem degreeTriple77 (a b c:K[X]) (e:a+b=c) :
 a.natDegree<=max b.natDegree c.natDegree/\
 b.natDegree<=max a.natDegree c.natDegree/\
 c.natDegree<=max a.natDegree b.natDegree:=by
 have x:=natDegree_add_le b c
 have y:=natDegree_add_le a c
 have z:=natDegree_add_le a b
 rw [<- e,add_left_comm,CharTwo.add_self_eq_zero,add_zero] at x
 rw [<- e,<- add_assoc,CharTwo.add_self_eq_zero,zero_add] at y
 rw [e] at z
 rw [e] at x y
 exact ⟨x,y,z⟩
private theorem combineDegrees77 {x:Scalar77.Point}
 (a h y d b f c:ℕ) (j w t o:ℤ)
 (dj : ↑(a+h)-(2097152:ℤ)=2*j + ↑y)
 (dw:j=2*w + ↑f) (do' : o=w+2*↑b) (dt:t=w+2*↑c)
 (deg:4*b+y<=max (f+4*d) (4*c)/\f+4*d<=max (4*b+y) (4*c)/\
  4*c<=max (4*b+y) (f+4*d))
 (a8:x.x8=↑a) (a9:x.x9=↑h-2097152) (a15:x.x15=j)
 (a16:x.x16=↑d) (a17:x.x17=t) (a18:x.x18=o) :
 Bill77.PlaneOrder77 x:=by
 unfold Bill77.PlaneOrder77
 omega
private theorem planeOrder77 (data:A.TerminalData B r) (input:NativeInputs A r)
 {x:Scalar77.Point}
 (c:Bill77.Coordinates x (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree) :
 Bill77.PlaneOrder77 x:=by
 have h:B.den^4*A.Y+alphaY (C A.eta) B.num B.den*A.layer.den^4=(A.cross B)^4:=by
  unfold NativeAlphaData.Y NativeAlphaData.cross alphaY
  rw [show ∀ x y:K[X],(x+y)^4=x^4+y^4 from fun x y => add_pow_char_pow x y 2 2]
  linear_combination CharTwo.two_eq_zero (R:=K[X])*B.den^4*A.layer.den^4*(Polynomial.X+(C A.eta)^2*Polynomial.X^2)
 have yn:A.Y ≠ 0:=(uic A.layer.coprime).ne_zero
 have fn:alphaY (C A.eta) B.num B.den ≠ 0:=(uic B.coprime).ne_zero
 have d:=degreeTriple77 _ _ _ h
 rw [natDegree_mul (pow_ne_zero _ B.den_ne) yn,natDegree_mul fn (pow_ne_zero _ A.layer.den_ne),
  natDegree_pow,natDegree_pow,natDegree_pow] at d
 have nn:Ndom ≠ 0:=by
  intro z
  have e:=ucP.udu
  rw [z,natDegree_zero] at e
  exact (by decide:(0:ℕ) ≠ 2097152) e
 have ya:=congrArg spatialDegree A.layer.factor
 change spatialDegree (udN D)=spatialDegree (A.layer.next^2*planeMap A.Y) at ya
 unfold udN at ya
 rw [ufz (plane_ne (mul_ne_zero D.ucc input.bn)) (plane_ne nn),uc8 (pow_ne_zero 2 A.layer.next_ne) (plane_ne yn),
  udA A.layer.next_ne,spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  natDegree_mul D.ucc input.bn,ucP.udu] at ya
 have fb:=congrArg spatialDegree B.factor
 rw [uc8 (pow_ne_zero 2 B.next_ne) (plane_ne fn),udA B.next_ne,spatialDegree_algebraMap] at fb
 have db:=congrArg spatialDegree B.odd_eq
 rw [uc8 B.next_ne (pow_ne_zero 2 (plane_ne B.den_ne)),udA (plane_ne B.den_ne),spatialDegree_algebraMap] at db
 have cp:=congrArg spatialDegree (A.cross_eq B)
 rw [uc8 B.next_ne (pow_ne_zero 2 (plane_ne data.cross_ne)),udA (plane_ne data.cross_ne),spatialDegree_algebraMap] at cp
 have a8:=c.c8
 have a9:=c.c9
 have a15:=c.c15
 have a16:=c.c16
 have a17:=c.c17
 have a18:=c.c18
 simp only [terminalCoordinates] at a8 a9 a15 a16 a17 a18
 norm_num only [Nat.cast_ofNat] at ya fb db cp
 exact combineDegrees77 (D.gj 2).natDegree (D.gj 1).natDegree A.Y.natDegree A.layer.den.natDegree
  B.den.natDegree (alphaY (C A.eta) B.num B.den).natDegree (A.cross B).natDegree
  (spatialDegree A.layer.next) (spatialDegree B.next) (spatialDegree A.P)
  (spatialDegree (rationalOdd A.layer.next)) ya fb db cp d
  (Int.cast_injective a8) (Int.cast_injective a9) (Int.cast_injective a15)
  (Int.cast_injective a16) (Int.cast_injective a17) (Int.cast_injective a18)
private theorem spillArith77 {i r w g e q t m f c j b:ℤ}
 (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i<=b)
 (h5:2*w-r<=max 0 (2*m-q)+2*i)
 (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2<=j+2*c)
 (hq:0<=q) (he:0<=e) (he1:e<=1) :
 2*w<=r+2*i\/w+e<=r+g+i:=by
 by_cases hs:2*w<=r+2*i
 ·exact Or.inl hs
 right
 have hm:1<=m:=by omega
 have hp:(max 0 (q-(m+1)/2-b-i)+1)/2<=q/2:=by omega
 omega
private theorem spill77 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (p:TerminalPointRows kind n) :
 let i:=kind.lowAllowance
 let g:=n.secondNumerator
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=g-n.firstDirection
 2*w<=r+2*i\/w+n.finalSource<=r+g+i:=by
 intro i g r w
 have sr:r=n.firstCoefficient+2*n.crossPolynomial:=by
  have h:=p.second_factor
  have z:=p.D_eq
  unfold r
  omega
 have pair:2*n.shiftedRoot=r+n.wronskianOrder-2*w:=by
  have u:=p.w_eq
  have v:=p.phi_eq
  have q:=p.wronskian
  unfold w g;omega
 have pm:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
  have a:=p.polar_eq
  unfold w g;omega
 have nq:0<=n.wronskianOrder:=by
  have u:=p.effective_pole_nonneg
  have v:=p.effective_pole_cap
  omega
 have shift:2*w-r<=max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.lowAllowance:=by
  have h:=p.shift_cap
  have l:=p.loss
  have v:=p.phi_eq
  unfold w g
  omega
 have cost:=p.middle_plane
 unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at cost
 rw [p.umD] at cost
 have fee:n.firstNumerator-kind.lowAllowance-(n.secondNumerator-w)-
  (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-kind.lowAllowance)+1)/2<=n.secondCoefficient+2*n.crossPolynomial:=by
  have eq:n.secondNumerator-w=n.firstDirection:=by unfold w g;omega
  rwa [eq]
 have src:=p.second_source_simple
 exact spillArith77 p.second_factor p.wronskian sr p.middle_lower shift fee nq (by omega) (by omega)
theorem NativeLedger77.thirdSites77 {data:A.TerminalData B r} {J:K[X]} {f:EL}
 (bill:NativeLedger77 data 3 J) (log:LogSites77 data true 3 1 J f)
 (fn:f ≠ 0) (df:rationalDerivative f ≠ 0) (M:EL)
 (nz : ∀ a:L,Bill77.Nonzero77 (ord a (ext (planeMap (A.secondG B))))
  (ord a (ext (planeMap B.den))) (ord a f) (ord a (f+1)) (ord a (rationalDerivative f/f))
  (ord a M - |ord a f|))
 (bound : ∀ S:Finset L,terminalSupport M ⊆ S->terminalSupport f ⊆ S->
  (32:ℚ)*((∑ a ∈ S,(ord a M - |ord a f|):ℤ):ℚ)<=
   2*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r))
 (start:Finset L) (cover:terminalSupport (ext (planeMap (A.secondG B))) ⊆ start) :
 Bill77.ThirdSites77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree
  (ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) start):=by
 refine ⟨_,rfl,?_,?_⟩
 ·apply Finset.sum_nonneg
  intro a _
  split
  ·rw [ucj]
   positivity
  ·exact le_rfl
 intro x c joint _
 obtain ⟨S,k,m,sub,_,orders,build⟩:=bill.charged log c 0 0
  ((start ∪ exceptions77 D) ∪ (terminalSupport M ∪ terminalSupport f))
 let charge:L->Bill77.Charges:=fun a => ⟨0,0,ord a M - |ord a f|,0,0,0,0,0,0⟩
 let aux:=fun a => logCharges77 (sitePoint77 A B 3 J f 0 0 a) (charge a)
 let v:=fun a => Bill77.siteOf (k a) (data.pointNumbers a (m a)) (aux a)
 obtain ⟨l,d,pts⟩:=build charge
 have ofr (a:L):OrderFrame77 true 3 1 (v a):=
  orderFrame77 (orders a).1 (orders a).2 bill.input log fn df 0 0 (charge a)
 obtain ⟨thin,spot⟩:=markedSums77 bill.input c orders aux S (fun a => (ofr a).fr.st.so)
 have th:=thinLedger77 l (fun a _ => (pts a).1) thin spot
 have count:=exceptionSum77 c orders aux
  (Finset.subset_union_right.trans (Finset.subset_union_left.trans sub))
 obtain ⟨e,Jn,_,gp,_⟩:=bill.factor
 have cost:4*(∑ a ∈ S,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19:=by
  have eq:(∑ a ∈ S,(v a).zc)=∑ a ∈ S,((v a).G-(v a).G%16):=
   Finset.sum_congr rfl fun a _ => zmW 3 (by decide) J Jn gp a
  rw [<- eq]
  exact l.sumcost
 have mass:(∑ a ∈ S,if (v a).G > 0 then (v a).f else 0)=x.j8:=by
  rw [joint]
  exact keepMass77 (y:=ext (A.terminalY B)) cover
   (Finset.subset_union_left.trans (Finset.subset_union_left.trans sub))
 have ht:32*(∑ a ∈ S,(v a).ht)<=2*(x.x18-x.x19)+x.x15-2*x.x19:=by
  have h:=bound S (Finset.subset_union_left.trans (Finset.subset_union_right.trans sub))
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans sub))
  rw [yDegree,<- add_sub_assoc,<- c.c15,<- c.c18,<- c.c19] at h
  apply (Int.cast_le (R:=ℚ)).mp
  change ((32 * ∑ a ∈ S,(ord a M - |ord a f|):ℤ):ℚ)<=_
  push_cast at h ⊢
  exact h
 refine ⟨th,fun _ => planeOrder77 data bill.input c,L,S,v,
  l.u3lo63_0 count cost mass ht spot d thin,l.u3lo63_1 count cost mass ht spot d thin,?_,fun a _ => nz a⟩
 intro a _
 have row:=(orders a).2
 apply (ofr a).toThirdFrame (pts a).1 (exceptionOrders77 row (aux a)).1
 have g:=spill77 row
 have rr:2*(data.pointNumbers a (m a)).terminalDenominator+(data.pointNumbers a (m a)).finalSource=
  (data.pointNumbers a (m a)).firstCoefficient+2*(data.pointNumbers a (m a)).crossPolynomial:=by
  rw [row.D_eq,row.second_factor]
  ring
 dsimp only at g
 rw [rr] at g
 exact g
theorem NativeLedger77.flatSites77 {data:A.TerminalData B r} {J:K[X]} {f:EL}
 (bill:NativeLedger77 data 3 J) (log:LogSites77 data true 3 1 J f)
 (fn:f ≠ 0) (df:rationalDerivative f ≠ 0)
 (van : ∀ a:L,Bill77.Vanishing77 (ord a (ext (planeMap (A.secondG B))))
  (ord a (ext (planeMap B.den))) (ord a f) (ord a (f+1)) (ord a (rationalDerivative f/f))) :
 Bill77.FlatSites77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree:=by
 intro x c _
 obtain ⟨S,k,m,sub,_,orders,build⟩:=bill.charged log c 0 0 (exceptions77 D)
 let zero:Bill77.Charges:=⟨0,0,0,0,0,0,0,0,0⟩
 let aux:=fun a => logCharges77 (sitePoint77 A B 3 J f 0 0 a) zero
 let v:=fun a => Bill77.siteOf (k a) (data.pointNumbers a (m a)) (aux a)
 obtain ⟨l,d,pts⟩:=build (fun _ => zero)
 have ofr (a:L):OrderFrame77 true 3 1 (v a):=
  orderFrame77 (orders a).1 (orders a).2 bill.input log fn df 0 0 zero
 obtain ⟨thin,_⟩:=markedSums77 bill.input c orders aux S (fun a => (ofr a).fr.st.so)
 have count:=exceptionSum77 c orders aux sub
 obtain ⟨e,Jn,_,gp,_⟩:=bill.factor
 have cost:4*(∑ a ∈ S,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19:=by
  have eq:(∑ a ∈ S,(v a).zc)=∑ a ∈ S,((v a).G-(v a).G%16):=
   Finset.sum_congr rfl fun a _ => zmW 3 (by decide) J Jn gp a
  rw [<- eq]
  exact l.sumcost
 refine ⟨L,S,v,l.uAQF_0 count d cost thin,l.uAQF_1 count d cost thin,?_,
  fun a _ => van a,fun a _ => (pts a).2.2.2.2⟩
 intro a _
 have ep:=exceptionOrders77 (orders a).2 (aux a)
 exact (ofr a).toFlatFrame (pts a).1 ep.1 ep.2
private theorem OrderFrame77.toTax77 {s:Bill77.Site} {j:ℕ}
 (ofr:OrderFrame77 true j 0 s) (loc:Bill77.LocalRows s)
 (tw:(s.f+s.u)%4<=1)
 (h71:((s.G=0)->(((((s.f+s.u)-s.bb)>=0)->((-((s.f+s.u)-s.bb))<=s.y0))/\((((s.f+s.u)-s.bb) < 0)->((((s.f+s.u)-s.bb)-2)<=s.y0)))))
 (h72:(s.y0>=((-s.ht4)-((s.f+s.u)%2))))
 (h73:(((s.u=0)/\(s.n > 0))->(s.y0>=((s.n-s.ht4)-((s.n+s.f)%2)))))
 (h90:((s.E=1)->(s.a>=1)))
 (h96:(((2*(s.G-s.R))<=((s.j+2*s.C)+2*s.i))\/(((s.G-s.R)+s.f)<=(((s.j+2*s.C)+s.G)+s.i))))
 : Bill77.AQKFrame s/\Bill77.AQKSecond s:=by
 obtain ⟨fr,md,pl,h61,h62,h28,h31,h63,h49,h50⟩:=ofr
 constructor
 ·constructor
  ·exact loc.h0
  ·exact loc.h1
  ·exact loc.h2
  ·exact loc.h3
  ·exact loc.h4
  ·exact loc.h5
  ·exact loc.h6
  ·exact loc.h7
  ·exact loc.h8
  ·exact loc.h10
  ·exact loc.h12
  ·exact loc.h13
  ·exact loc.h14
  ·exact loc.h15
  ·exact loc.h16
  ·exact loc.h17
  ·exact loc.h18
  ·exact loc.h19
  ·exact loc.h20
  ·exact loc.h21
  ·exact loc.h22
  ·exact loc.h23
  ·exact loc.h24
  ·exact loc.h25
  ·exact loc.h26
  ·exact loc.h27
  ·exact h28
  ·exact loc.h29
  ·exact loc.h30
  ·exact h31
  ·exact loc.h32
  ·exact loc.h33
  ·exact loc.h34
  ·exact loc.h35
  ·exact loc.h36
  ·exact loc.h37
  ·exact loc.h38
  ·exact loc.h39
  ·exact fr.st.so
  ·exact fr.st.rn
  ·exact by simpa only [pow_zero] using fr.ord
  ·exact fr.lo
  ·exact by simpa only [pow_zero,one_mul,cond_true] using fr.cases
  ·exact h49
  ·exact h50
  ·exact tw
  ·exact by intro h;have:=pl.tight h;omega
  ·exact h61
  ·exact h62
  ·exact h63
  ·exact loc.h64
  ·exact loc.h65
  ·exact h71
  ·exact h72
  ·exact h73
  ·exact by have:=loc.h18;have:=loc.h20;omega
  ·exact fr.st.bi
  ·exact h90
  ·exact md.large
  ·exact h96
 ·constructor
  ·exact loc.h0
  ·exact loc.h1
  ·exact loc.h2
  ·exact loc.h3
  ·exact loc.h4
  ·exact loc.h5
  ·exact loc.h6
  ·exact loc.h7
  ·exact loc.h8
  ·exact loc.h10
  ·exact loc.h12
  ·exact loc.h13
  ·exact loc.h14
  ·exact loc.h15
  ·exact loc.h16
  ·exact loc.h17
  ·exact loc.h18
  ·exact loc.h19
  ·exact loc.h20
  ·exact loc.h21
  ·exact loc.h24
  ·exact loc.h25
  ·exact loc.h26
  ·exact h28
  ·exact loc.h29
  ·exact loc.h30
  ·exact loc.h33
  ·exact loc.h34
  ·exact loc.h35
  ·exact loc.h36
  ·exact fr.st.so
  ·exact fr.st.rn
  ·exact by simpa only [pow_zero] using fr.ord
  ·exact fr.lo
  ·exact by simpa only [pow_zero,one_mul,cond_true] using fr.cases
  ·exact md.shift
  ·exact fun ⟨a,b,c⟩ => md.small a b c
  ·exact h49
  ·exact h50
  ·exact by intro h;have:=pl.tight h;omega
  ·exact h61
  ·exact h63
  ·exact loc.h64
  ·exact loc.h65
  ·exact h71
  ·exact h72
  ·exact h73
open ucw in
theorem NativeLedger77.highDegree77 {data:A.TerminalData B r} {j:ℕ} {J:K[X]}
 (bill:NativeLedger77 data j J) {x:Scalar77.Point}
 (c:Bill77.Coordinates x (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree)
 (level:512<=(2:ℤ)^j) :
 x.x15-2*x.x19<=2*(x.x18-x.x19)+2048\/
 x.x15-2*x.x19<=63488\/65536<=x.x15-2*x.x19:=by
 obtain ⟨e,Jn,en,gPow,dPow,_⟩:=bill.factor
 have hj:9<=j:=by
  by_contra ht
  have hu:(2:ℤ)^j<=2^8:=pow_le_pow_right₀ (by decide) (by omega)
  omega
 let G:=J^(2^(j-9))
 let C₁:=e^(2^(j-9))
 have gn:G ≠ 0:=pow_ne_zero _ Jn
 have cn:C₁ ≠ 0:=pow_ne_zero _ en
 have gp:A.secondG B=G^(2^9):=by
  unfold G
  rw [<- pow_mul,<- pow_add,Nat.sub_add_cancel hj,gPow]
 have dp:B.den=C₁^(2^9):=by
  unfold C₁
  rw [<- pow_mul,<- pow_add,Nat.sub_add_cancel hj,dPow]
 have num:2^9*G.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bill.input.bn bill.input.width).2
  rw [gp,natDegree_pow] at d
  exact d
 obtain ⟨S,a,fr,dy,dz,_⟩:=ucG.prepare A B 9 G C₁ gn cn gp dp num ∅ low9 high9 1024
  (by decide) (udv (algebraMap BF64 K) low9 10 u4E.1 u4E.2) split9
 have top:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=fr.top
 have yd:(S.U.natDegree:ℤ)=x.x15-2*x.x19:=by
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [dy,umx (A:=A) (B:=B) (r:=r),c.c15,c.c19]
  rfl
 have bd:2*(B.den.natDegree:ℤ)=x.x18-x.x19:=by
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [c.c18,c.c19]
  linear_combination 2*uqq (A:=A) (B:=B) (r:=r)
 clear * - top yd bd dz
 omega
/-- At odd order the derivative loses exactly one. The power in the
tax factorization therefore fixes the residue of that order. -/
private theorem oddTaxOrder77 {M R₁ : EL} (mn:M ≠ 0) (dr:rationalDerivative R₁ ≠ 0)
 {l j:ℕ} (form:rationalDerivative M=R₁^(2^l)) (hh:4*(2:ℤ)^l=2^j)
 (high:512<=(2:ℤ)^j) (a:L) :
 ord a M % 2=0\/(ord a M-1)%128=0:=by
 by_cases even:ord a M % 2=0
 ·exact .inl even
 right
 have eq:=(uq2 a mn (by omega)).2
 rw [form,ord_pow a (u3X.nz dr),Nat.cast_pow,Nat.cast_ofNat] at eq
 have h7:7<=l:=by
  by_contra ht
  have hu:(2:ℤ)^l<=2^6:=pow_le_pow_right₀ (by decide) (by omega)
  omega
 apply Int.emod_eq_zero_of_dvd
 rw [<- eq]
 exact dvd_mul_of_dvd_left (show (2:ℤ)^7 ∣ 2^l from pow_dvd_pow _ h7) _
theorem NativeLedger77.taxSites77 {data:A.TerminalData B r} {j:ℕ} {J:K[X]} {f M:EL}
 (bill:NativeLedger77 data j J) (log:LogSites77 data true j 0 J f)
 (level:6<=j) (fn:f ≠ 0) (df:rationalDerivative f ≠ 0)
 (tw : ∀ a:L,(ord a (ext (A.terminalY B))+ord a f)%4 ≤ 1)
 (mn:M ≠ 0) (dn:rationalDerivative M ≠ 0)
 (mo : ∀ a:L,ord a M=ord a (ext (A.terminalY B))+ord a f)
 {R₁ : EL} (dr:rationalDerivative R₁ ≠ 0) (l:ℕ)
 (form:rationalDerivative M=R₁^(2^l)) (hh:4*(2:ℤ)^l=2^j)
 (zy : ∀ a:L,ord a (ext (planeMap (A.secondG B)))=0->
  let u:=ord a (ext (A.terminalY B))+ord a f-ord a (ext (planeMap B.den))
  let tax:=(2:ℤ)^l*ord a (rationalDerivative R₁)-ord a M
  (0<=u->-u<=tax)/\(u < 0->u-2<=tax))
 (yl : ∀ a:L,-(2:ℤ)^l-(ord a (ext (A.terminalY B))+ord a f)%2 ≤
  (2:ℤ)^l*ord a (rationalDerivative R₁)-ord a M)
 (ny : ∀ a:L,ord a f=0->0 < ord a (f+1)->
  ord a (f+1)-(2:ℤ)^l-(ord a (f+1)+ord a (ext (A.terminalY B)))%2<=
  (2:ℤ)^l*ord a (rationalDerivative R₁)-ord a M) :
 Bill77.TaxSites77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree:=by
 intro x c _
 obtain ⟨S,k,m,cover,_,orders,build⟩:=bill.charged log c 0 0
  ((terminalSupport (rationalDerivative R₁) ∪ terminalSupport M) ∪
   (terminalSupport (ext (planeMap B.den)) ∪ exceptions77 D))
 let aux:=fun a:L => (⟨0,0,2^j,2^l,0,0,0,(2:ℤ)^l*ord a (rationalDerivative R₁)-ord a M,0⟩ : Bill77.Charges)
 let ca:=fun a => logCharges77 (sitePoint77 A B j J f 0 0 a) (aux a)
 let v:=fun a => Bill77.siteOf (k a) (data.pointNumbers a (m a)) (ca a)
 obtain ⟨tot,d,pts⟩:=build aux
 have y:(∑ a ∈ S,(v a).y0)<=0:=u3X.sum_power mn dn dr l form S
  (Finset.subset_union_left.trans (Finset.subset_union_left.trans cover))
  (Finset.subset_union_right.trans (Finset.subset_union_left.trans cover))
 have bb:2*(∑ a ∈ S,(v a).bb)=x.x18-x.x19:=by
  have h:=uqq (A:=A) (B:=B) (r:=r)
  have hS:terminalSupport (ext (planeMap B.den)) ⊆ S:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans cover)
  change 2*(∑ a ∈ S,ord a (ext (planeMap B.den)))=_
  rw [ucW _ S hS,uec _ _ (plane_ne B.den_ne),spatialDegree_algebraMap]
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [c.c18,c.c19]
  linear_combination 2*h
 have ofr (a:L):OrderFrame77 true j 0 (v a):=
  orderFrame77 (orders a).1 (orders a).2 bill.input log fn df 0 0 (aux a)
 obtain ⟨thin,spot⟩:=markedSums77 bill.input c orders ca S (fun a => (ofr a).fr.st.so)
 have count:=exceptionSum77 c orders ca (Finset.subset_union_right.trans (Finset.subset_union_right.trans cover))
 have frames (a:L):Bill77.AQKFrame (v a)/\Bill77.AQKSecond (v a):=by
  have row:=(orders a).2
  refine (ofr a).toTax77 (pts a).1 (tw a) (zy a) (yl a) (fun h => ny a h.1 h.2)
   (exceptionOrders77 row (ca a)).1 ?_
  have g:=spill77 row
  have rr:2*(data.pointNumbers a (m a)).terminalDenominator+(data.pointNumbers a (m a)).finalSource=
   (data.pointNumbers a (m a)).firstCoefficient+2*(data.pointNumbers a (m a)).crossPolynomial:=by
   rw [row.D_eq,row.second_factor]
   ring
  dsimp only at g
  rw [rr] at g
  exact g
 have tax (a:L):Bill77.Tax77 j (v a):=by
  refine ⟨level,rfl,(pts a).1.h9,(pts a).1.h11,?_⟩
  have cost:(v a).zc=(v a).G-(v a).G%(2*(v a).ht):=by
   obtain ⟨e,Jn,_,gp,_⟩:=bill.factor
   change uf0 j J a=ord a (ext (planeMap (A.secondG B))) -
    ord a (ext (planeMap (A.secondG B)))%(2*(2:ℤ)^j)
   rw [gp]
   exact costResidue77 Jn a
  refine heightOfOrders77 a R₁ dr level rfl hh.symm (ofr a).fr.gd (ofr a).fr.zd ?_ cost
  change ord a (ext (A.terminalY B))+ord a f+
   ((2:ℤ)^l*ord a (rationalDerivative R₁)-ord a M)=(2:ℤ)^l*ord a (rationalDerivative R₁)
  rw [<- mo]
  ring
 refine ⟨L,S,v,j,level,?_,?_,?_,fun a _ => (frames a).1,
  fun a _ => (frames a).2,fun a _ => (pts a).2.2.2.2,fun a _ => tax a,
  fun _ => tot.uAQK_0_h64 d y bb,fun _ => tot.uAQK_0_h128 d y bb spot thin,
  fun _ => tot.uAQK_0_h256 d y count,fun _ => tot.uAQK_0_h512 d y,tot.uAQK_1 d y⟩
 ·intro h
  refine tot.cutTax6477 d y count ?_
  intro a _
  exact Bill77.CutTax6477.make (pts a).1 (ofr a).fr (ofr a).md (pts a).2.2.2.2
   (exceptionOrders77 (orders a).2 (ca a)).2 (frames a).1 (frames a).2 (tax a) h
 ·intro h
  refine tot.cutTax25677 d y ?_
  intro a _
  exact Bill77.CutTax25677.make (pts a).1 (ofr a).fr (ofr a).md (pts a).2.2.2.2
   (frames a).1 (frames a).2 (tax a) h
 ·intro high
  rcases bill.highDegree77 c high with thinDegree | lowDegree | largeDegree
  ·exact .inl thinDegree
  ·refine .inr (.inl ⟨lowDegree,tot.cutTax512Lo77 d y ?_⟩)
   intro a _
   refine Bill77.CutTax512Lo77.make (pts a).1 (frames a).1 (frames a).2 (pts a).2.2.2.2 (tax a) high ?_
   change (ord a (ext (A.terminalY B))+ord a f)%2=0\/
    (ord a (ext (A.terminalY B))+ord a f-1)%128=0
   rw [<- mo]
   exact oddTaxOrder77 mn dr form hh high a
  ·refine .inr (.inr ⟨largeDegree,?_⟩)
   by_cases he:(2:ℤ)^j=512
   ·refine .inl (tot.cutTax512Hi77 d y ?_)
    intro a _
    exact Bill77.CutTax512Hi77.make (pts a).1 (frames a).1 (frames a).2 (pts a).2.2.2.2 (tax a) high he
   ·have ge:1024<=(2:ℤ)^j:=by
     have hd:512 ∣ (2:ℤ)^j:=by
      rcases heightCases77 level with h | h | h | h
      ·omega
      ·omega
      ·omega
      ·exact h.2
     omega
    refine .inr (tot.cutTax1024Hi77 d y ?_)
    intro a _
    exact Bill77.CutTax1024Hi77.make (pts a).1 (frames a).1 (frames a).2 (pts a).2.2.2.2 (tax a) high ge
private theorem OrderFrame77.toMiddle77 {s:Bill77.Site} {j:ℕ}
 (ofr:OrderFrame77 true j 0 s) (loc:Bill77.LocalRows s)
 (level:4<=j)
 (fee:u55 s.i (s.j+2*s.C) s.f (s.G-s.R) s.G s.a s.bb s.u s.D s.chi s.C s.yVal)
 (h96:(((2*(s.G-s.R))<=((s.j+2*s.C)+2*s.i))\/(((s.G-s.R)+s.f)<=(((s.j+2*s.C)+s.G)+s.i))))
 (h107:(((s.h-(s.G-s.R))%2)=0))
 (h112:((-((s.f+s.u)%4))<=s.tw))
 (h113:((s.u=0)->((4*((s.f+s.n)/4))<=(s.f+s.tw))))
 (h114:((((((((((300*s.i-(375*s.H))+160*s.K)+(123*(s.j+2*s.C)))-(58*s.f))-(13*(s.G-s.R)))-(154*s.G))+51*s.D)-(7*s.h))+109*s.tw)>=0))
 (h132:(((s.G > 0)/\(s.f=0)/\(s.a=0)/\((s.j+2*s.C) < (2*s.G))/\(s.K < (s.j+2*s.C))/\((((s.j+2*s.C)-s.K)%2)=1))->(s.h>=2)))
 : Bill77.MiddleFrame s/\Bill77.Q45.Facts s:=by
 obtain ⟨fr,md,pl,h61,h62,h28,h31,h63,h49,h50⟩:=ofr
 have h106:s.G%16=0:=Int.emod_eq_zero_of_dvd
  (dvd_trans (show (2:ℤ)^4 ∣ 2^j from pow_dvd_pow _ level) fr.gd)
 obtain ⟨_,_,_,_,h108,h109,diff,tr⟩:=fee
 have h110:=fun h:0 < s.C/\s.C < s.G/\s.C%2=1 => diff h.1 h.2.1 h.2.2
 have h111:((((s.D+s.u)=(s.chi+s.G))/\((s.D+s.u)<=(((((((s.bb+s.a)+2*s.G)-(s.G-s.R))-(s.j+2*s.C))+4*s.C)-s.f)-s.yVal)))\/(((s.chi+s.G)=(((((((s.bb+s.a)+2*s.G)-(s.G-s.R))-(s.j+2*s.C))+4*s.C)-s.f)-s.yVal))/\((s.chi+s.G)<=(s.D+s.u)))\/(((s.D+s.u)=(((((((s.bb+s.a)+2*s.G)-(s.G-s.R))-(s.j+2*s.C))+4*s.C)-s.f)-s.yVal))/\((s.D+s.u)<=(s.chi+s.G)))):=by
  rcases tr with h | h | h
  ·exact .inr (.inr h)
  ·exact .inl ⟨h.1.symm,h.2⟩
  ·exact .inr (.inl ⟨h.1,le_trans (le_of_eq h.1) h.2⟩)
 constructor
 ·constructor
  ·exact loc.h0
  ·exact loc.h1
  ·exact loc.h2
  ·exact loc.h3
  ·exact loc.h4
  ·exact loc.h5
  ·exact loc.h6
  ·exact loc.h7
  ·exact loc.h8
  ·exact loc.h9
  ·exact loc.h10
  ·exact loc.h11
  ·exact loc.h12
  ·exact loc.h13
  ·exact loc.h14
  ·exact loc.h15
  ·exact loc.h16
  ·exact loc.h17
  ·exact loc.h18
  ·exact loc.h19
  ·exact loc.h20
  ·exact loc.h21
  ·exact loc.h22
  ·exact loc.h23
  ·exact loc.h24
  ·exact loc.h25
  ·exact loc.h26
  ·exact h28
  ·exact loc.h29
  ·exact loc.h30
  ·exact h31
  ·exact loc.h33
  ·exact loc.h34
  ·exact loc.h35
  ·exact loc.h36
  ·exact loc.h37
  ·exact loc.h38
  ·exact loc.h39
  ·exact fr.st.so
  ·exact by simpa only [pow_zero] using fr.ord
  ·exact fr.lo
  ·exact by simpa only [pow_zero,one_mul,cond_true] using fr.cases
  ·exact h49
  ·exact h50
  ·exact by intro h;have:=pl.tight h;omega
  ·exact h61
  ·exact h62
  ·exact h63
  ·exact loc.h64
  ·exact loc.h65
  ·exact h96
  ·exact h106
  ·exact h107
  ·exact h108
  ·exact h109
  ·exact h110
  ·exact h111
  ·exact h112
  ·exact h113
  ·exact h114
 ·constructor
  ·exact loc.h0
  ·exact loc.h1
  ·exact loc.h2
  ·exact loc.h3
  ·exact loc.h4
  ·exact loc.h5
  ·exact loc.h6
  ·exact loc.h7
  ·exact loc.h8
  ·exact loc.h9
  ·exact loc.h10
  ·exact loc.h11
  ·exact loc.h12
  ·exact loc.h13
  ·exact loc.h14
  ·exact loc.h15
  ·exact loc.h16
  ·exact loc.h17
  ·exact loc.h18
  ·exact loc.h19
  ·exact loc.h20
  ·exact loc.h21
  ·exact loc.h22
  ·exact loc.h23
  ·exact h61
  ·exact loc.h24
  ·exact loc.h25
  ·exact h62
  ·exact h28
  ·exact loc.h29
  ·exact loc.h30
  ·exact h31
  ·exact loc.h33
  ·exact loc.h34
  ·exact loc.h35
  ·exact loc.h36
  ·exact loc.h37
  ·exact loc.h38
  ·exact fr.st.so
  ·exact h106
  ·exact by simpa only [pow_zero] using fr.ord
  ·exact fr.lo
  ·exact by simpa only [pow_zero,one_mul,cond_true] using fr.cases
  ·exact h49
  ·exact h50
  ·exact h132
  ·exact h108
  ·exact h109
  ·exact h110
  ·exact h111
  ·exact h112
  ·exact h113
  ·exact h114
  ·exact loc.h65
theorem NativeLedger77.middleSites77 {data:A.TerminalData B r} {j:ℕ} {J:K[X]} {f:EL}
 (bill:NativeLedger77 data j J) (log:LogSites77 data true j 0 J f)
 (level:4<=j) (fn:f ≠ 0) (df:rationalDerivative f ≠ 0)
 (hf:rho data=f^(2^0)) {J₃ e₃ : K[X]}
 (gp:A.secondG B=J₃^(2^3)) (dp:B.den=e₃^(2^3))
 (dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0)
 (bc:rationalDerivative (ux6 A B) ≠ 0) (a:L) (P:L[X])
 (low : ∀ x:L,-((ord x (ext (A.terminalY B))+ord x f)%4) ≤ twcost a P x)
 (near : ∀ x:L,ord x f=0->
  4*((ord x (ext (A.terminalY B))+ord x (f+1))/4)<=ord x (ext (A.terminalY B))+twcost a P x)
 (pt : ∀ x:L,
  let k:=ord x (ext A.terminalK)
  let y:=ord x (ext (A.terminalY B))
  let t:=2*ord x (ext (A.terminalD B))+y
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let i:=ucY D x
  let v:=udQ D x
  let d:=ord x (rationalDerivative f/f)
  0<=300*i-375*v+160*k+123*t-58*y-13*w-154*g+51*d-
   7*(ord x (ext (planeMap (D.gj 1)/planeMap Ndom)))+109*(twcost a P x)) :
 Bill77.MiddleSites77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree:=by
 intro point c _
 let χ:=rationalDerivative (ux6 A B)
 obtain ⟨S,k,m,cover,_,orders,build⟩:=bill.charged log c χ 0 P.roots.toFinset
 let aux:=fun x:L => (⟨0,0,0,0,0,twcost a P x,0,0,0⟩ : Bill77.Charges)
 let ca:=fun x => logCharges77 (sitePoint77 A B j J f χ 0 x) (aux x)
 let v:=fun x => Bill77.siteOf (k x) (data.pointNumbers x (m x)) (ca x)
 obtain ⟨tot,d,pts⟩:=build aux
 have y:(∑ x ∈ S,(v x).tw)<=0:=tw_sum a P S cover
 have frames (x:L):Bill77.MiddleFrame (v x)/\Bill77.Q45.Facts (v x):=by
  obtain ⟨site,row⟩:=orders x
  have ofr:OrderFrame77 true j 0 (v x):=orderFrame77 site row bill.input log fn df χ 0 (aux x)
  let N:=data.pointNumbers x (m x)
  have rr:2*N.terminalDenominator+N.finalSource=N.firstCoefficient+2*N.crossPolynomial:=by
   unfold N
   rw [row.D_eq,row.second_factor]
   ring
  have fee:=(uAFB data x J₃ e₃ gp dp df hf row dlog).2 bc
  rw [rr] at fee
  have g:=spill77 row
  dsimp only at g
  rw [rr] at g
  have me:=u38 data bill.input x (m x)
  have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
   have nn:Ndom ≠ 0:=by
    intro z
    have h:=ucP.udu
    rw [z,natDegree_zero] at h
    exact (by decide:(0:ℕ) ≠ 2097152) h
   let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
   let v₀:=l*ext data.direction
   have ln:l ≠ 0:=extend_ne (div_ne_zero (plane_ne bill.input.bn) (plane_ne nn))
   have vv:v₀ ≠ 0:=mul_ne_zero ln (extend_ne data.direction_ne)
   obtain ⟨b,hb⟩:=(uh9 v₀).mp dlog
   have nb:b ≠ 0:=by intro e;apply vv;rw [hb,e];simp
   have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
    unfold v₀
    rw [ord_mul x ln (extend_ne data.direction_ne),uAAO data x (m x)]
    exact congrArg (· + (N.firstDirection-N.secondNumerator)) me
   rw [hb,ord_pow x nb,Nat.cast_ofNat] at mo
   clear * - mo
   omega
  refine ofr.toMiddle77 (pts x).1 level fee g par (low x) (near x) ?_ ?_
  ·have h:=pt x
   dsimp only at h
   rw [site.site_values.2.1,site.site_values.2.2,me] at h
   change 0<=300*(k x).lowAllowance-375*(k x).threeCredit+160*N.determinantRoot+
    123*(2*N.terminalDenominator+N.finalSource)-58*N.finalSource-
    13*(N.secondNumerator-N.firstDirection)-154*N.secondNumerator+
    51*ord x (rationalDerivative f/f)-7*N.middle+109*twcost a P x at h
   rw [rr] at h
   exact h
  ·rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
   have z:=FlO data bill.input x site row h₁ h₂ h₃
   rw [rr] at z
   exact z h₄ h₅ h₆
 refine ⟨tot.cutMiddle77 d y ?_,L,S,v,tot.hPayYes73_0 d y,tot.hPayYes73_1 d y,fun x _ => (frames x).1,
  fun x _ => (pts x).2.2.2.2,fun x _ => (frames x).2⟩
 intro x _
 have ofr:=orderFrame77 (orders x).1 (orders x).2 bill.input log fn df χ 0 (aux x)
 exact Bill77.CutMiddle77.make (pts x).1 ofr.fr ofr.md (pts x).2.2.2.2 level (frames x).1 (frames x).2
end
set_option maxHeartbeats 4300000 in
theorem uD2G (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df₂:(J*e).derivative≠0)
 (j7:6<=j) (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
 (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4<=1):
 NativeBill77 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let y₀:=ext (A.terminalY B)
 let M:=y₀*f
 let G:=ext (planeMap (A.secondG B))
 let h:ℤ:=2^j
 have hb:64<=h:=show (2:ℤ)^6<=2^j from pow_le_pow_right₀ (by decide) j7
 have fn:f≠0:=u3X.nz df
 have yn:y₀≠0:=(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B)
 have mn:M≠0:=mul_ne_zero yn fn
 have mo (x:L):ord x M=ord x y₀+ord x f:=ord_mul x yn fn
 have hp:=at_frame data input j 0 (by omega) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have charges (x:L):
  0<=uf0 j J x/\ord x G-h<=uf0 j J x/\
  (ord x G<=0\/h<=ord x G)/\(ord x G<=h\/2*h<=ord x G):=by
  have t:=uk9 j J Jn x
  dsimp only at t
  rw[<-gPow,Nat.cast_pow,Nat.cast_ofNat] at t
  exact t.2.2.2
 let base:=why A B ∪ terminalSupport (rationalDerivative f/f)
 by_cases dz:rationalDerivative M=0
 ·let S:=base
  have ac:=account data input j J e Jn en gPow dPow df₂ S Finset.subset_union_left
  have dn:=wnJ f fn df S Finset.subset_union_right
  have pt (x:L):=uAoz (hp x) (by omega) (uqy data input x (hp x)) (by
   have ht:=tw x
   have ev:ord x M%2≠1:=fun ho=>(uq2 x mn ho).1 dz
   rw[mo] at ev
   change (ord x y₀+ord x f)%4<=1 at ht
   change (ord x y₀+ord x f)%4=0
   omega)
  apply ac.uACqNative77 dn
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] using pay
 have aux (x:L):
  (ord x G<=2*h\/3*h<=ord x G)/\(ord x G<=3*h\/4*h<=ord x G)/\
  (ord x G<=h\/3*h<=ord x G\/ord x G<=uf0 j J x):=by
  have t:=uk9 j J Jn x
  dsimp only at t
  rw[<-gPow,Nat.cast_pow,Nat.cast_ofNat] at t
  exact uAaZ (by positivity) t.2.1 t.2.2.1 (charges x).2.2.2
 have hdv16:16∣h:=show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)
 have hdv64:64∣h:=show (2:ℤ)^6∣2^j from pow_dvd_pow _ j7
 let cut:ℕ:=j-1
 have lowcut:j-2<=cut:=by unfold cut;omega
 have highcut:cut<=j-1:=le_rfl
 rcases u84 (rationalDerivative M) cut with ⟨R₁,form⟩|⟨l,lj,R₁,dr,form⟩
 ·let S:=base ∪ (terminalSupport (rationalDerivative M) ∪ terminalSupport M)
  have ac:=account data input j J e Jn en gPow dPow df₂ S
   (Finset.subset_union_left.trans Finset.subset_union_left)
  have dn:=wnJ f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
  have yn₁:=u3X.sum_first mn dz S
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  have rn:R₁≠0:=by intro z;apply dz;rw[form,z,zero_pow (by positivity)]
  have yr (x:L): -((ord x y₀+ord x f)%2)<=ord x (rationalDerivative M)-ord x M:=by
   rw[<-mo];have b:=ugV x mn dz;omega
  have hd:2*(2:ℤ)^cut=h:=by
   rw[mul_comm,<-pow_succ,show j-1+1=j by omega]
  have rising (x:L) (_:ord x G=h) (large:h+2<=ord x y₀+ord x f):
   3*h<=2*(ord x (rationalDerivative M)-ord x M+ord x y₀+ord x f):=by
   have dv:(2:ℤ)^cut∣ord x (rationalDerivative M):=by
    rw[form,ord_pow x rn,Nat.cast_pow,Nat.cast_ofNat]
    exact dvd_mul_right _ _
   have gt:(2:ℤ)^cut∣h:=by rw[<-hd];exact dvd_mul_left _ _
   have lo:=ugV x mn dz
   rw[mo] at lo ⊢
   have step:=Int.le_of_dvd (show 0<ord x (rationalDerivative M)-h by omega) (dvd_sub dv gt)
   omega
  have pt (x:L):=uAoy (hp x) (by omega) (uqy data input x (hp x)) (tw x)
   (height:=h) (by omega) hdv16 (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 (yr x) (rising x)
  apply ac.uACpNative77 dn yn₁
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] using pay
  have log:=logSites77 data input true j 0 (by omega) (by omega) (by intro;omega)
   J e Jn en gPow dPow df₂ f df hf
  have ledger:=nativeLedger77 data input j J e Jn en gPow dPow df₂
  have power (x:L):(2:ℤ)^(j-1:ℕ) ∣ ord x (rationalDerivative M):=by
   rw [form,ord_pow x rn,Nat.cast_pow,Nat.cast_ofNat]
   exact dvd_mul_right _ _
  apply ledger.risingSites77 log (by omega) fn df tw mn dz mo power
 ·let S:=(base ∪ terminalSupport (ext (planeMap B.den))) ∪ (terminalSupport (rationalDerivative R₁) ∪ terminalSupport M)
  have ac:=account data input j J e Jn en gPow dPow df₂ S
   (by intro x hx;dsimp only [S,base];simp[hx])
  have dn:=wnJ f fn df S (by intro x hx;dsimp only [S,base];simp[hx])
  have yn₁:=u3X.sum_power mn dz dr l form S
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  let d:ℤ:=2^l
  let X₁:=ext (planeMap e)
  let U₁:=(X₁^(2^(j-l)))^2
  have dy:rationalDerivative y₀=(U₁^2)^(2^l):=by
   have der₂ (p:K[X]):(p^2).derivative=0:=by
    rw[pow_two,derivative_mul,mul_comm (derivative p) p]
    exact CharTwo.add_self_eq_zero _
   have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
   have dy₀:(alphaY (C A.eta) B.num B.den).derivative=B.den^4:=by
    simp only[alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
   change rationalDerivative (ext (algebraMap K[X] E (alphaY (C A.eta) B.num B.den)))=_
   rw[uh8,ufU,dy₀,dPow,map_pow,map_pow,map_pow,map_pow]
   change (X₁^(2^j))^4=(((X₁^(2^(j-l)))^2)^2)^(2^l)
   simp only[<-pow_mul]
   congr 1
   calc
    _=(2^(j-l)*2^l)*4:=by rw[<-pow_add,show j-l+l=j by omega]
    _=_:=by ring
  let tax (x:L):=(2:ℤ)^l*ord x (rationalDerivative R₁)-ord x M
  have yl (x:L): -d-(ord x y₀+ord x f)%2<=tax x:=by
   have b:=u3X.uAcw x mn dz dr l form
   unfold tax;rw[<-mo];omega
  have ny (x:L) (u0:ord x f=0) (_:0<ord x (f+1)):
   ord x (f+1)-d-(ord x (f+1)+ord x y₀)%2<=tax x:=by
   have b:=u3X.near_bound x yn df dr l form dy
   unfold tax;rw[mo,u0,add_comm (ord x (f+1)) (ord x y₀)];omega
  have zy (x:L) (_:ord x G=0):
   let m:=ord x y₀+ord x f-ord x (ext (planeMap B.den))
   (0<=m->-m<=tax x)/\(m<0->m-2<=tax x):=by
   have dv:2*(2:ℤ)^l∣(2:ℤ)^j:=by
    rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
   have t:=u3X.small_zero x mn dz dr l form _ (dvd_trans dv (hp x).zd)
   dsimp only[tax];rw[<-mo];exact t
  have ep:1<=d:=show 0<(2:ℤ)^l by positivity
  have rnd (x:L):let p:=ord x y₀+ord x f+tax x;
   (p<=ord x G\/ord x G+2*d<=p)/\(p<=ord x G+2*d\/ord x G+4*d<=p):=by
   have dv:2*d∣(2:ℤ)^j:=by
    unfold d
    rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
   have ds:2∣ord x (rationalDerivative R₁):=by
    have rn:rationalOdd R₁≠0:=by intro h;apply dr;rw[rationalDerivative,h,zero_pow (by decide)]
    rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat];exact dvd_mul_right _ _
   have dd:2*d∣ord x y₀+ord x f+tax x:=by
    unfold tax
    rw[<-mo,add_sub_cancel,mul_comm (2:ℤ) d]
    exact mul_dvd_mul_left _ ds
   have rr:=uDzJ dd (show 2*d∣ord x G from dvd_trans dv (hp x).gd)
   dsimp only
   clear*-rr
   omega
  by_cases edge:l+2=j
  ·have hh:4*d=h:=by
    change (2:ℤ)^2*2^l=2^j
    rw[<-pow_add,show 2+l=j by omega]
   have rnew (x:L):let p:=ord x y₀+ord x f+tax x;
    (p<=ord x G-2*d\/ord x G<=p)/\(p<=ord x G+4*d\/ord x G+6*d<=p):=by
    have dv:2*d∣(2:ℤ)^j:=by
     unfold d
     rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
    have ds:2∣ord x (rationalDerivative R₁):=by
     have rn:rationalOdd R₁≠0:=by intro h;apply dr;rw[rationalDerivative,h,zero_pow (by decide)]
     rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat];exact dvd_mul_right _ _
    have dd:2*d∣ord x y₀+ord x f+tax x:=by
     unfold tax
     rw[<-mo,add_sub_cancel,mul_comm (2:ℤ) d]
     exact mul_dvd_mul_left _ ds
    have gg:2*d∣ord x G:=dvd_trans dv (hp x).gd
    have rn:=(uDzJ dd (dvd_sub gg (dvd_refl (2*d)))).1
    have rp:=(uDzJ dd (dvd_add gg (dvd_mul_of_dvd_right (dvd_refl (2*d)) (2:ℤ)))).1
    dsimp only
    clear*-rn rp
    omega
   have xf:=zGl A B r S (Finset.subset_union_right.trans Finset.subset_union_left)
   have alt:((0<=167*((terminalCoordinates A B r) 10/2)+248*uDegree (terminalCoordinates A B r)-104*yDegree (terminalCoordinates A B r)-83*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-167*qDegree (terminalCoordinates A B r)+452*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+70*(terminalCoordinates A B r) 5-503*(terminalCoordinates A B r) 6+15*(terminalCoordinates A B r) 8-15*((uby.denominator (D.gj 2)).natDegree:ℚ)+144*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+69*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+23*0)):=by
    have d16:16∣d:=by clear*-hh hdv64;omega
    have d16p:16<=d:=by clear*-hh hb;omega
    have pt (x:L):=xzh74 (hp x) j7 (tw x)
     (height:=h) (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.1 (aux x).2.2 (charges x).1 (charges x).2.1 hh d16p d16 (yl x) (ny x)
     (rnd x).1 (rnd x).2 (rnew x).1 (rnew x).2
    unfold tax at pt
    apply ac.pzh dn xf yn₁
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] using pay
   have d16:16∣d:=by clear*-hh hdv64;omega
   have d16p:16<=d:=by clear*-hh hb;omega
   have gap:d=16\/d=32\/64<=d:=by
    rcases (show l<=3\/l=4\/l=5\/6<=l by omega) with h0|h0|h0|h0
    ·have hp:d<=8:=show (2:ℤ)^l<=2^3 from pow_le_pow_right₀ (by decide) h0
     omega
    ·left;unfold d;rw[h0];decide
    ·right;left;unfold d;rw[h0];decide
    ·right;right;exact show (2:ℤ)^6<=2^l from pow_le_pow_right₀ (by decide) h0
   have pt (x:L):=jDY (hp x) j7 (uqy data input x (hp x)) gap (zy x) (tw x)
    (height:=h) (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.1 (aux x).2.2 (charges x).1 (charges x).2.1 hh d16p d16 (yl x) (ny x)
    (rnd x).1 (rnd x).2 (rnew x).1 (rnew x).2
   unfold tax at pt
   apply ac.uAQKNative77 alt dn yn₁
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] using pay
   have log:=logSites77 data input true j 0 (by omega) (by omega) (by intro;omega)
    J e Jn en gPow dPow df₂ f df hf
   have ledger:=nativeLedger77 data input j J e Jn en gPow dPow df₂
   apply ledger.taxSites77 log j7 fn df tw mn dz mo dr l form hh zy yl ny
  have es:8*d=h\/16*d<=h:=by
   by_cases hj:l+3=j
   ·left
    change (2:ℤ)^3*2^l=2^j
    rw[<-pow_add,show 3+l=j by omega]
   right
   change (2:ℤ)^4*2^l<=2^j
   rw[<-pow_add]
   exact pow_le_pow_right₀ (by decide) (by omega)
  have pt (x:L):=uBSs (hp x) (by omega) (uqy data input x (hp x)) (tw x)
   (height:=h) (by omega) hdv16 (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 ep es (yl x) (ny x) (zy x) (rnd x).1 (rnd x).2
  unfold tax at pt
  apply ac.uAQINative77 dn yn₁
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] using pay
set_option maxHeartbeats 5600000 in
theorem uCSV (data:A.TerminalData B r) (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
 (df₂:(J*e).derivative≠0)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
 (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4<=1)
 (zr:∀ x:L,(ord x (ext (A.terminalY B))+ord x f)%2=0\/
  (ord x (ext (A.terminalY B))+ord x f-1)%8=0)
 (pick:Z5.uAQw (ext (A.terminalY B)) f):FvK (terminalCoordinates A B r):=by
 let y₀:=ext (A.terminalY B)
 let S:=why A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have sp:=uAX9 J e en gPow dPow
 have fn:f≠0:=Z5.nz df
 have mo (x:L):ord x (y₀*f)=ord x y₀+ord x f:=ord_mul x sp.nz fn
 have near (x:L) (hu:ord x f=0) (hn:0<ord x (f+1)) (hg:0<ord x (ext (planeMap (A.secondG B)))):
  Z5.Near y₀ f x:=by
  have t:=hp x
  refine ⟨t.st.en,t.st.eu,?_,hu,hn⟩
  have nn:B.den≠0:=by rw[dPow];exact pow_ne_zero _ en
  dsimp only[y₀]
  rw[z5dy67,ord_pow x (extN5 nn)]
  rcases t.cases with l|r
  ·exact False.elim ((ne_of_gt hg) l.1)
  rw[r.2.1,mul_zero]
 obtain ⟨L₀,deg,yl,ny⟩:=pick
 let S₀:=S ∪ terminalSupport L₀
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀
  (Finset.subset_union_left.trans Finset.subset_union_left)
 have dn:=wnJ f fn df S₀ (Finset.subset_union_right.trans Finset.subset_union_left)
 have dy:(∑ x∈S₀,ord x L₀)<=0:=by
  rw[ucW _ S₀ Finset.subset_union_right]
  exact deg
 have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have pt (x:L):=
  uCST (hp x) (tw x) (zr x)
   (y:=ord x L₀) (by have hx:=yl x;rw[mo] at hx;exact hx)
   (fun hu hn hg =>⟨Z5.near_D df x hu,ny x (near x hu hn hg) _ (hp x).gd⟩)
   (uAXn data input x (hw x)).node (uqy data input x (hp x))
 apply uCSS ac dn dy
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ =>pt x)
 simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] using pay
private theorem uDF0 {x:ℕ->ℚ} {z:ℚ} {i b v k t e w g a z0 c d y sp zh:ℤ}
 {db dp dt:ℕ} (ac:Account x z i b v k t e w g a z0 c)
 (dn:d<=0) (dy:y<=0)
 (pa:721*(db:ℤ)+373*dp<=443*k+294*(2*t+e)-115*e-128*(g-w)-311*g+900*i-328*b-891*v+179*d+132*y)
 (pb:0<=1729*k+1271*(2*t+e)-1226*e-813*(g-w)-887*g+6000*i-2073*b-6000*v+45*d+842*y)
 (pc:0<=1828*k+1172*(2*t+e)-455*e-514*(g-w)-1272*g+6000*i-2179*b-6000*v+717*d+555*y)
 (pd:8700*(db:ℤ)+4850*dp<=3002*k+1925*(2*t+e)-751*e-847*(g-w)-2088*g+6000*i-956*b-5999*v+1174*d+914*y)
 (pe:0<=2125*k+2119*(2*t+e)-2114*e-1311*(g-w)-1064*g+3474*i-25*b-1509*v+5*d+1060*y)
 (pf:0<=4*k+(2*t+e)-e-(g-w)-2*g+12*i-4*b-8*v+2*y+2*sp)
 (hsp:(sp:ℚ)=x 23) (dz:zh<=0)
 (pg:106*(db:ℤ)+62*dp-49*dt<=38*k+24*(2*t+e)-10*e-6*(g-w)-32*g+75*i-75*v+13*d+5*y+15*zh\/
  908*(db:ℤ)+481*dp+41*dt<=359*k+122*(2*t+e)-43*e-68*(g-w)-219*g+662*i-160*b-578*v+79*d+140*y/\
   (FvK x\/RatioTailPlus x z db dp dt)):
 RatioPlus x z db dp dt:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have dy:=Int.cast_le (R:=ℚ).mpr dy
 have pa:=Int.cast_le (R:=ℚ).mpr pa
 have pb:=Int.cast_le (R:=ℚ).mpr pb
 have pc:=Int.cast_le (R:=ℚ).mpr pc
 have pd:=Int.cast_le (R:=ℚ).mpr pd
 have pe:=Int.cast_le (R:=ℚ).mpr pe
 have pf:=Int.cast_le (R:=ℚ).mpr pf
 push_cast at dn dy pa pb pc pd pe pf
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pa,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pb,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pc,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pd,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pe,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pf,dy,hsp]
 ·have dz:=Int.cast_le (R:=ℚ).mpr dz
  push_cast at dz
  rcases pg with pg|⟨pg,fork⟩
  ·left
   have pg:=Int.cast_le (R:=ℚ).mpr pg
   push_cast at pg
   linarith only[ii,iv,ik,ir,ie,iw,ig,pg,dn,dy,dz]
  ·right
   refine ⟨?_,fork⟩
   have pg:=Int.cast_le (R:=ℚ).mpr pg
   push_cast at pg
   linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pg,dn,dy]
private theorem uAk1 {v:K[X]} (vn:v≠0) (S:Finset L)
 (hv:terminalSupport (ext (planeMap v))⊆S):
 (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]
set_option maxHeartbeats 5600000 in
theorem uCDD (data:A.TerminalData B r) (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
 (df₂:(J*e).derivative≠0)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
 (dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0)
 (bc:rationalDerivative (ux6 A B)≠0)
 (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4<=1):
 NativeBill77 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)\/uoJ A B r:=by
 let y₀:=ext (A.terminalY B)
 let S:=why A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have sp:=uAX9 J e en gPow dPow
 have fn:f≠0:=Z5.nz df
 have mo (x:L):ord x (y₀*f)=ord x y₀+ord x f:=ord_mul x sp.nz fn
 have tw' (x:L):ord x (y₀*f)%4<=1:=by rw[mo];exact tw x
 have ce (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 5 J x=g-g%64:=by
  have t:=uk9 5 J Jn x
  dsimp only at t
  rw[<-gPow] at t
  have ce:=t.2.2.1
  have g0:=t.2.1
  clear*-ce g0
  dsimp only
  norm_num at ce g0 ⊢
  omega
 rcases Z5.uDij76 sp df tw' with ⟨R₀,form⟩|⟨T₀,deg,alt⟩
 ·let M:=y₀*f
  have mn:M≠0:=mul_ne_zero sp.nz fn
  by_cases dz:rationalDerivative M=0
  ·have ac:=account data input 5 J e Jn en gPow dPow df₂ S Finset.subset_union_left
   have dn:=wnJ f fn df S Finset.subset_union_right
   have pt (x:L):=uAoz (hp x) (by decide) (uqy data input x (hp x)) (by
    have ht:=tw x
    have ev:ord x (y₀*f)%2≠1:=fun ho=>(uq2 x mn ho).1 dz
    rw[mo] at ev
    change (ord x y₀+ord x f)%4<=1 at ht
    change (ord x y₀+ord x f)%4=0
    omega)
   left;apply ac.uACqNative77 dn
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] using pay
  let S₅:=S ∪ (terminalSupport (rationalDerivative M) ∪ terminalSupport M)
  have ac:=account data input 5 J e Jn en gPow dPow df₂ S₅
   (Finset.subset_union_left.trans Finset.subset_union_left)
  have dn:=wnJ f fn df S₅ (Finset.subset_union_right.trans Finset.subset_union_left)
  have dy:=u3X.sum_first mn dz S₅
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  have rn:R₀≠0:=by intro z;apply dz;rw[show M=y₀*f from rfl,form,z,zero_pow (by positivity)]
  let G:=ext (planeMap (A.secondG B))
  let h:ℤ:=32
  have charges (x:L):
   0<=uf0 5 J x/\ord x G-h<=uf0 5 J x/\
   (ord x G<=0\/h<=ord x G)/\(ord x G<=h\/2*h<=ord x G):=by
   have t:=uk9 5 J Jn x
   dsimp only at t
   rw[<-gPow,Nat.cast_pow,Nat.cast_ofNat] at t
   exact t.2.2.2
  have aux (x:L):
   (ord x G<=2*h\/3*h<=ord x G)/\(ord x G<=3*h\/4*h<=ord x G)/\
   (ord x G<=h\/3*h<=ord x G\/ord x G<=uf0 5 J x):=by
   have t:=uk9 5 J Jn x
   dsimp only at t
   rw[<-gPow,Nat.cast_pow,Nat.cast_ofNat] at t
   exact uAaZ (by positivity) t.2.1 t.2.2.1 (charges x).2.2.2
  have hdv16:16∣h:=by decide
  have hb:16<=h:=by decide
  have pt (x:L):=uAoy (hp x) (by decide) (uqy data input x (hp x)) (tw x)
   (height:=h) (by omega) hdv16 (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 (y:=ord x (rationalDerivative M)-ord x M)
   (by
    change -((ord x y₀+ord x f)%2)<=_
    rw[<-mo];have lo:=ugV x mn dz
    change ord x M-ord x M%2<=ord x (rationalDerivative M) at lo
    change -((ord x M)%2)<=_
    omega)
   (by
    intro _ hi
    have dv:(16:ℤ)∣ord x (rationalDerivative M):=by
     rw[show M=y₀*f from rfl,form,ord_pow x rn,Nat.cast_pow,Nat.cast_ofNat]
     exact dvd_mul_right _ _
    have lo:=ugV x mn dz
    change 34<=ord x y₀+ord x f at hi
    change 96<=2*(ord x (rationalDerivative M)-ord x M+ord x y₀+ord x f)
    have mm:ord x M=ord x y₀+ord x f:=mo x
    clear*-dv lo hi mm
    omega)
  left;apply ac.uACpNative77 dn dy
  have pay:=Finset.sum_le_sum (s:=S₅) (fun x _ =>pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] using pay
  have log:=logSites77 data input true 5 0 (by omega) (by omega) (by intro;omega)
   J e Jn en gPow dPow df₂ f df hf
  have ledger:=nativeLedger77 data input 5 J e Jn en gPow dPow df₂
  have power (x:L):(2:ℤ)^(5-1:ℕ) ∣ ord x (rationalDerivative M):=by
   rw [show M=y₀*f from rfl,form,ord_pow x rn,Nat.cast_pow,Nat.cast_ofNat]
   exact dvd_mul_right _ _
  apply ledger.risingSites77 log (by decide) fn df tw mn dz mo power
 let S':=S ∪ terminalSupport T₀
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S'
  (Finset.subset_union_left.trans Finset.subset_union_left)
 have dn:=wnJ f fn df S' (Finset.subset_union_right.trans Finset.subset_union_left)
 have dy:(∑ x∈S',ord x T₀)<=0:=by
  rw[ucW _ S' Finset.subset_union_right]
  exact deg
 have near (x:L) (hu:ord x f=0) (hn:0<ord x (f+1)) (hg:0<ord x (ext (planeMap (A.secondG B)))):
  Z5.Near y₀ f x:=by
  have t:=hp x
  refine ⟨t.st.en,t.st.eu,?_,hu,hn⟩
  have nn:B.den≠0:=by rw[dPow];exact pow_ne_zero _ en
  dsimp only[y₀]
  rw[z5dy67,ord_pow x (extN5 nn)]
  rcases t.cases with l|r
  ·exact False.elim ((ne_of_gt hg) l.1)
  rw[r.2.1,mul_zero]
 rcases alt with ⟨⟨yl,ny⟩,big,aux,auxdeg,round,roundN,pick⟩|⟨⟨yl,ny⟩,fork76⟩
 ·right
  intro cut pole root tn cn pn moved
  right;left
  let S₂:=((S' ∪ terminalSupport aux) ∪ terminalSupport (ext (planeMap root)) ∪ terminalSupport (ext (planeMap cut))) ∪ terminalSupport (ext (planeMap pole))
  have le:S'⊆S₂:=Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have ac₂:=account data input 5 J e Jn en gPow dPow df₂ S₂
   (Finset.subset_union_left.trans (Finset.subset_union_left.trans le))
  have dn₂:=wnJ f fn df S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans le))
  have dy₂:(∑ x∈S₂,ord x T₀)<=0:=by
   rw[ucW _ S₂ (Finset.subset_union_right.trans le)]
   exact deg
  have dz₂:(∑ x∈S₂,ord x aux)<=0:=by
   rw[ucW _ S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))]
   exact auxdeg
  have ts:=uAk1 tn S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have cs:=uAk1 cn S₂ (Finset.subset_union_right.trans Finset.subset_union_left)
  have ps:=uAk1 pn S₂ Finset.subset_union_right
  have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
  have pt (x:L):
   let k:=ord x (ext A.terminalK)
   let e:=ord x (ext (A.terminalY B))
   let r:=2*ord x (ext (A.terminalD B))+e
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let i:=ucY D x
   let b:=uem D x
   let v:=udQ D x
   let d:=ord x (rationalDerivative f/f)
   let y:=ord x T₀
   let zh:=ord x aux
   721*ord x (ext (planeMap cut))+373*ord x (ext (planeMap pole))<=
    443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*d+132*y/\
   0<=1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*d+842*y/\
   0<=1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*d+555*y/\
   8700*ord x (ext (planeMap cut))+4850*ord x (ext (planeMap pole))<=
    3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*d+914*y/\
   0<=2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*d+1060*y/\
   0<=4*k+r-e-w-2*g+12*i-4*b-8*v+2*y+2*upo A B x/\
   (big=false->106*ord x (ext (planeMap cut))+62*ord x (ext (planeMap pole))-49*ord x (ext (planeMap root))<=38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*d+5*y+15*zh)/\
   (big=true->908*ord x (ext (planeMap cut))+481*ord x (ext (planeMap pole))+41*ord x (ext (planeMap root))<=359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*d+140*y):=by
   obtain ⟨kind,site⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x site
   obtain ⟨_,ai,av⟩:=site.site_values
   have ft:=hp x
   have node:=(uAXn data input x (hw x)).node
   rw[ai,av] at ft
   rw[ai] at node
   dsimp only
   rw[ai,av]
   have bz:kind=.zero->uem D x=0:=by
    intro eq
    have st:TerminalSiteAt D x .zero:=eq ▸ site
    exact up1 st
   have nn:0<=ord x (ext (planeMap cut)):=by
    rw[ucj];exact Int.natCast_nonneg _
   have low:=yl x
   rw[mo] at low
   have hm:=moved data x m kind site pr
   have mid:=uqy data input x (hp x)
   rw[ai,av] at mid
   have pt0:=uDF3 pr hm ft bz nn (tw x) low
   have pt1:=pt0 (fun hu hn hg=>⟨Z5.near_D df x hu,
    ny x (near x hu hn hg) _ (hp x).gd⟩) node
   have pt2:=uDF6 pr hm ft bz nn (tw x) low (fun hu hn hg=>⟨Z5.near_D df x hu,
    ny x (near x hu hn hg) _ (hp x).gd⟩) node mid (VZz data x df hf pr)
   have zr:=round x
   rw[mo] at zr
   have pt3:=uDF7 pr hm ft bz nn (tw x) low (fun hu hn hg=>⟨Z5.near_D df x hu,
    ny x (near x hu hn hg) _ (hp x).gd⟩) node mid (VZz data x df hf pr)
    (big:=big) (zh:=ord x aux) zr (fun hu hn hg=>roundN x (near x hu hn hg))
   refine ⟨pt1.1,pt1.2.1,pt1.2.2,pt2.1,pt2.2,?_,pt3⟩
   unfold upo
   rw[ai,av]
   exact uDF5 ft (tw x) low (fun hu hn hg=>⟨Z5.near_D df x hu,
    ny x (near x hu hn hg) _ (hp x).gd⟩) node
  have pa:=Finset.sum_le_sum (s:=S₂) (fun x _ =>(pt x).1)
  have pb:=Finset.sum_le_sum (s:=S₂) (fun x _ =>(pt x).2.1)
  have pc:=Finset.sum_le_sum (s:=S₂) (fun x _ =>(pt x).2.2.1)
  have pd:=Finset.sum_le_sum (s:=S₂) (fun x _ =>(pt x).2.2.2.1)
  have pe:=Finset.sum_le_sum (s:=S₂) (fun x _ =>(pt x).2.2.2.2.1)
  have pf:=Finset.sum_le_sum (s:=S₂) (fun x _ =>(pt x).2.2.2.2.2.1)
  have sg:terminalSupport (ext (planeMap (A.secondG B)))⊆S₂:=by
   intro x hx
   apply le
   simp only [S',S,why,Finset.mem_union,hx,true_or]
  have paid:=uACI A B S₂ sg
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pa pb pc pd pe pf
  rw[paid] at pf
  refine uDF0 ac₂ dn₂ dy₂ pa pb pc pd pe pf rfl dz₂ ?_
  cases hb:big
  ·left
   have pg:=Finset.sum_le_sum (s:=S₂) (fun x _ =>(pt x).2.2.2.2.2.2.1 hb)
   simpa only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps,ts] using pg
  ·right
   constructor
   ·have pg:=Finset.sum_le_sum (s:=S₂) (fun x _ =>(pt x).2.2.2.2.2.2.2 hb)
    simpa only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps,ts] using pg
   rcases pick hb with light|h3
   ·left
    apply uCSV data input J e Jn en gPow dPow df₂ f df hf tw _ light
    intro x
    have zr:=round x
    rw[mo,hb] at zr
    simpa only[Z5.usl,if_true] using zr
   right
   by_cases dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)≠0
   ·left
    exact uCT2 data input J e Jn en gPow dPow df₂ f df hf h3 cut pole root tn cn pn moved dlog
   have dz:=not_ne_iff.mp dlog
   right
   by_cases db₀:rationalDerivative (uuL A B)≠0
   ·left
    exact uCEP data input J e Jn en gPow dPow df₂ f df hf cut pole root tn cn pn moved h3 dz db₀
   right
   exact uCEI data input J e Jn en gPow dPow df₂ f df hf cut pole root tn cn pn moved h3 dz (not_ne_iff.mp db₀)
 ·let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
  let v₀:=l*ext data.direction
  let Λ:=rationalDerivative v₀/v₀
  let χ:=rationalDerivative (ux6 A B)
  let J₃:=J^4
  let e₃:=e^4
  have gp:A.secondG B=J₃^(2^3):=by rw[gPow];unfold J₃;rw[<-pow_mul];rfl
  have dp:B.den=e₃^(2^3):=by rw[dPow];unfold e₃;rw[<-pow_mul];rfl
  let S₀:=why A B ∪ terminalSupport (rationalDerivative f/f) ∪ terminalSupport Λ ∪ terminalSupport l ∪ terminalSupport χ ∪ terminalSupport T₀
  have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀ (by intro x hx;dsimp only[S₀];simp[hx])
  have fn:=Z5.nz df
  have dn:=wnJ f fn df S₀ (by intro x hx;dsimp only[S₀];simp[hx])
  have lc:terminalSupport l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
  have nddeg:=ucP.udu
  have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:=plane_ne input.bn
  have nn':=plane_ne nn
  have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
   rw[ucW l S₀ lc]
   unfold l
   rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
    spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
   rfl
  left;apply NativeBill77.z5PayYes73
  rcases fork76 with ⟨lowAt,_⟩|⟨mod8At,_⟩
  ·left
   have pt (x:L):
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    0<=28*i-54*v+14*k+32*t-16*y-28*g+14*d-ord x l+14*(ord x T₀):=by
    obtain ⟨kind,atx⟩:=ujT D input.cap x
    obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
    obtain ⟨_,ai,av⟩:=atx.site_values
    let N:=data.pointNumbers x m
    have md:=uqy data input x (hp x)
    have ft:=hp x
    rw[ai,av] at ft md
    have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
     have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
     have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
     omega
    have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
    have me:ord x l=N.middle:=u38 data input x m
    have sp:=FlO data input x atx pr
    dsimp only
    rw[ai,av]
    have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
     have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
     obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
     have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
     have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
      unfold v₀
      rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
     rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
     omega
    have fee:=(uAFB data x J₃ e₃ gp dp df hf pr dlog).2 bc
    have res:=xBH ft md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp par fee (tw x)
      (show (if 8<=(ord x (ext (A.terminalY B))+ord x f)%16 then (-8:ℤ) else if 4<=(ord x (ext (A.terminalY B))+ord x f)%16 then -4 else 0)<=ord x T₀ by have tm:=yl x;rw[mo] at tm;exact tm)
      (Z5.uCa8 df x) (Z5.near_D df x) (fun hu hn hg=>ny x (near x hu hn hg))
      (lowAt x)
    rw[me]
    exact res
   have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ =>pt x)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
   have pp:=Int.cast_le (R:=ℚ).mpr pay
   have dd:=Int.cast_le (R:=ℚ).mpr dn
   simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
   have yg:(∑x∈S₀,ord x T₀)<=0:=by
    rw[ucW _ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
    exact deg
   have hh:=Int.cast_le (R:=ℚ).mpr yg
   simp only[Int.cast_zero] at hh
   linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pp,dd,ql,hh]
  ·right
   have pt (x:L):
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    0<=14*i-33*v+7*k+24*t-11*y-4*w-13*g+7*d-3*(ord x l)+6*(ord x T₀):=by
    obtain ⟨kind,atx⟩:=ujT D input.cap x
    obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
    obtain ⟨_,ai,av⟩:=atx.site_values
    let N:=data.pointNumbers x m
    have md:=uqy data input x (hp x)
    have ft:=hp x
    rw[ai,av] at ft md
    have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
     have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
     have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
     omega
    have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
    have me:ord x l=N.middle:=u38 data input x m
    have sp:=FlO data input x atx pr
    dsimp only
    rw[ai,av]
    have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
     have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
     obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
     have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
     have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
      unfold v₀
      rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
     rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
     omega
    have fee:=(uAFB data x J₃ e₃ gp dp df hf pr dlog).2 bc
    have res:=xhY ft md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp par fee (tw x)
      (show (if 8<=(ord x (ext (A.terminalY B))+ord x f)%16 then (-8:ℤ) else if 4<=(ord x (ext (A.terminalY B))+ord x f)%16 then -4 else 0)<=ord x T₀ by have tm:=yl x;rw[mo] at tm;exact tm)
      (Z5.uCa8 df x) (Z5.near_D df x) (fun hu hn hg=>ny x (near x hu hn hg))
      (by have hy8:=mod8At x;rw[mo] at hy8;exact hy8)
    rw[me]
    exact res
   have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ =>pt x)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
   have pp:=Int.cast_le (R:=ℚ).mpr pay
   have dd:=Int.cast_le (R:=ℚ).mpr dn
   simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
   have yg:(∑x∈S₀,ord x T₀)<=0:=by
    rw[ucW _ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
    exact deg
   have hh:=Int.cast_le (R:=ℚ).mpr yg
   simp only[Int.cast_zero] at hh
   linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pp,dd,ql,hh]
section
open CutSumF
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000
private theorem qs8 {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ} (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0) (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn) (special:0 < g->e=0->a=0->r < 2*g->k < r->(r-k) % 2=1->2<=m) (par:(m-w) % 2=0) (tw: -((e+u) % 4)<=feeY) (nw:u=0->4*((e+n) / 4)<=e+feeY) (old:0<=29200*i-36542*v+16200*k+16200*r-7400*e-2800*w-15425*g+4400*D-2200*m+11800*feeY) (an:0<=a) (zn:0<=z) (lo: -(u % 2)<=D) (ii:0<=i) (bi:b<=i) (bn:0<=b) (vn:0<=v) (iv:i+v<=1) (en:0<=e) (eu:e<=1) (er:(r-e) % 2=0) (rn:0<=r) (ki: -i<=k) (so:4*v-3*i+b<=2*k-w) (gd:16∣g) (zd:16∣z) (ms:a+2*g-2*w<=k\/r-2*w<=2*k) (mt:g=0->v=1->k=1-2*w\/2+r-2*w<=2*k) (mz:g=0->r=1->w=1->False) (ma:w<=r+i\/2*w+e<=r+2*g+2*i\/10*w+4*e<=8*r+8*g+10*i+4) (ord:u=z+k-r+w) (qh:H % 2=0) (qlo: -xx0-1<=H) (qodd:0 < xx0->xx0 < g->xx0 % 2=1->H=-xx0-1) (qrel:D+u=z+a+2*g-w-r+4*xx0-e-yn/\D+u<=H+g\/H+g=D+u/\D+u<=z+a+2*g-w-r+4*xx0-e-yn\/H+g=z+a+2*g-w-r+4*xx0-e-yn/\z+a+2*g-w-r+4*xx0-e-yn<=D+u) (ge:4<=g) (zz:z=0) (ve:v=1->e=1) (far:g<=r/\(2*g<=w+r\/2*g<=r+i)/\(5*g<=4*r\/2*g<=w+r)/\(w<=r+i\/w=2*g+a-r)/\w<=2*r+i):0<=300*i-375*v+160*k+123*r-58*e-13*w-154*g+51*D-7*m+109*feeY:=by
 by_contra! bad
 let dq0:ℤ:=(-1*e+r)/2
 have dq0Lo:2*dq0+e-1*r<=0:=by unfold dq0;omega
 have dq0Hi: -1-2*dq0-1*e+r<=0:=by unfold dq0;omega
 let dq1:ℤ:=(g)/16
 have dq1Lo:16*dq1-1*g<=0:=by unfold dq1;omega
 have dq1Hi: -15-16*dq1+g<=0:=by unfold dq1;omega
 let dq2:ℤ:=(z)/16
 have dq2Lo:16*dq2-1*z<=0:=by unfold dq2;omega
 have dq2Hi: -15-16*dq2+z<=0:=by unfold dq2;omega
 let dq3:ℤ:=(u)/2
 have dq3Lo:2*dq3-1*u<=0:=by unfold dq3;omega
 have dq3Hi: -1-2*dq3+u<=0:=by unfold dq3;omega
 let dq4:ℤ:=(-1*k+r)/2
 have dq4Lo:2*dq4+k-1*r<=0:=by unfold dq4;omega
 have dq4Hi: -1-2*dq4-1*k+r<=0:=by unfold dq4;omega
 let dq5:ℤ:=(m-1*w)/2
 have dq5Lo:2*dq5-1*m+w<=0:=by unfold dq5;omega
 have dq5Hi: -1-2*dq5+m-1*w<=0:=by unfold dq5;omega
 let dq6:ℤ:=(e+u)/4
 have dq6Lo:4*dq6-1*e-1*u<=0:=by unfold dq6;omega
 have dq6Hi: -3-4*dq6+e+u<=0:=by unfold dq6;omega
 let dq7:ℤ:=(e+n)/4
 have dq7Lo:4*dq7-1*e-1*n<=0:=by unfold dq7;omega
 have dq7Hi: -3-4*dq7+e+n<=0:=by unfold dq7;omega
 let dq8:ℤ:=(H)/2
 have dq8Lo: -1*H+2*dq8<=0:=by unfold dq8;omega
 have dq8Hi: -1+H-2*dq8<=0:=by unfold dq8;omega
 let dq9:ℤ:=(xx0)/2
 have dq9Lo:2*dq9-1*xx0<=0:=by unfold dq9;omega
 have dq9Hi: -1-2*dq9+xx0<=0:=by unfold dq9;omega
 obtain ⟨far0,far1,far2,far3,far4⟩:=far
 have oldv: -4400*D+7400*e-11800*feeY+15425*g-29200*i-16200*k+2200*m-16200*r+36542*v+2800*w<=0:=by omega
 have badv:1+51*D-58*e+109*feeY-154*g+300*i+160*k-7*m+123*r-375*v-13*w<=0:=by omega
 have iiv: -1*i<=0:=by clear*-ii;omega
 have bnv: -1*b<=0:=by clear*-bn;omega
 have ivv: -1+i+v<=0:=by clear*-iv;omega
 have euv: -1+e<=0:=by clear*-eu;omega
 have sov:b-3*i-2*k+4*v+w<=0:=by clear*-so;omega
 have ordv: -1*k+r+u-1*w-1*z<=0/\k-1*r-1*u+w+z<=0:=by clear*-ord;omega
 have lov: -1*D+2*dq3-1*u<=0:=by clear*-lo;omega
 have rtv: -1*r+t+2*xx0<=0/\r-1*t-2*xx0<=0:=by clear*-rt;omega
 have factorv:a+m-2*t-1*yn<=0/\-1*a-1*m+2*t+yn<=0:=by clear*-factor;omega
 have twv:4*dq6-1*e-1*feeY-1*u<=0:=by clear*-tw;omega
 have far0v:g-1*r<=0:=by clear*-far0;omega
 have anv: -1*a<=0:=by clear*-an;omega
 have tlv: -1*i-1*t<=0:=by clear*-tl;omega
 have yn₁v: -1+yn<=0:=by clear*-yn₁;omega
 have qlov: -1-1*H-1*xx0<=0:=by clear*-qlo;omega
 have zzv:z<=0/\-1*z<=0:=by clear*-zz;omega
 have biv:b-1*i<=0:=by clear*-bi;omega
 have vnv: -1*v<=0:=by clear*-vn;omega
 have env: -1*e<=0:=by clear*-en;omega
 have erv: -2*dq0-1*e+r<=0/\2*dq0+e-1*r<=0:=by clear*-er;omega
 have rnv: -1*r<=0:=by clear*-rn;omega
 have kiv: -1*i-1*k<=0:=by clear*-ki;omega
 have znv: -1*z<=0:=by clear*-zn;omega
 have gdv: -16*dq1+g<=0/\16*dq1-1*g<=0:=by clear*-gd;omega
 have zdv: -16*dq2+z<=0/\16*dq2-1*z<=0:=by clear*-zd;omega
 have mlv: -1*i-1*m<=0:=by clear*-ml;omega
 have xxv: -1*xx0<=0:=by clear*-xx;omega
 have yn₀v: -1*yn<=0:=by clear*-yn₀;omega
 have parv: -2*dq5+m-1*w<=0/\2*dq5-1*m+w<=0:=by clear*-par;omega
 have qhv:H-2*dq8<=0/\-1*H+2*dq8<=0:=by clear*-qh;omega
 have gev:4-1*g<=0:=by clear*-ge;omega
 have far4v: -1*i-2*r+w<=0:=by clear*-far4;omega
 have qrelX:D+u-z-a-2*g+w+r-4*xx0+e+yn<=0/\0<=D+u-z-a-2*g+w+r-4*xx0+e+yn/\D+u-H-g<=0\/D+u-H-g<=0/\0<=D+u-H-g/\D+u-z-a-2*g+w+r-4*xx0+e+yn<=0\/H-a-g+w+r-4*xx0+e+yn-z<=0/\0<=H-a-g+w+r-4*xx0+e+yn-z/\0<=D+u-z-a-2*g+w+r-4*xx0+e+yn:=by clear*-qrel;omega
 have geX:16<=g:=by clear*-ge gd;omega
 have veX:v<=e:=by clear*-ve vn ii iv en;omega
 have msX:a+2*g-2*w<=k\/r-2*w<=2*k:=by clear*-ms;omega
 have maX:w<=r+i\/2*w+e<=r+2*g+2*i\/10*w+4*e<=8*r+8*g+10*i+4:=by clear*-ma;omega
 have nwX:u<=-1\/1<=u\/4*dq7<=e+feeY:=by clear*-nw;omega
 have qoddX:xx0<=0\/g<=xx0\/xx0<=2*dq9\/H+xx0+1<=0:=by clear*-qodd;omega
 have specialX:1<=e\/1<=a\/2*g<=r\/r<=k\/r-k<=2*dq4\/2<=m:=by clear*-en an ge special;omega
 have far1X:2*g<=w+r\/2*g<=r+i:=by clear*-far1;omega
 have far2X:5*g<=4*r\/2*g<=w+r:=by clear*-far2;omega
 have far3X:w<=r+i\/w<=2*g+a-r/\2*g+a-r<=w:=by clear*-far3;omega
 exact _go 120 (_B 14 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L b) (_L v))) (_B 5 (_B 4 (_L k) (_L r)) (_B 6 (_L e) (_L w)))) (_B 10 (_B 8 (_L g) (_B 9 (_L a) (_L z))) (_B 12 (_B 11 (_L u) (_L n)) (_B 13 (_L D) (_L m))))) (_B 21 (_B 17 (_B 15 (_L t) (_B 16 (_L xx0) (_L yn))) (_B 19 (_B 18 (_L H) (_L feeY)) (_B 20 (_L dq0) (_L dq1)))) (_B 25 (_B 23 (_B 22 (_L dq2) (_L dq3)) (_B 24 (_L dq4) (_L dq5))) (_B 27 (_B 26 (_L dq6) (_L dq7)) (_B 28 (_L dq8) (_L dq9)))))) (_B 42 (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_le (_s (_a (_m 2 _v19) _v5) (_m 1 _v4)) (_n 0))) (_L (_le (_a (_s (_s (_g (_n 1)) (_m 2 _v19)) (_m 1 _v5)) _v4) (_n 0)))) (_B 3 (_L (_le (_s (_m 16 _v20) (_m 1 _v7)) (_n 0))) (_B 4 (_L (_le (_a (_s (_g (_n 15)) (_m 16 _v20)) _v7) (_n 0))) (_L (_le (_s (_m 16 _v21) (_m 1 _v9)) (_n 0)))))) (_B 7 (_B 6 (_L (_le (_a (_s (_g (_n 15)) (_m 16 _v21)) _v9) (_n 0))) (_L (_le (_s (_m 2 _v22) (_m 1 _v10)) (_n 0)))) (_B 8 (_L (_le (_a (_s (_g (_n 1)) (_m 2 _v22)) _v10) (_n 0))) (_B 9 (_L (_le (_s (_a (_m 2 _v23) _v3) (_m 1 _v4)) (_n 0))) (_L (_le (_a (_s (_s (_g (_n 1)) (_m 2 _v23)) (_m 1 _v3)) _v4) (_n 0))))))) (_B 15 (_B 12 (_B 11 (_L (_le (_a (_s (_m 2 _v24) (_m 1 _v13)) _v6) (_n 0))) (_L (_le (_s (_a (_s (_g (_n 1)) (_m 2 _v24)) _v13) (_m 1 _v6)) (_n 0)))) (_B 13 (_L (_le (_s (_s (_m 4 _v25) (_m 1 _v5)) (_m 1 _v10)) (_n 0))) (_B 14 (_L (_le (_a (_a (_s (_g (_n 3)) (_m 4 _v25)) _v5) _v10) (_n 0))) (_L (_le (_s (_s (_m 4 _v26) (_m 1 _v5)) (_m 1 _v11)) (_n 0)))))) (_B 18 (_B 16 (_L (_le (_a (_a (_s (_g (_n 3)) (_m 4 _v26)) _v5) _v11) (_n 0))) (_B 17 (_L (_le (_a (_m (-1) _v17) (_m 2 _v27)) (_n 0))) (_L (_le (_s (_a (_g (_n 1)) _v17) (_m 2 _v27)) (_n 0))))) (_B 19 (_L (_le (_s (_m 2 _v28) (_m 1 _v15)) (_n 0))) (_B 20 (_L (_le (_a (_s (_g (_n 1)) (_m 2 _v28)) _v15) (_n 0))) (_L (_le (_a (_a (_s (_a (_s (_s (_a (_s (_a (_m (-4400) _v12) (_m 7400 _v5)) (_m 11800 _v18)) (_m 15425 _v7)) (_m 29200 _v0)) (_m 16200 _v3)) (_m 2200 _v13)) (_m 16200 _v4)) (_m 36542 _v2)) (_m 2800 _v6)) (_n 0)))))))) (_B 31 (_B 26 (_B 23 (_B 22 (_L (_le (_s (_s (_a (_s (_a (_a (_s (_a (_s (_a (_n 1) (_m 51 _v12)) (_m 58 _v5)) (_m 109 _v18)) (_m 154 _v7)) (_m 300 _v0)) (_m 160 _v3)) (_m 7 _v13)) (_m 123 _v4)) (_m 375 _v2)) (_m 13 _v6)) (_n 0))) (_L (_le (_m (-1) _v0) (_n 0)))) (_B 24 (_L (_le (_m (-1) _v1) (_n 0))) (_B 25 (_L (_le (_a (_a (_g (_n 1)) _v0) _v2) (_n 0))) (_L (_le (_a (_g (_n 1)) _v5) (_n 0)))))) (_B 28 (_B 27 (_L (_le (_a (_a (_s (_s _v1 (_m 3 _v0)) (_m 2 _v3)) (_m 4 _v2)) _v6) (_n 0))) (_L (_le (_s (_s (_a (_a (_m (-1) _v3) _v4) _v10) (_m 1 _v6)) (_m 1 _v9)) (_n 0)))) (_B 29 (_L (_le (_a (_a (_s (_s _v3 (_m 1 _v4)) (_m 1 _v10)) _v6) _v9) (_n 0))) (_B 30 (_L (_le (_s (_a (_m (-1) _v12) (_m 2 _v22)) (_m 1 _v10)) (_n 0))) (_L (_le (_a (_a (_m (-1) _v4) _v14) (_m 2 _v15)) (_n 0))))))) (_B 36 (_B 33 (_B 32 (_L (_le (_s (_s _v4 (_m 1 _v14)) (_m 2 _v15)) (_n 0))) (_L (_le (_s (_s (_a _v8 _v13) (_m 2 _v14)) (_m 1 _v16)) (_n 0)))) (_B 34 (_L (_le (_a (_a (_s (_m (-1) _v8) (_m 1 _v13)) (_m 2 _v14)) _v16) (_n 0))) (_B 35 (_L (_le (_s (_s (_s (_m 4 _v25) (_m 1 _v5)) (_m 1 _v18)) (_m 1 _v10)) (_n 0))) (_L (_le (_s _v7 (_m 1 _v4)) (_n 0)))))) (_B 39 (_B 37 (_L (_le (_m (-1) _v8) (_n 0))) (_B 38 (_L (_le (_s (_m (-1) _v0) (_m 1 _v14)) (_n 0))) (_L (_le (_a (_g (_n 1)) _v16) (_n 0))))) (_B 40 (_L (_le (_s (_s (_g (_n 1)) (_m 1 _v17)) (_m 1 _v15)) (_n 0))) (_B 41 (_L (_le _v9 (_n 0))) (_L (_le (_m (-1) _v9) (_n 0))))))))) (_B 63 (_B 52 (_B 47 (_B 44 (_B 43 (_L (_le (_s _v1 (_m 1 _v0)) (_n 0))) (_L (_le (_m (-1) _v2) (_n 0)))) (_B 45 (_L (_le (_m (-1) _v5) (_n 0))) (_B 46 (_L (_le (_a (_s (_m (-2) _v19) (_m 1 _v5)) _v4) (_n 0))) (_L (_le (_s (_a (_m 2 _v19) _v5) (_m 1 _v4)) (_n 0)))))) (_B 49 (_B 48 (_L (_le (_m (-1) _v4) (_n 0))) (_L (_le (_s (_m (-1) _v0) (_m 1 _v3)) (_n 0)))) (_B 50 (_L (_le (_m (-1) _v9) (_n 0))) (_B 51 (_L (_le (_a (_m (-16) _v20) _v7) (_n 0))) (_L (_le (_s (_m 16 _v20) (_m 1 _v7)) (_n 0))))))) (_B 57 (_B 54 (_B 53 (_L (_le (_a (_m (-16) _v21) _v9) (_n 0))) (_L (_le (_s (_m 16 _v21) (_m 1 _v9)) (_n 0)))) (_B 55 (_L (_le (_s (_m (-1) _v0) (_m 1 _v13)) (_n 0))) (_B 56 (_L (_le (_m (-1) _v15) (_n 0))) (_L (_le (_m (-1) _v16) (_n 0)))))) (_B 60 (_B 58 (_L (_le (_s (_a (_m (-2) _v24) _v13) (_m 1 _v6)) (_n 0))) (_B 59 (_L (_le (_a (_s (_m 2 _v24) (_m 1 _v13)) _v6) (_n 0))) (_L (_le (_s _v17 (_m 2 _v27)) (_n 0))))) (_B 61 (_L (_le (_a (_m (-1) _v17) (_m 2 _v27)) (_n 0))) (_B 62 (_L (_le (_s (_n 4) (_m 1 _v7)) (_n 0))) (_L (_le (_a (_s (_m (-1) _v0) (_m 2 _v4)) _v6) (_n 0)))))))) (_B 74 (_B 68 (_B 65 (_B 64 (_L (_al (_bo (_le (_a (_a (_s (_a (_a (_s (_s (_s (_a _v12 _v10) _v9) _v8) (_m 2 _v7)) _v6) _v4) (_m 4 _v15)) _v5) _v16) (_n 0)) (_bo (_p (_a (_a (_s (_a (_a (_s (_s (_s (_a _v12 _v10) _v9) _v8) (_m 2 _v7)) _v6) _v4) (_m 4 _v15)) _v5) _v16)) (_le (_s (_s (_a _v12 _v10) _v17) _v7) (_n 0)))) (_al (_bo (_le (_s (_s (_a _v12 _v10) _v17) _v7) (_n 0)) (_bo (_p (_s (_s (_a _v12 _v10) _v17) _v7)) (_le (_a (_a (_s (_a (_a (_s (_s (_s (_a _v12 _v10) _v9) _v8) (_m 2 _v7)) _v6) _v4) (_m 4 _v15)) _v5) _v16) (_n 0)))) (_bo (_le (_s (_a (_a (_s (_a (_a (_s (_s _v17 _v8) _v7) _v6) _v4) (_m 4 _v15)) _v5) _v16) _v9) (_n 0)) (_bo (_p (_s (_a (_a (_s (_a (_a (_s (_s _v17 _v8) _v7) _v6) _v4) (_m 4 _v15)) _v5) _v16) _v9)) (_p (_a (_a (_s (_a (_a (_s (_s (_s (_a _v12 _v10) _v9) _v8) (_m 2 _v7)) _v6) _v4) (_m 4 _v15)) _v5) _v16))))))) (_L (_le (_n 16) _v7))) (_B 66 (_L (_le _v2 _v5)) (_B 67 (_L (_al (_le (_s (_a _v8 (_m 2 _v7)) (_m 2 _v6)) _v3) (_le (_s _v4 (_m 2 _v6)) (_m 2 _v3)))) (_L (_al (_le _v6 (_a _v4 _v0)) (_al (_le (_a (_m 2 _v6) _v5) (_a (_a _v4 (_m 2 _v7)) (_m 2 _v0))) (_le (_a (_m 10 _v6) (_m 4 _v5)) (_a (_a (_a (_m 8 _v4) (_m 8 _v7)) (_m 10 _v0)) (_n 4))))))))) (_B 71 (_B 69 (_L (_al (_le _v10 (_g (_n 1))) (_al (_le (_n 1) _v10) (_le (_m 4 _v26) (_a _v5 _v18))))) (_B 70 (_L (_al (_le _v15 (_n 0)) (_al (_le _v7 _v15) (_al (_le _v15 (_m 2 _v28)) (_le (_a (_a _v17 _v15) (_n 1)) (_n 0)))))) (_L (_al (_le (_n 1) _v5) (_al (_le (_n 1) _v8) (_al (_le (_m 2 _v7) _v4) (_al (_le _v4 _v3) (_al (_le (_s _v4 _v3) (_m 2 _v23)) (_le (_n 2) _v13))))))))) (_B 72 (_L (_al (_le (_m 2 _v7) (_a _v6 _v4)) (_le (_m 2 _v7) (_a _v4 _v0)))) (_B 73 (_L (_al (_le (_m 5 _v7) (_m 4 _v4)) (_le (_m 2 _v7) (_a _v6 _v4)))) (_L (_al (_le _v6 (_a _v4 _v0)) (_bo (_le _v6 (_s (_a (_m 2 _v7) _v8) _v4)) (_le (_s (_a (_m 2 _v7) _v8) _v4) _v6)))))))) (_B 79 (_B 76 (_B 75 (_L _0) (_L _0)) (_B 77 (_L _0) (_B 78 (_L _0) (_L _0)))) (_B 82 (_B 80 (_L _0) (_B 81 (_L _0) (_L _0))) (_B 83 (_L _0) (_B 84 (_L _0) (_L _0)))))))) (_J 66 (_J 63 (_J 72 (_V 17 0x35db80f28057f083c8029f630f0015fc203a2035db80e841aedc039f0218b80e740d76e039b03cbe00e680d99403990e2db20e600f2f803971a5e020e595180295a914057f080e340862e0387) (_C 19 7 (_V 5 0x24c0140012d01230119) (_C 5 0 (_V 14 0xa3df83cd01aedc0f20059d983c18f430b02dcd02a30266100e8804f7e039d01d2040e68074810397017da40e58226029507140266100e3404f7e0387) (_C 3 8 (_V 17 0x22dbe0f3bf1a82cc013df80f282a0c2c8b5600b0222e02a2013df80e8409efc039f013df80e6c056cec39a0a830a64056cec3974d0f0a5867202953a1488b80a35f8d4280) (_C 2 0 (_V 17 0x8f4f334e3b48073f32236d2207200e1e3a1d071c3a1a33193a177e1601156d0d3a07) (_C 19 8 (_C 22 3 (_V 13 0x4510a50074f03480640052d0229021c011a0519031801170207) (_J 73 (_C 20 1 (_V 20 0x7e002d201520b440f802cc01570b0454fc07e02b2a92801470a885480a87ab876506e9869d862985c0820296031501470a34141c07c0280) (_V 6 0x10520250012d012301190102)) (_C 20 1 (_V 20 0x7e002d301520b440f802cc01570b0454fc07e02b2a92801470a885480a87ab876506e9869d862985c0820296031501470a34141c07c0280) (_V 6 0x10530250012d012301190102)))) (_V 18 0x3250014e54482b41073f6d2207200e1e3a1d071c531a45195317331601156d0d3a071900))))))) (_J 63 (_J 72 (_V 21 0x864a6d48d9408628862715261925152401470a8854810c784c76186eb46ab86406c4298ad1703150a580c54051c28d1307) (_V 21 0x1c4a194824401c281c270726072470236d2207200e1e171d1c1b421a3a196f184217d51601156d0d1707)) (_V 21 0x2d60b2c0abc2c002a40afc0a902a802a40a9ea49aa49027842a3073d0a89dc83b87a34740b5829b03e50a68103029909530a600f9429711900a5844541cf428d8d07))) (_J 63 (_J 72 (_V 17 0x35db80f28057f083c8029f630f0015fc203a2035db80e841aedc039f0218b80e740d76e039b03cbe00e680d99403990e2db20e600f2f803971a5e020e595180295a914057f080e340862e0387) (_C 0 0 (_J 73 (_C 5 0 (_V 14 0xa3df83cd5b9a0b240829d83c80167660f063d0c2c00266100e8804f7e039d01d2040e6807481039701220a0e58226029507140266100e3404f7e0387) (_C 19 7 (_V 5 0x24e0140012d01230119) (_C 3 8 (_V 17 0x22dbe0f3ff1a82ce013df80f282a0c2c8b5600b0222e02a2013df80e8409efc039f013df80e6c056cec39a0a830a64056cec3974d0f0a5867202953a1488b80a35f8d4280) (_C 2 0 (_V 17 0x8f50334f19495448073f6d2207200e1e3a1d071c3a1a33193a17651601156d0d3a07) (_C 12 (-1) (_C 19 8 (_C 22 3 (_V 13 0x4530a520450034c03480640052d0229021c011a051901170207) (_C 20 1 (_V 20 0x7e002d401520b4c0f802ce01570b0454fc07e02b2a92801470a885480a87ab876506e9869d862985c0820296031501470a34141c07c0280) (_V 6 0x10540252012d012301190102))) (_V 18 0x3252014f5448073f6d2207200e1e3a1d071c531a1a192b1853175e1601156d0d3a071900)) (_V 17 0x7451624ea94802400e3fda220e201c1e0e1ca71a35195218a717b5160215da0d3100)))))) (_C 5 0 (_V 14 0xa3df83ce01aedc0f20059d983c18f430b02dcd02a30266100e8804f7e039d01d2040e68074810397017da40e58226029507140266100e3404f7e0387) (_C 19 7 (_V 5 0x24f0140012d01230119) (_C 3 8 (_V 17 0x22dbe0f43f1a82cf013df80f282a0c2c8b5600b0222e02a2013df80e8409efc039f013df80e6c056cec39a0a830a64056cec3974d0f0a5867202953a1488b80a35f8d4280) (_C 2 0 (_V 17 0x8f5133503b48073f32236d2207200e1e3a1d071c3a1a33193a177e1601156d0d3a07) (_C 19 8 (_C 22 3 (_V 13 0x4530a520451034c03480640052d0229021c011a051901170207) (_C 20 1 (_V 20 0x7e002d401520b4c0f802cf01570b0454fc07e02b2a92801470a885480a87ab876506e9869d862985c0820296031501470a34141c07c0280) (_V 6 0x10540252012d012301190102))) (_V 18 0x325201505448073f6d2207200e1e3a1d071c531a1a192b1853175e1601156d0d3a071900))))))) (_V 17 0x1a5e020f300d76e03ca013fa10f0015fc203a3057f080e880d76e03a106bb700e7c0862e039d035db80e6c0f2f8039a0366500e6438b6c839803cbe00e5d5180295a914057f080e340862e0387))) (_J 63 (_J 72 (_V 21 0x864a6d48d9408628862715261925152401470a8854810c784c76186eb46ab86406c4298ad1703150a580c54051c28d1307) (_V 21 0x1c4a194824401c281c270726072470236d2207200e1e171d1c1b421a3a196f184217d51601156d0d1707)) (_V 21 0x2d60b2c0abc2c002a40afc0a902a802a40a9ea49aa49027842a3073d0a89dc83b87a34740b5829b03e50a68103029909530a600f9429711900a5844541cf428d8d07)))) 74 ⟨⟨⟨⟨⟨⟨dq0Lo,dq0Hi⟩,⟨dq1Lo,⟨dq1Hi,dq2Lo⟩⟩⟩,⟨⟨dq2Hi,dq3Lo⟩,⟨dq3Hi,⟨dq4Lo,dq4Hi⟩⟩⟩⟩,⟨⟨⟨dq5Lo,dq5Hi⟩,⟨dq6Lo,⟨dq6Hi,dq7Lo⟩⟩⟩,⟨⟨dq7Hi,⟨dq8Lo,dq8Hi⟩⟩,⟨dq9Lo,⟨dq9Hi,oldv⟩⟩⟩⟩⟩,⟨⟨⟨⟨badv,iiv⟩,⟨bnv,⟨ivv,euv⟩⟩⟩,⟨⟨sov,ordv.1⟩,⟨ordv.2,⟨lov,rtv.1⟩⟩⟩⟩,⟨⟨⟨rtv.2,factorv.1⟩,⟨factorv.2,⟨twv,far0v⟩⟩⟩,⟨⟨anv,⟨tlv,yn₁v⟩⟩,⟨qlov,⟨zzv.1,zzv.2⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨biv,vnv⟩,⟨env,⟨erv.1,erv.2⟩⟩⟩,⟨⟨rnv,kiv⟩,⟨znv,⟨gdv.1,gdv.2⟩⟩⟩⟩,⟨⟨⟨zdv.1,zdv.2⟩,⟨mlv,⟨xxv,yn₀v⟩⟩⟩,⟨⟨parv.1,⟨parv.2,qhv.1⟩⟩,⟨qhv.2,⟨gev,far4v⟩⟩⟩⟩⟩,⟨⟨⟨⟨qrelX,geX⟩,⟨veX,⟨msX,maX⟩⟩⟩,⟨⟨nwX,⟨qoddX,specialX⟩⟩,⟨far1X,⟨far2X,far3X⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem qnH {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ} (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0) (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn) (special:0 < g->e=0->a=0->r < 2*g->k < r->(r-k) % 2=1->2<=m) (par:(m-w) % 2=0) (tw: -((e+u) % 4)<=feeY) (nw:u=0->4*((e+n) / 4)<=e+feeY) (old:0<=29200*i-36542*v+16200*k+16200*r-7400*e-2800*w-15425*g+4400*D-2200*m+11800*feeY) (an:0<=a) (zn:0<=z) (lo: -(u % 2)<=D) (ii:0<=i) (bi:b<=i) (bn:0<=b) (vn:0<=v) (iv:i+v<=1) (en:0<=e) (eu:e<=1) (er:(r-e) % 2=0) (rn:0<=r) (ki: -i<=k) (so:4*v-3*i+b<=2*k-w) (gd:16∣g) (zd:16∣z) (ms:a+2*g-2*w<=k\/r-2*w<=2*k) (mt:g=0->v=1->k=1-2*w\/2+r-2*w<=2*k) (mz:g=0->r=1->w=1->False) (ma:w<=r+i\/2*w+e<=r+2*g+2*i\/10*w+4*e<=8*r+8*g+10*i+4) (ord:u=z+k-r+w) (qh:H % 2=0) (qlo: -xx0-1<=H) (qodd:0 < xx0->xx0 < g->xx0 % 2=1->H=-xx0-1) (qrel:D+u=z+a+2*g-w-r+4*xx0-e-yn/\D+u<=H+g\/H+g=D+u/\D+u<=z+a+2*g-w-r+4*xx0-e-yn\/H+g=z+a+2*g-w-r+4*xx0-e-yn/\z+a+2*g-w-r+4*xx0-e-yn<=D+u) (ge:4<=g) (zz:z=0) (ve:v=1->e=1) (near:k=r-w/\g<=r+i+D/\(v=1->2<=r)/\u=0/\0 < n/\(a+2*g<=n+r+w\/2*g<=2*n+i+r)):0<=300*i-375*v+160*k+123*r-58*e-13*w-154*g+51*D-7*m+109*feeY:=by
 by_contra! bad
 let dq0:ℤ:=(-1*e+r)/2
 have dq0Lo:2*dq0+e-1*r<=0:=by unfold dq0;omega
 have dq0Hi: -1-2*dq0-1*e+r<=0:=by unfold dq0;omega
 let dq1:ℤ:=(g)/16
 have dq1Lo:16*dq1-1*g<=0:=by unfold dq1;omega
 have dq1Hi: -15-16*dq1+g<=0:=by unfold dq1;omega
 let dq2:ℤ:=(z)/16
 have dq2Lo:16*dq2-1*z<=0:=by unfold dq2;omega
 have dq2Hi: -15-16*dq2+z<=0:=by unfold dq2;omega
 let dq3:ℤ:=(u)/2
 have dq3Lo:2*dq3-1*u<=0:=by unfold dq3;omega
 have dq3Hi: -1-2*dq3+u<=0:=by unfold dq3;omega
 let dq4:ℤ:=(-1*k+r)/2
 have dq4Lo:2*dq4+k-1*r<=0:=by unfold dq4;omega
 have dq4Hi: -1-2*dq4-1*k+r<=0:=by unfold dq4;omega
 let dq5:ℤ:=(m-1*w)/2
 have dq5Lo:2*dq5-1*m+w<=0:=by unfold dq5;omega
 have dq5Hi: -1-2*dq5+m-1*w<=0:=by unfold dq5;omega
 let dq6:ℤ:=(e+u)/4
 have dq6Lo:4*dq6-1*e-1*u<=0:=by unfold dq6;omega
 have dq6Hi: -3-4*dq6+e+u<=0:=by unfold dq6;omega
 let dq7:ℤ:=(e+n)/4
 have dq7Lo:4*dq7-1*e-1*n<=0:=by unfold dq7;omega
 have dq7Hi: -3-4*dq7+e+n<=0:=by unfold dq7;omega
 let dq8:ℤ:=(H)/2
 have dq8Lo: -1*H+2*dq8<=0:=by unfold dq8;omega
 have dq8Hi: -1+H-2*dq8<=0:=by unfold dq8;omega
 let dq9:ℤ:=(xx0)/2
 have dq9Lo:2*dq9-1*xx0<=0:=by unfold dq9;omega
 have dq9Hi: -1-2*dq9+xx0<=0:=by unfold dq9;omega
 obtain ⟨jk6,near1,near2,near3,near4,near5⟩:=near
 have oldv: -4400*D+7400*e-11800*feeY+15425*g-29200*i-16200*k+2200*m-16200*r+36542*v+2800*w<=0:=by omega
 have badv:1+51*D-58*e+109*feeY-154*g+300*i+160*k-7*m+123*r-375*v-13*w<=0:=by omega
 have iiv: -1*i<=0:=by clear*-ii;omega
 have bnv: -1*b<=0:=by clear*-bn;omega
 have ivv: -1+i+v<=0:=by clear*-iv;omega
 have euv: -1+e<=0:=by clear*-eu;omega
 have sov:b-3*i-2*k+4*v+w<=0:=by clear*-so;omega
 have anv: -1*a<=0:=by clear*-an;omega
 have ordv: -1*k+r+u-1*w-1*z<=0/\k-1*r-1*u+w+z<=0:=by clear*-ord;omega
 have rtv: -1*r+t+2*xx0<=0/\r-1*t-2*xx0<=0:=by clear*-rt;omega
 have xxv: -1*xx0<=0:=by clear*-xx;omega
 have yn₁v: -1+yn<=0:=by clear*-yn₁;omega
 have factorv:a+m-2*t-1*yn<=0/\-1*a-1*m+2*t+yn<=0:=by clear*-factor;omega
 have twv:4*dq6-1*e-1*feeY-1*u<=0:=by clear*-tw;omega
 have near0v:k-1*r+w<=0/\-1*k+r-1*w<=0:=by clear*-jk6;omega
 have biv:b-1*i<=0:=by clear*-bi;omega
 have vnv: -1*v<=0:=by clear*-vn;omega
 have env: -1*e<=0:=by clear*-en;omega
 have erv: -2*dq0-1*e+r<=0/\2*dq0+e-1*r<=0:=by clear*-er;omega
 have rnv: -1*r<=0:=by clear*-rn;omega
 have kiv: -1*i-1*k<=0:=by clear*-ki;omega
 have znv: -1*z<=0:=by clear*-zn;omega
 have gdv: -16*dq1+g<=0/\16*dq1-1*g<=0:=by clear*-gd;omega
 have zdv: -16*dq2+z<=0/\16*dq2-1*z<=0:=by clear*-zd;omega
 have lov: -1*D+2*dq3-1*u<=0:=by clear*-lo;omega
 have mlv: -1*i-1*m<=0:=by clear*-ml;omega
 have tlv: -1*i-1*t<=0:=by clear*-tl;omega
 have yn₀v: -1*yn<=0:=by clear*-yn₀;omega
 have parv: -2*dq5+m-1*w<=0/\2*dq5-1*m+w<=0:=by clear*-par;omega
 have nwv:1+u<=0\/1-1*u<=0\/4*dq7-1*e-1*feeY<=0:=by clear*-nw;omega
 have qhv:H-2*dq8<=0/\-1*H+2*dq8<=0:=by clear*-qh;omega
 have qlov: -1-1*H-1*xx0<=0:=by clear*-qlo;omega
 have gev:4-1*g<=0:=by clear*-ge;omega
 have zzv:z<=0/\-1*z<=0:=by clear*-zz;omega
 have near1v: -1*D+g-1*i-1*r<=0:=by clear*-near1;omega
 have near3v:u<=0/\-1*u<=0:=by clear*-near3;omega
 have near4v:1-1*n<=0:=by clear*-near4;omega
 have near5v:a+2*g-1*n-1*r-1*w<=0\/2*g-1*i-2*n-1*r<=0:=by clear*-near5;omega
 have qrelX:D+u-z-a-2*g+w+r-4*xx0+e+yn<=0/\0<=D+u-z-a-2*g+w+r-4*xx0+e+yn/\D+u-H-g<=0\/D+u-H-g<=0/\0<=D+u-H-g/\D+u-z-a-2*g+w+r-4*xx0+e+yn<=0\/H-a-g+w+r-4*xx0+e+yn-z<=0/\0<=H-a-g+w+r-4*xx0+e+yn-z/\0<=D+u-z-a-2*g+w+r-4*xx0+e+yn:=by clear*-qrel;omega
 have geX:16<=g:=by clear*-ge gd;omega
 have veX:v<=e:=by clear*-ve vn ii iv en;omega
 have msX:a+2*g-2*w<=k\/r-2*w<=2*k:=by clear*-ms;omega
 have maX:w<=r+i\/2*w+e<=r+2*g+2*i\/10*w+4*e<=8*r+8*g+10*i+4:=by clear*-ma;omega
 have nwX:u<=-1\/1<=u\/4*dq7<=e+feeY:=by clear*-nw;omega
 have qoddX:xx0<=0\/g<=xx0\/xx0<=2*dq9\/H+xx0+1<=0:=by clear*-qodd;omega
 have specialX:1<=e\/1<=a\/2*g<=r\/r<=k\/r-k<=2*dq4\/2<=m:=by clear*-en an ge special;omega
 have near2X:2*v<=r:=by clear*-vn ii iv rn near2;omega
 exact _go 120 (_B 14 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L b) (_L v))) (_B 5 (_B 4 (_L k) (_L r)) (_B 6 (_L e) (_L w)))) (_B 10 (_B 8 (_L g) (_B 9 (_L a) (_L z))) (_B 12 (_B 11 (_L u) (_L n)) (_B 13 (_L D) (_L m))))) (_B 21 (_B 17 (_B 15 (_L t) (_B 16 (_L xx0) (_L yn))) (_B 19 (_B 18 (_L H) (_L feeY)) (_B 20 (_L dq0) (_L dq1)))) (_B 25 (_B 23 (_B 22 (_L dq2) (_L dq3)) (_B 24 (_L dq4) (_L dq5))) (_B 27 (_B 26 (_L dq6) (_L dq7)) (_B 28 (_L dq8) (_L dq9)))))) (_B 49 (_B 24 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_s (_a (_m 2 _v19) _v5) (_m 1 _v4)) (_n 0))) (_B 2 (_L (_le (_a (_s (_s (_g (_n 1)) (_m 2 _v19)) (_m 1 _v5)) _v4) (_n 0))) (_L (_le (_s (_m 16 _v20) (_m 1 _v7)) (_n 0))))) (_B 4 (_L (_le (_a (_s (_g (_n 15)) (_m 16 _v20)) _v7) (_n 0))) (_B 5 (_L (_le (_s (_m 16 _v21) (_m 1 _v9)) (_n 0))) (_L (_le (_a (_s (_g (_n 15)) (_m 16 _v21)) _v9) (_n 0)))))) (_B 9 (_B 7 (_L (_le (_s (_m 2 _v22) (_m 1 _v10)) (_n 0))) (_B 8 (_L (_le (_a (_s (_g (_n 1)) (_m 2 _v22)) _v10) (_n 0))) (_L (_le (_s (_a (_m 2 _v23) _v3) (_m 1 _v4)) (_n 0))))) (_B 10 (_L (_le (_a (_s (_s (_g (_n 1)) (_m 2 _v23)) (_m 1 _v3)) _v4) (_n 0))) (_B 11 (_L (_le (_a (_s (_m 2 _v24) (_m 1 _v13)) _v6) (_n 0))) (_L (_le (_s (_a (_s (_g (_n 1)) (_m 2 _v24)) _v13) (_m 1 _v6)) (_n 0))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_s (_s (_m 4 _v25) (_m 1 _v5)) (_m 1 _v10)) (_n 0))) (_B 14 (_L (_le (_a (_a (_s (_g (_n 3)) (_m 4 _v25)) _v5) _v10) (_n 0))) (_L (_le (_s (_s (_m 4 _v26) (_m 1 _v5)) (_m 1 _v11)) (_n 0))))) (_B 16 (_L (_le (_a (_a (_s (_g (_n 3)) (_m 4 _v26)) _v5) _v11) (_n 0))) (_B 17 (_L (_le (_a (_m (-1) _v17) (_m 2 _v27)) (_n 0))) (_L (_le (_s (_a (_g (_n 1)) _v17) (_m 2 _v27)) (_n 0)))))) (_B 21 (_B 19 (_L (_le (_s (_m 2 _v28) (_m 1 _v15)) (_n 0))) (_B 20 (_L (_le (_a (_s (_g (_n 1)) (_m 2 _v28)) _v15) (_n 0))) (_L (_le (_a (_a (_s (_a (_s (_s (_a (_s (_a (_m (-4400) _v12) (_m 7400 _v5)) (_m 11800 _v18)) (_m 15425 _v7)) (_m 29200 _v0)) (_m 16200 _v3)) (_m 2200 _v13)) (_m 16200 _v4)) (_m 36542 _v2)) (_m 2800 _v6)) (_n 0))))) (_B 22 (_L (_le (_s (_s (_a (_s (_a (_a (_s (_a (_s (_a (_n 1) (_m 51 _v12)) (_m 58 _v5)) (_m 109 _v18)) (_m 154 _v7)) (_m 300 _v0)) (_m 160 _v3)) (_m 7 _v13)) (_m 123 _v4)) (_m 375 _v2)) (_m 13 _v6)) (_n 0))) (_B 23 (_L (_le (_m (-1) _v0) (_n 0))) (_L (_le (_m (-1) _v1) (_n 0)))))))) (_B 36 (_B 30 (_B 27 (_B 25 (_L (_le (_a (_a (_g (_n 1)) _v0) _v2) (_n 0))) (_B 26 (_L (_le (_a (_g (_n 1)) _v5) (_n 0))) (_L (_le (_a (_a (_s (_s _v1 (_m 3 _v0)) (_m 2 _v3)) (_m 4 _v2)) _v6) (_n 0))))) (_B 28 (_L (_le (_m (-1) _v8) (_n 0))) (_B 29 (_L (_le (_s (_s (_a (_a (_m (-1) _v3) _v4) _v10) (_m 1 _v6)) (_m 1 _v9)) (_n 0))) (_L (_le (_a (_a (_s (_s _v3 (_m 1 _v4)) (_m 1 _v10)) _v6) _v9) (_n 0)))))) (_B 33 (_B 31 (_L (_le (_a (_a (_m (-1) _v4) _v14) (_m 2 _v15)) (_n 0))) (_B 32 (_L (_le (_s (_s _v4 (_m 1 _v14)) (_m 2 _v15)) (_n 0))) (_L (_le (_m (-1) _v15) (_n 0))))) (_B 34 (_L (_le (_a (_g (_n 1)) _v16) (_n 0))) (_B 35 (_L (_le (_s (_s (_a _v8 _v13) (_m 2 _v14)) (_m 1 _v16)) (_n 0))) (_L (_le (_a (_a (_s (_m (-1) _v8) (_m 1 _v13)) (_m 2 _v14)) _v16) (_n 0))))))) (_B 42 (_B 39 (_B 37 (_L (_le (_s (_s (_s (_m 4 _v25) (_m 1 _v5)) (_m 1 _v18)) (_m 1 _v10)) (_n 0))) (_B 38 (_L (_le (_a (_s _v3 (_m 1 _v4)) _v6) (_n 0))) (_L (_le (_s (_a (_m (-1) _v3) _v4) (_m 1 _v6)) (_n 0))))) (_B 40 (_L (_le (_s _v1 (_m 1 _v0)) (_n 0))) (_B 41 (_L (_le (_m (-1) _v2) (_n 0))) (_L (_le (_m (-1) _v5) (_n 0)))))) (_B 45 (_B 43 (_L (_le (_a (_s (_m (-2) _v19) (_m 1 _v5)) _v4) (_n 0))) (_B 44 (_L (_le (_s (_a (_m 2 _v19) _v5) (_m 1 _v4)) (_n 0))) (_L (_le (_m (-1) _v4) (_n 0))))) (_B 47 (_B 46 (_L (_le (_s (_m (-1) _v0) (_m 1 _v3)) (_n 0))) (_L (_le (_m (-1) _v9) (_n 0)))) (_B 48 (_L (_le (_a (_m (-16) _v20) _v7) (_n 0))) (_L (_le (_s (_m 16 _v20) (_m 1 _v7)) (_n 0))))))))) (_B 73 (_B 61 (_B 55 (_B 52 (_B 50 (_L (_le (_a (_m (-16) _v21) _v9) (_n 0))) (_B 51 (_L (_le (_s (_m 16 _v21) (_m 1 _v9)) (_n 0))) (_L (_le (_s (_a (_m (-1) _v12) (_m 2 _v22)) (_m 1 _v10)) (_n 0))))) (_B 53 (_L (_le (_s (_m (-1) _v0) (_m 1 _v13)) (_n 0))) (_B 54 (_L (_le (_s (_m (-1) _v0) (_m 1 _v14)) (_n 0))) (_L (_le (_m (-1) _v16) (_n 0)))))) (_B 58 (_B 56 (_L (_le (_s (_a (_m (-2) _v24) _v13) (_m 1 _v6)) (_n 0))) (_B 57 (_L (_le (_a (_s (_m 2 _v24) (_m 1 _v13)) _v6) (_n 0))) (_L (_al (_le (_a (_n 1) _v10) (_n 0)) (_al (_le (_s (_n 1) (_m 1 _v10)) (_n 0)) (_le (_s (_s (_m 4 _v26) (_m 1 _v5)) (_m 1 _v18)) (_n 0))))))) (_B 59 (_L (_le (_s _v17 (_m 2 _v27)) (_n 0))) (_B 60 (_L (_le (_a (_m (-1) _v17) (_m 2 _v27)) (_n 0))) (_L (_le (_s (_s (_g (_n 1)) (_m 1 _v17)) (_m 1 _v15)) (_n 0))))))) (_B 67 (_B 64 (_B 62 (_L (_le (_s (_n 4) (_m 1 _v7)) (_n 0))) (_B 63 (_L (_le _v9 (_n 0))) (_L (_le (_m (-1) _v9) (_n 0))))) (_B 65 (_L (_le (_s (_s (_a (_m (-1) _v12) _v7) (_m 1 _v0)) (_m 1 _v4)) (_n 0))) (_B 66 (_L (_le _v10 (_n 0))) (_L (_le (_m (-1) _v10) (_n 0)))))) (_B 70 (_B 68 (_L (_le (_s (_n 1) (_m 1 _v11)) (_n 0))) (_B 69 (_L (_al (_le (_s (_s (_s (_a _v8 (_m 2 _v7)) (_m 1 _v11)) (_m 1 _v4)) (_m 1 _v6)) (_n 0)) (_le (_s (_s (_s (_m 2 _v7) (_m 1 _v0)) (_m 2 _v11)) (_m 1 _v4)) (_n 0)))) (_L (_al (_bo (_le (_a (_a (_s (_a (_a (_s (_s (_s (_a _v12 _v10) _v9) _v8) (_m 2 _v7)) _v6) _v4) (_m 4 _v15)) _v5) _v16) (_n 0)) (_bo (_p (_a (_a (_s (_a (_a (_s (_s (_s (_a _v12 _v10) _v9) _v8) (_m 2 _v7)) _v6) _v4) (_m 4 _v15)) _v5) _v16)) (_le (_s (_s (_a _v12 _v10) _v17) _v7) (_n 0)))) (_al (_bo (_le (_s (_s (_a _v12 _v10) _v17) _v7) (_n 0)) (_bo (_p (_s (_s (_a _v12 _v10) _v17) _v7)) (_le (_a (_a (_s (_a (_a (_s (_s (_s (_a _v12 _v10) _v9) _v8) (_m 2 _v7)) _v6) _v4) (_m 4 _v15)) _v5) _v16) (_n 0)))) (_bo (_le (_s (_a (_a (_s (_a (_a (_s (_s _v17 _v8) _v7) _v6) _v4) (_m 4 _v15)) _v5) _v16) _v9) (_n 0)) (_bo (_p (_s (_a (_a (_s (_a (_a (_s (_s _v17 _v8) _v7) _v6) _v4) (_m 4 _v15)) _v5) _v16) _v9)) (_p (_a (_a (_s (_a (_a (_s (_s (_s (_a _v12 _v10) _v9) _v8) (_m 2 _v7)) _v6) _v4) (_m 4 _v15)) _v5) _v16))))))))) (_B 71 (_L (_le (_n 16) _v7)) (_B 72 (_L (_le _v2 _v5)) (_L (_al (_le (_s (_a _v8 (_m 2 _v7)) (_m 2 _v6)) _v3) (_le (_s _v4 (_m 2 _v6)) (_m 2 _v3))))))))) (_B 85 (_B 79 (_B 76 (_B 74 (_L (_al (_le _v6 (_a _v4 _v0)) (_al (_le (_a (_m 2 _v6) _v5) (_a (_a _v4 (_m 2 _v7)) (_m 2 _v0))) (_le (_a (_m 10 _v6) (_m 4 _v5)) (_a (_a (_a (_m 8 _v4) (_m 8 _v7)) (_m 10 _v0)) (_n 4)))))) (_B 75 (_L (_al (_le _v10 (_g (_n 1))) (_al (_le (_n 1) _v10) (_le (_m 4 _v26) (_a _v5 _v18))))) (_L (_al (_le _v15 (_n 0)) (_al (_le _v7 _v15) (_al (_le _v15 (_m 2 _v28)) (_le (_a (_a _v17 _v15) (_n 1)) (_n 0)))))))) (_B 77 (_L (_al (_le (_n 1) _v5) (_al (_le (_n 1) _v8) (_al (_le (_m 2 _v7) _v4) (_al (_le _v4 _v3) (_al (_le (_s _v4 _v3) (_m 2 _v23)) (_le (_n 2) _v13))))))) (_B 78 (_L (_le (_m 2 _v2) _v4)) (_L _0)))) (_B 82 (_B 80 (_L _0) (_B 81 (_L _0) (_L _0))) (_B 83 (_L _0) (_B 84 (_L _0) (_L _0))))) (_B 91 (_B 88 (_B 86 (_L _0) (_B 87 (_L _0) (_L _0))) (_B 89 (_L _0) (_B 90 (_L _0) (_L _0)))) (_B 94 (_B 92 (_L _0) (_B 93 (_L _0) (_L _0))) (_B 96 (_B 95 (_L _0) (_L _0)) (_B 97 (_L _0) (_L _0)))))))) (_J 68 (_J 74 (_Z 66 74) (_J 74 (_Z 65 74) (_V 16 0x998403cad4d60b1ecf9c2c6021cc80f1125202c3013df80ecd25202a5021cc80e6c07daa039a01fcee0e6407daa0397010fb80e58226029507140266100e3c04f7e0387))) (_J 74 (_Z 66 74) (_J 74 (_Z 65 74) (_J 69 (_V 20 0x347602ce0121600f2b65c42c690b00b1242c02c190b00ab934c02a384a80a84084a803a09a600a7d04a029c84a80a6f642029a0121600e640632a8398d9080a5c099bc839609d80a54445004858038f) (_J 69 (_C 22 (-1) (_V 3 0x25001420107) (_C 25 (-1) (_V 4 0x45101420129010d) (_C 23 (-1) (_C 26 3 (_V 20 0x32c02d302b40b49993b69280ae02c703380b18080c2c46641663c17351a250e220e21331e0e1b36187416021504060a3c0568289) (_C 20 1 (_V 14 0x91ec403d40998400f4c1e39803d20457bb0f340998403ca013df80f00091ec43af74650ab08ca02a5038e280e6416d6e039608980a541c500f1cc0389) (_C 5 0 (_V 19 0xd455c05402b40b48051c2cdda4a60476d4466401a250e220e2138201c1e0e1b01850a580857683c05682890c02) (_C 19 (-1) (_V 4 0x256012c012a0119) (_C 2 0 (_V 20 0x2ee0b5c0a382d6d355c05402b40b4b6929b5119900689438883884e0807078386c06142960215da0f015a0a243008051c280) (_C 19 0 (_V 5 0x2580257014d012a0119) (_V 22 0xcb02d8c05402b40b49993b692804882c76d446641663c17351a250e220e21331e0e1b01cc0a600e802960215da0f015a0a2430080658280))))))) (_C 24 0 (_C 26 3 (_C 19 0 (_V 9 0x255085402460144012a012901280118020f) (_C 6 0 (_V 18 0x5a02d60cb00b50714d993b69280bb82c703380b18080c2c46641663c0e37333501400a98cc78d86488580854101828f) (_C 23 0 (_C 27 (-1) (_J 76 (_C 19 1 (_V 21 0x6580b640ad02d726100b51993817902ccda4a09900b1814bc2c46641663c1735032c0aa8689438883884cc78386c0bb829802150a5e0a3c0568289) (_V 21 0xcb02d902b40b5d993b692804882c70c466d446641663c17351a250e220e21331e0e1b01cc0a600e802960215da0f015a0a240658280)) (_J 76 (_C 24 (-1) (_V 22 0xeae0b6450582d706580b573138cd3006d02ca02440b1c611b6913310730f01d5c2b7076e0ad01e2c2a533223321661e03980a60105406d028f0a0b0a240cb0280) (_C 2 0 (_V 23 0x5dc0b680b982d90ae00b600a082d703a00b533138063c2cc01b40b2804002c6014e0b1330f818f02bc05700ae9cc98063c2a2018f0a840c7829ecc1c03620a5810540a7028f01730a280504289) (_C 19 1 (_V 12 0x85b095a0356105404460244042a0225011a05180117040f) (_V 22 0x19602db2e59053a0b5f3138cd3006d02ca05dc0b1c611b6913310730f07494cc88cc8598780e6029903d60a58105406d028f170a029d0a240cb0280)))) (_J 76 (_V 16 0x2d00b5c714c07242ccda4a03380b19b51038dd98cca095d0640bb829804d90a580857683c05a02896607) (_J 76 (_V 3 0x156014c0125) (_J 76 (_V 4 0x2570156014c0125) (_V 6 0x2570253014c013701250109)))))) (_V 19 0x665801680b5cc15419902d40e53334e6d4a01770b1c067c2c601030b10cd041cdc5094a4580454cc40081828fb4091800)) (_C 27 (-2) (_V 21 0x8380b6004c82ce028e0b289118051c2c401320b0415382bc041c0ae8094c2b5010c0a98a888a8840a9c29e2a1b015a0a68057029903620a60056829702c20a5818540a3828f) (_C 23 1 (_C 20 1 (_C 19 1 (_C 0 0 (_V 13 0x55c085b0657105404460244042a04280126011a0117040f0308) (_C 26 2 (_V 9 0x85d025b02460144012a012901280118020f) (_V 20 0x6fd1003dd145c920f71a87cc03da0773d00f6053aac03d503b9e80f381cc8c03ca1a900b1170c02c1035db80ef81a87cc3af035db80e700f1cc039a0af1a20e600f1cc039719c80a5454500ee7a039035200a3c29d560380))) (_V 20 0x16682db05940b6025982d7c45302ca0b3817d82ca544602fb0b100b282c1623703c10a98136429a5f19011e0a6013642970e1502ca0a4017d828f04b30a200b34280)) (_V 24 0x5fc02daf4595e5805e40b50314ccd39b52804ac2c7f3443341043c0637142901220121021e011b131a131701152f1001e60a3de82405fc282)) (_V 18 0x1bdb403d9027bf00f6004f7e03ce0266100f28797c2c60133080f1004f7e03c102809a0ea00921803a6026b880e6804a0603990181f00e6009ae2039708980a541c5004f7e03900266100e3c0deda0388)))))) (_C 19 (-1) (_V 4 0x255012c012a0119) (_C 20 1 (_C 2 0 (_V 16 0x875706700b5b815406d02d40e536d4a33400737672f28263c1a37193c17451601157000) (_V 15 0x595706700b5806d02d40e53704d6d4a33400737672f28263c1aa7193c1745160115)) (_C 26 7 (_C 19 0 (_V 10 0x258085720560144012a012901280118020f0202) (_C 23 0 (_V 21 0x2b40b6432c02d733800b59993b69280ae02c702030b11990598f05cd4689438883884cc78386cd861d0580854101828f015a0a240ce0282) (_C 0 0 (_V 23 0x3ed680d882d901f00b5c25002d6cc4e01b40b2804602c4cc3ecc3c2e3577261c221c21661ecc1c1c1b01770a69b06405dc297041502300a3c06c42889402) (_V 23 0x41e0b6810702d802400b5804c82ce028e0b2ac91c051c2c42641010c0af804c82bc45352a222a21991e010c0a70a86c056829a02b00a6005682970615028e0a3c90080838280)))) (_C 20 2 (_V 16 0xce00b600da02d7b2551c53874dda4a66400e37ce2f5026781af51978178a1602155900) (_C 26 11 (_V 22 0x99402d99e800b60114c0b282ce05f60b2819a02c707c50b100b282c102ca0af008de94d409c02a66022602101650a79806c0ca029a017a0a600ca02970e150f8a0a3c27a0282) (_C 20 3 (_V 16 0xce00b680da02d9b2551c53874dda4a66400e37ce2f5026781af51978178a1602155900) (_C 2 0 (_V 17 0x4382dbc05ae6551c53da4a6d4466400e375026781a011978171d160215da0f0c027300) (_C 19 0 (_V 5 0x25c025b014d012a0119) (_V 22 0x14c0b730168714d993b6928c91db510590540f998f038dcccd4cc794071e06b7061e05c04b02960215da0f0c02a600)))))))))) (_C 4 0 (_V 11 0x254025302520126012201210420021e011b010a0108) (_C 28 0 (_J 75 (_C 27 (-1) (_V 4 0x256014b013c013a) (_C 19 0 (_C 2 0 (_C 20 1 (_V 18 0xd5ac03d906be420f601776403d703bab00f581330803d305b3600f480775603ce01dd580f04d5ac2af02eec80ea812dc203a60111700e6415cd403962e180a55b4500775603900266100e280b66c0388) (_C 23 0 (_C 26 7 (_V 19 0x62b100f6c6217403d9010c0e0f600cf6203d770f80b5b9f802d460b80b4ce1f02ce247c0b2b5e802c4387c0b04067b103aa5cf80a9810902950914387c0a4006bd0038f305c0a28062174382) (_C 20 2 (_V 21 0x4d402dc051c0b6c06c42d801320b5807342d4994e01470b2a650404d42af86261522152154202a1e151bad1a01f50a66b45c05f429603159910) (_C 26 11 (_V 23 0x7ac0b747c402dc015a0b6805dc2d803620b5d995806482d4334e6d4a012c0b10cd0406c42aa0d25072207211c200e1e071b0115331002580a3eb42407c4282) (_V 22 0x905d03620b6009902d602650b5004c82ce028e0b2804d42c42641010c0af8a888a886a0815078043029c2a1b015a0a680600299015a0a5c0714296061501320a4009a828f)))) (_V 20 0x1bf3783da5fda0b600b64683d702673c0f5805b1d03d301339e0f380502083caa0410b1004ce783c1016c8d0ea80b78543a6018a3d0e6805e5c4399018a3d0e5c48a8295241401339e0e4005020838fb63a0a280df9bc388))) (_V 5 0x2580257014d012a0119)) (_C 0 0 (_C 24 3 (_C 23 0 (_C 2 0 (_V 18 0x1401f83db078e600f6826b8803d7027bf00f5804f7e03ce0266100f280ebbe03c71e5f0b1804cc203c4013df80f048ca02a505c0a80e5822602950714013df80e4009984038f03c7300e24135c40380) (_C 26 3 (_V 18 0x7240b70616c05a02da0e596656334e6d4a018f0b1c073c2c6011b0b10cd041cdc509444580454cc4008d828fb409) (_C 3 2 (_V 9 0x35d055b0358025701470126011a01170100) (_V 18 0x5a02dd305c1c59ce57cc56664eda4a674466410e372825191902ee0a60137c29602156610ce0f6700)))) (_V 19 0xaf1a20f680617843d801fd540f5c13df803d6027bf00f381330803ca3cbe0b180998403c4027bf00f041045ac3a60457bb0e680546183990457bb0e5c44c02950e14027bf00e4013308038f0578d10e23faa8280)) (_V 23 0x3b56a0f640cd1403d6019a280f3806ad603cad5ac0b100668a03be0145960e9b9ef42a2e7bd0a840e7bd03a001cf7a0e780668a039ce7bd0a6ccb8429a11300a641fab9039832e10a5c35ecd439618380a54c0500668a039001ab580e3c076ad438a)) (_V 19 0x28eac0f6269f82d7cd140b59e5f02d3668a0b39ab582ca48f30b1cd5ac2c4668a0b0645402a620080a6805921c39820080a5c18382950c14668a0a41ab5828f3cbe0a2934fc280)))) (_J 75 (_V 4 0x255014b01460113) (_J 75 (_C 27 (-1) (_V 5 0x2560255014b013c013a) (_C 19 0 (_C 2 0 (_C 20 1 (_V 18 0xd5ac03d906be420f601776403d703bab00f581330803d305b3600f480775603ce01dd580f04d5ac2af02eec80ea812dc203a60111700e6415cd403962e180a55b4500775603900266100e280b66c0388) (_C 23 0 (_C 26 7 (_V 19 0x62b100f6c6217403d9010c0e0f600cf6203d770f80b5b9f802d460b80b4ce1f02ce247c0b2b5e802c4387c0b04067b103aa5cf80a9810902950914387c0a4006bd0038f305c0a28062174382) (_C 20 2 (_V 22 0x4d402dc051c0b6c06c42d801320b5807342d4994e01470b284d0618f804d42af1522152154202a1e861c151bad1a01f50a66b45c05f429603159910) (_C 26 11 (_V 23 0x7ac0b747c402dc015a0b6805dc2d803620b5d995806482d4334e6d4a012c0b10cd0406c42aa0d25072207211c200e1e071b0115331002580a3eb42407c4282) (_V 21 0x905d03620b6009902d602650b5004c82ce028e0b2804d42c401320b0404302a62a222a21a820541e2a1b015a0a680600299015a0a5c0714296061501320a4009a828f)))) (_V 20 0x1bf3783da5fda0b600b64683d702673c0f5805b1d03d301339e0f380502083caa0410b1004ce783c1016c8d0ea80b78543a6018a3d0e6805e5c4399018a3d0e5c48a8295241401339e0e4005020838fb63a0a280df9bc388))) (_V 5 0x2580257014d012a0119)) (_C 0 0 (_C 24 3 (_C 23 0 (_C 2 0 (_V 18 0x1401f83db078e600f6826b8803d7027bf00f5804f7e03ce0266100f280ebbe03c71e5f0b1804cc203c4013df80f048ca02a505c0a80e5822602950714013df80e4009984038f03c7300e24135c40380) (_C 26 3 (_V 18 0x7240b70616c05a02da0e596656334e6d4a018f0b1c073c2c6011b0b10cd041cdc509444580454cc4008d828fb409) (_C 3 2 (_V 9 0x35d055b0358025701470126011a01170100) (_V 18 0x1680b74c1707167395f3159993b69280bb82c7674466410e37282503070a6407c429602156610ce0f6700)))) (_V 19 0xaf1a20f680617843d801fd540f5c13df803d6027bf00f381330803ca3cbe0b180998403c4027bf00f041045ac3a60457bb0e680546183990457bb0e5c44c02950e14027bf00e4013308038f0578d10e23faa8280)) (_V 22 0xed5a83d90334500f580668a03ce01ab580f2b56b02c4019a280f040b7ef83a6e7bd0a8b9ef42a1039ef40e80073de839ee7bd0a6ccb8429a11300a641fab9039832e10a5c35ecd439618380a54c0500668a039001ab580e3c076ad438a)) (_V 19 0x28eac0f6269f82d7cd140b59e5f02d3668a0b39ab582ca48f30b1cd5ac2c4668a0b0645402a620080a6805921c39820080a5c18382950c14668a0a41ab5828f3cbe0a2934fc280)))) (_C 0 0 (_C 27 (-1) (_C 2 0 (_V 22 0x79c0b6044a02d704a60b4c06602ce03680b28c11806d02c401980b0428b02bc08940ae80bc82a6028b0a880a2c2a105160a780a2c29b01070a68074029901070a5c125c296081503680a3c094c28a) (_C 3 3 (_C 24 2 (_C 26 2 (_V 23 0x3240b6c09687558d954cd39b52a3d1f3d1a6d101d04b0f8ccf004dc188818843078b070186ce868e85c04546c4c04d828f) (_C 3 2 (_V 15 0x45c0458085703560253043c043a022601220121021e011b011a0117010a) (_C 8 2 (_C 19 1 (_C 24 1 (_C 26 3 (_V 9 0x860025e01580156014702460144012a020f) (_C 20 1 (_V 21 0x19c02e101b40b8004342dc2e55c052334e6d4a3341333c672f0d25072207210e1e071ba71901770a600a8c296011517136008) (_V 20 0x30184717c07242dccc55c252664eda4a6d446641663c0e372825741902ee0a60136429602156613da0f61080c02))) (_V 14 0x25f025e01590857043c043a012a012601220121021e011b0119010a)) (_C 20 1 (_V 20 0x80c02df07740b7822102db465a01a10b6407f82d5ff4e02210b29dd1ffd07fcf08cdc080c2af01530a9806dc29a01b70a5edc581457fc4c0ee8280) (_V 21 0x3c00b7c27302de8c5a01fb0b640ff02d501fe0b3811082ca02a20b1c08842c401fe0b0407f82bc463702390a980c0429a03010a5e5058285407f829304420a3cf0081398280))) (_V 22 0x19d7404042dc305b026c0b5ec94d993b69280bb82c7674427413f3e019c0af004d82ba67226721ce1e3f1c036e0a6407c42960215ce0f590a)))) (_V 23 0x10e82da03ce0b6440c02d78f56cc4e01b40b28611b691330f823902bc08180ae80a502a602390a8808e42a104720a7b307008e429b01770a6ba06405dc297041501b40a3c087428a)) (_V 21 0x6b42d95c55a652664eda4a0c466d446641663c1a250e220e211c1e0e1b741902ee0a60136429602152e13da0f5308))) (_V 4 0x257014b01200110)) (_V 21 0xd7b350f580ed5a83d3019a280f3806ad603cad5ac0b100668a03c1019a280ef00b7ef83a6e7bd0a8b9ef42a10204cc0e80073de839ee7bd0a6ccb8429a11300a641fab9039832e10a5c60e0295301401ab580e3c076ad438a))))) (_V 22 0x11280b5412982d301980b380da02ca304601b40b1006602c101980af00bc82a6028b0a880a2c2a105160a780a2c29b01070a680740299079c0a60041c2970c330a582054225029203680a3c094c28a))))))) (_V 21 0x4ada80f3c0d3b803ca03d1b70f1ac3802c501a7700f100961403c1b0e00af0069dc03ae03d0900e8cb0e02a107a1200e7c09556039c2c380a6c0b4e6039a029e000e642d959839802d3980e5c4e127839655280a56dc500d3b8038f)))))) 78 ⟨⟨⟨⟨⟨⟨dq0Lo,⟨dq0Hi,dq1Lo⟩⟩,⟨dq1Hi,⟨dq2Lo,dq2Hi⟩⟩⟩,⟨⟨dq3Lo,⟨dq3Hi,dq4Lo⟩⟩,⟨dq4Hi,⟨dq5Lo,dq5Hi⟩⟩⟩⟩,⟨⟨⟨dq6Lo,⟨dq6Hi,dq7Lo⟩⟩,⟨dq7Hi,⟨dq8Lo,dq8Hi⟩⟩⟩,⟨⟨dq9Lo,⟨dq9Hi,oldv⟩⟩,⟨badv,⟨iiv,bnv⟩⟩⟩⟩⟩,⟨⟨⟨⟨ivv,⟨euv,sov⟩⟩,⟨anv,⟨ordv.1,ordv.2⟩⟩⟩,⟨⟨rtv.1,⟨rtv.2,xxv⟩⟩,⟨yn₁v,⟨factorv.1,factorv.2⟩⟩⟩⟩,⟨⟨⟨twv,⟨near0v.1,near0v.2⟩⟩,⟨biv,⟨vnv,env⟩⟩⟩,⟨⟨erv.1,⟨erv.2,rnv⟩⟩,⟨⟨kiv,znv⟩,⟨gdv.1,gdv.2⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨zdv.1,⟨zdv.2,lov⟩⟩,⟨mlv,⟨tlv,yn₀v⟩⟩⟩,⟨⟨parv.1,⟨parv.2,nwv⟩⟩,⟨qhv.1,⟨qhv.2,qlov⟩⟩⟩⟩,⟨⟨⟨gev,⟨zzv.1,zzv.2⟩⟩,⟨near1v,⟨near3v.1,near3v.2⟩⟩⟩,⟨⟨near4v,⟨near5v,qrelX⟩⟩,⟨geX,⟨veX,msX⟩⟩⟩⟩⟩,⟨⟨⟨⟨maX,⟨nwX,qoddX⟩⟩,⟨specialX,⟨near2X,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem qmg {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ} (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0) (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn) (special:0 < g->e=0->a=0->r < 2*g->k < r->(r-k) % 2=1->2<=m) (par:(m-w) % 2=0) (tw: -((e+u) % 4)<=feeY) (nw:u=0->4*((e+n) / 4)<=e+feeY) (old:0<=29200*i-36542*v+16200*k+16200*r-7400*e-2800*w-15425*g+4400*D-2200*m+11800*feeY) (an:0<=a) (zn:0<=z) (lo: -(u % 2)<=D) (ii:0<=i) (bi:b<=i) (bn:0<=b) (vn:0<=v) (iv:i+v<=1) (en:0<=e) (eu:e<=1) (er:(r-e) % 2=0) (rn:0<=r) (ki: -i<=k) (so:4*v-3*i+b<=2*k-w) (gd:16∣g) (zd:16∣z) (ms:a+2*g-2*w<=k\/r-2*w<=2*k) (mt:g=0->v=1->k=1-2*w\/2+r-2*w<=2*k) (mz:g=0->r=1->w=1->False) (ma:w<=r+i\/2*w+e<=r+2*g+2*i\/10*w+4*e<=8*r+8*g+10*i+4) (ord:u=z+k-r+w) (qh:H % 2=0) (qlo: -xx0-1<=H) (qodd:0 < xx0->xx0 < g->xx0 % 2=1->H=-xx0-1) (qrel:D+u=z+a+2*g-w-r+4*xx0-e-yn/\D+u<=H+g\/H+g=D+u/\D+u<=z+a+2*g-w-r+4*xx0-e-yn\/H+g=z+a+2*g-w-r+4*xx0-e-yn/\z+a+2*g-w-r+4*xx0-e-yn<=D+u) (ge:4<=g) (zz:z=0) (ve:v=1->e=1) (high:w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2/\(v=1->a=1)):0<=300*i-375*v+160*k+123*r-58*e-13*w-154*g+51*D-7*m+109*feeY:=by
 by_contra! bad
 let dq0:ℤ:=(-1*e+r)/2
 have dq0Lo:2*dq0+e-1*r<=0:=by unfold dq0;omega
 have dq0Hi: -1-2*dq0-1*e+r<=0:=by unfold dq0;omega
 let dq1:ℤ:=(g)/16
 have dq1Lo:16*dq1-1*g<=0:=by unfold dq1;omega
 have dq1Hi: -15-16*dq1+g<=0:=by unfold dq1;omega
 let dq2:ℤ:=(z)/16
 have dq2Lo:16*dq2-1*z<=0:=by unfold dq2;omega
 have dq2Hi: -15-16*dq2+z<=0:=by unfold dq2;omega
 let dq3:ℤ:=(u)/2
 have dq3Lo:2*dq3-1*u<=0:=by unfold dq3;omega
 have dq3Hi: -1-2*dq3+u<=0:=by unfold dq3;omega
 let dq4:ℤ:=(-1*k+r)/2
 have dq4Lo:2*dq4+k-1*r<=0:=by unfold dq4;omega
 have dq4Hi: -1-2*dq4-1*k+r<=0:=by unfold dq4;omega
 let dq5:ℤ:=(m-1*w)/2
 have dq5Lo:2*dq5-1*m+w<=0:=by unfold dq5;omega
 have dq5Hi: -1-2*dq5+m-1*w<=0:=by unfold dq5;omega
 let dq6:ℤ:=(e+u)/4
 have dq6Lo:4*dq6-1*e-1*u<=0:=by unfold dq6;omega
 have dq6Hi: -3-4*dq6+e+u<=0:=by unfold dq6;omega
 let dq7:ℤ:=(e+n)/4
 have dq7Lo:4*dq7-1*e-1*n<=0:=by unfold dq7;omega
 have dq7Hi: -3-4*dq7+e+n<=0:=by unfold dq7;omega
 let dq8:ℤ:=(H)/2
 have dq8Lo: -1*H+2*dq8<=0:=by unfold dq8;omega
 have dq8Hi: -1+H-2*dq8<=0:=by unfold dq8;omega
 let dq9:ℤ:=(xx0)/2
 have dq9Lo:2*dq9-1*xx0<=0:=by unfold dq9;omega
 have dq9Hi: -1-2*dq9+xx0<=0:=by unfold dq9;omega
 obtain ⟨high0,high1,high2,high3⟩:=high
 have badv:1+51*D-58*e+109*feeY-154*g+300*i+160*k-7*m+123*r-375*v-13*w<=0:=by omega
 have iiv: -1*i<=0:=by clear*-ii;omega
 have bnv: -1*b<=0:=by clear*-bn;omega
 have ivv: -1+i+v<=0:=by clear*-iv;omega
 have euv: -1+e<=0:=by clear*-eu;omega
 have sov:b-3*i-2*k+4*v+w<=0:=by clear*-so;omega
 have anv: -1*a<=0:=by clear*-an;omega
 have ordv: -1*k+r+u-1*w-1*z<=0/\k-1*r-1*u+w+z<=0:=by clear*-ord;omega
 have lov: -1*D+2*dq3-1*u<=0:=by clear*-lo;omega
 have rtv: -1*r+t+2*xx0<=0/\r-1*t-2*xx0<=0:=by clear*-rt;omega
 have factorv:a+m-2*t-1*yn<=0/\-1*a-1*m+2*t+yn<=0:=by clear*-factor;omega
 have twv:4*dq6-1*e-1*feeY-1*u<=0:=by clear*-tw;omega
 have high0v: -1*a-2*g+r+w<=0/\a+2*g-1*r-1*w<=0:=by clear*-high0;omega
 have high1v: -1*i-2*r+4*v+w<=0:=by clear*-high1;omega
 have oldv: -4400*D+7400*e-11800*feeY+15425*g-29200*i-16200*k+2200*m-16200*r+36542*v+2800*w<=0:=by omega
 have xxv: -1*xx0<=0:=by clear*-xx;omega
 have yn₁v: -1+yn<=0:=by clear*-yn₁;omega
 have qlov: -1-1*H-1*xx0<=0:=by clear*-qlo;omega
 have zzv:z<=0/\-1*z<=0:=by clear*-zz;omega
 have biv:b-1*i<=0:=by clear*-bi;omega
 have vnv: -1*v<=0:=by clear*-vn;omega
 have env: -1*e<=0:=by clear*-en;omega
 have erv: -2*dq0-1*e+r<=0/\2*dq0+e-1*r<=0:=by clear*-er;omega
 have rnv: -1*r<=0:=by clear*-rn;omega
 have kiv: -1*i-1*k<=0:=by clear*-ki;omega
 have znv: -1*z<=0:=by clear*-zn;omega
 have gdv: -16*dq1+g<=0/\16*dq1-1*g<=0:=by clear*-gd;omega
 have zdv: -16*dq2+z<=0/\16*dq2-1*z<=0:=by clear*-zd;omega
 have mlv: -1*i-1*m<=0:=by clear*-ml;omega
 have tlv: -1*i-1*t<=0:=by clear*-tl;omega
 have yn₀v: -1*yn<=0:=by clear*-yn₀;omega
 have parv: -2*dq5+m-1*w<=0/\2*dq5-1*m+w<=0:=by clear*-par;omega
 have qhv:H-2*dq8<=0/\-1*H+2*dq8<=0:=by clear*-qh;omega
 have gev:4-1*g<=0:=by clear*-ge;omega
 have high2v: -2+2*e-4*g-5*i-4*r+5*w<=0:=by clear*-high2;omega
 have high3v:v<=0\/2-1*v<=0\/-1+a<=0/\1-1*a<=0:=by clear*-high3;omega
 have vev:v<=0\/2-1*v<=0\/-1+e<=0/\1-1*e<=0:=by clear*-ve;omega
 have qrelX:D+u-z-a-2*g+w+r-4*xx0+e+yn<=0/\0<=D+u-z-a-2*g+w+r-4*xx0+e+yn/\D+u-H-g<=0\/D+u-H-g<=0/\0<=D+u-H-g/\D+u-z-a-2*g+w+r-4*xx0+e+yn<=0\/H-a-g+w+r-4*xx0+e+yn-z<=0/\0<=H-a-g+w+r-4*xx0+e+yn-z/\0<=D+u-z-a-2*g+w+r-4*xx0+e+yn:=by clear*-qrel;omega
 have geX:16<=g:=by clear*-ge gd;omega
 have veX:v<=e:=by clear*-ve vn ii iv en;omega
 have msX:a+2*g-2*w<=k\/r-2*w<=2*k:=by clear*-ms;omega
 have maX:w<=r+i\/2*w+e<=r+2*g+2*i\/10*w+4*e<=8*r+8*g+10*i+4:=by clear*-ma;omega
 have nwX:u<=-1\/1<=u\/4*dq7<=e+feeY:=by clear*-nw;omega
 have qoddX:xx0<=0\/g<=xx0\/xx0<=2*dq9\/H+xx0+1<=0:=by clear*-qodd;omega
 have specialX:1<=e\/1<=a\/2*g<=r\/r<=k\/r-k<=2*dq4\/2<=m:=by clear*-en an ge special;omega
 exact _go 120 (_B 14 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L b) (_L v))) (_B 5 (_B 4 (_L k) (_L r)) (_B 6 (_L e) (_L w)))) (_B 10 (_B 8 (_L g) (_B 9 (_L a) (_L z))) (_B 12 (_B 11 (_L u) (_L n)) (_B 13 (_L D) (_L m))))) (_B 21 (_B 17 (_B 15 (_L t) (_B 16 (_L xx0) (_L yn))) (_B 19 (_B 18 (_L H) (_L feeY)) (_B 20 (_L dq0) (_L dq1)))) (_B 25 (_B 23 (_B 22 (_L dq2) (_L dq3)) (_B 24 (_L dq4) (_L dq5))) (_B 27 (_B 26 (_L dq6) (_L dq7)) (_B 28 (_L dq8) (_L dq9)))))) (_B 47 (_B 23 (_B 11 (_B 5 (_B 2 (_B 1 (_L (_le (_s (_a (_m 2 _v19) _v5) (_m 1 _v4)) (_n 0))) (_L (_le (_a (_s (_s (_g (_n 1)) (_m 2 _v19)) (_m 1 _v5)) _v4) (_n 0)))) (_B 3 (_L (_le (_s (_m 16 _v20) (_m 1 _v7)) (_n 0))) (_B 4 (_L (_le (_a (_s (_g (_n 15)) (_m 16 _v20)) _v7) (_n 0))) (_L (_le (_s (_m 16 _v21) (_m 1 _v9)) (_n 0)))))) (_B 8 (_B 6 (_L (_le (_a (_s (_g (_n 15)) (_m 16 _v21)) _v9) (_n 0))) (_B 7 (_L (_le (_s (_m 2 _v22) (_m 1 _v10)) (_n 0))) (_L (_le (_a (_s (_g (_n 1)) (_m 2 _v22)) _v10) (_n 0))))) (_B 9 (_L (_le (_s (_a (_m 2 _v23) _v3) (_m 1 _v4)) (_n 0))) (_B 10 (_L (_le (_a (_s (_s (_g (_n 1)) (_m 2 _v23)) (_m 1 _v3)) _v4) (_n 0))) (_L (_le (_a (_s (_m 2 _v24) (_m 1 _v13)) _v6) (_n 0))))))) (_B 17 (_B 14 (_B 12 (_L (_le (_s (_a (_s (_g (_n 1)) (_m 2 _v24)) _v13) (_m 1 _v6)) (_n 0))) (_B 13 (_L (_le (_s (_s (_m 4 _v25) (_m 1 _v5)) (_m 1 _v10)) (_n 0))) (_L (_le (_a (_a (_s (_g (_n 3)) (_m 4 _v25)) _v5) _v10) (_n 0))))) (_B 15 (_L (_le (_s (_s (_m 4 _v26) (_m 1 _v5)) (_m 1 _v11)) (_n 0))) (_B 16 (_L (_le (_a (_a (_s (_g (_n 3)) (_m 4 _v26)) _v5) _v11) (_n 0))) (_L (_le (_a (_m (-1) _v17) (_m 2 _v27)) (_n 0)))))) (_B 20 (_B 18 (_L (_le (_s (_a (_g (_n 1)) _v17) (_m 2 _v27)) (_n 0))) (_B 19 (_L (_le (_s (_m 2 _v28) (_m 1 _v15)) (_n 0))) (_L (_le (_a (_s (_g (_n 1)) (_m 2 _v28)) _v15) (_n 0))))) (_B 21 (_L (_le (_s (_s (_a (_s (_a (_a (_s (_a (_s (_a (_n 1) (_m 51 _v12)) (_m 58 _v5)) (_m 109 _v18)) (_m 154 _v7)) (_m 300 _v0)) (_m 160 _v3)) (_m 7 _v13)) (_m 123 _v4)) (_m 375 _v2)) (_m 13 _v6)) (_n 0))) (_B 22 (_L (_le (_m (-1) _v0) (_n 0))) (_L (_le (_m (-1) _v1) (_n 0)))))))) (_B 35 (_B 29 (_B 26 (_B 24 (_L (_le (_a (_a (_g (_n 1)) _v0) _v2) (_n 0))) (_B 25 (_L (_le (_a (_g (_n 1)) _v5) (_n 0))) (_L (_le (_a (_a (_s (_s _v1 (_m 3 _v0)) (_m 2 _v3)) (_m 4 _v2)) _v6) (_n 0))))) (_B 27 (_L (_le (_m (-1) _v8) (_n 0))) (_B 28 (_L (_le (_s (_s (_a (_a (_m (-1) _v3) _v4) _v10) (_m 1 _v6)) (_m 1 _v9)) (_n 0))) (_L (_le (_a (_a (_s (_s _v3 (_m 1 _v4)) (_m 1 _v10)) _v6) _v9) (_n 0)))))) (_B 32 (_B 30 (_L (_le (_s (_a (_m (-1) _v12) (_m 2 _v22)) (_m 1 _v10)) (_n 0))) (_B 31 (_L (_le (_a (_a (_m (-1) _v4) _v14) (_m 2 _v15)) (_n 0))) (_L (_le (_s (_s _v4 (_m 1 _v14)) (_m 2 _v15)) (_n 0))))) (_B 33 (_L (_le (_s (_s (_a _v8 _v13) (_m 2 _v14)) (_m 1 _v16)) (_n 0))) (_B 34 (_L (_le (_a (_a (_s (_m (-1) _v8) (_m 1 _v13)) (_m 2 _v14)) _v16) (_n 0))) (_L (_le (_s (_s (_s (_m 4 _v25) (_m 1 _v5)) (_m 1 _v18)) (_m 1 _v10)) (_n 0))))))) (_B 41 (_B 38 (_B 36 (_L (_le (_a (_a (_s (_m (-1) _v8) (_m 2 _v7)) _v4) _v6) (_n 0))) (_B 37 (_L (_le (_s (_s (_a _v8 (_m 2 _v7)) (_m 1 _v4)) (_m 1 _v6)) (_n 0))) (_L (_le (_a (_a (_s (_m (-1) _v0) (_m 2 _v4)) (_m 4 _v2)) _v6) (_n 0))))) (_B 39 (_L (_le (_a (_a (_s (_a (_s (_s (_a (_s (_a (_m (-4400) _v12) (_m 7400 _v5)) (_m 11800 _v18)) (_m 15425 _v7)) (_m 29200 _v0)) (_m 16200 _v3)) (_m 2200 _v13)) (_m 16200 _v4)) (_m 36542 _v2)) (_m 2800 _v6)) (_n 0))) (_B 40 (_L (_le (_m (-1) _v15) (_n 0))) (_L (_le (_a (_g (_n 1)) _v16) (_n 0)))))) (_B 44 (_B 42 (_L (_le (_s (_s (_g (_n 1)) (_m 1 _v17)) (_m 1 _v15)) (_n 0))) (_B 43 (_L (_le _v9 (_n 0))) (_L (_le (_m (-1) _v9) (_n 0))))) (_B 45 (_L (_le (_s _v1 (_m 1 _v0)) (_n 0))) (_B 46 (_L (_le (_m (-1) _v2) (_n 0))) (_L (_le (_m (-1) _v5) (_n 0))))))))) (_B 70 (_B 58 (_B 52 (_B 49 (_B 48 (_L (_le (_a (_s (_m (-2) _v19) (_m 1 _v5)) _v4) (_n 0))) (_L (_le (_s (_a (_m 2 _v19) _v5) (_m 1 _v4)) (_n 0)))) (_B 50 (_L (_le (_m (-1) _v4) (_n 0))) (_B 51 (_L (_le (_s (_m (-1) _v0) (_m 1 _v3)) (_n 0))) (_L (_le (_m (-1) _v9) (_n 0)))))) (_B 55 (_B 53 (_L (_le (_a (_m (-16) _v20) _v7) (_n 0))) (_B 54 (_L (_le (_s (_m 16 _v20) (_m 1 _v7)) (_n 0))) (_L (_le (_a (_m (-16) _v21) _v9) (_n 0))))) (_B 56 (_L (_le (_s (_m 16 _v21) (_m 1 _v9)) (_n 0))) (_B 57 (_L (_le (_s (_m (-1) _v0) (_m 1 _v13)) (_n 0))) (_L (_le (_s (_m (-1) _v0) (_m 1 _v14)) (_n 0))))))) (_B 64 (_B 61 (_B 59 (_L (_le (_m (-1) _v16) (_n 0))) (_B 60 (_L (_le (_s (_a (_m (-2) _v24) _v13) (_m 1 _v6)) (_n 0))) (_L (_le (_a (_s (_m 2 _v24) (_m 1 _v13)) _v6) (_n 0))))) (_B 62 (_L (_le (_s _v17 (_m 2 _v27)) (_n 0))) (_B 63 (_L (_le (_a (_m (-1) _v17) (_m 2 _v27)) (_n 0))) (_L (_le (_s (_n 4) (_m 1 _v7)) (_n 0)))))) (_B 67 (_B 65 (_L (_le (_a (_s (_s (_s (_a (_g (_n 2)) (_m 2 _v5)) (_m 4 _v7)) (_m 5 _v0)) (_m 4 _v4)) (_m 5 _v6)) (_n 0))) (_B 66 (_L (_al (_le _v2 (_n 0)) (_al (_le (_s (_n 2) (_m 1 _v2)) (_n 0)) (_bo (_le (_a (_g (_n 1)) _v8) (_n 0)) (_le (_s (_n 1) (_m 1 _v8)) (_n 0)))))) (_L (_al (_le _v2 (_n 0)) (_al (_le (_s (_n 2) (_m 1 _v2)) (_n 0)) (_bo (_le (_a (_g (_n 1)) _v5) (_n 0)) (_le (_s (_n 1) (_m 1 _v5)) (_n 0)))))))) (_B 68 (_L (_al (_bo (_le (_a (_a (_s (_a (_a (_s (_s (_s (_a _v12 _v10) _v9) _v8) (_m 2 _v7)) _v6) _v4) (_m 4 _v15)) _v5) _v16) (_n 0)) (_bo (_p (_a (_a (_s (_a (_a (_s (_s (_s (_a _v12 _v10) _v9) _v8) (_m 2 _v7)) _v6) _v4) (_m 4 _v15)) _v5) _v16)) (_le (_s (_s (_a _v12 _v10) _v17) _v7) (_n 0)))) (_al (_bo (_le (_s (_s (_a _v12 _v10) _v17) _v7) (_n 0)) (_bo (_p (_s (_s (_a _v12 _v10) _v17) _v7)) (_le (_a (_a (_s (_a (_a (_s (_s (_s (_a _v12 _v10) _v9) _v8) (_m 2 _v7)) _v6) _v4) (_m 4 _v15)) _v5) _v16) (_n 0)))) (_bo (_le (_s (_a (_a (_s (_a (_a (_s (_s _v17 _v8) _v7) _v6) _v4) (_m 4 _v15)) _v5) _v16) _v9) (_n 0)) (_bo (_p (_s (_a (_a (_s (_a (_a (_s (_s _v17 _v8) _v7) _v6) _v4) (_m 4 _v15)) _v5) _v16) _v9)) (_p (_a (_a (_s (_a (_a (_s (_s (_s (_a _v12 _v10) _v9) _v8) (_m 2 _v7)) _v6) _v4) (_m 4 _v15)) _v5) _v16))))))) (_B 69 (_L (_le (_n 16) _v7)) (_L (_le _v2 _v5))))))) (_B 82 (_B 76 (_B 73 (_B 71 (_L (_al (_le (_s (_a _v8 (_m 2 _v7)) (_m 2 _v6)) _v3) (_le (_s _v4 (_m 2 _v6)) (_m 2 _v3)))) (_B 72 (_L (_al (_le _v6 (_a _v4 _v0)) (_al (_le (_a (_m 2 _v6) _v5) (_a (_a _v4 (_m 2 _v7)) (_m 2 _v0))) (_le (_a (_m 10 _v6) (_m 4 _v5)) (_a (_a (_a (_m 8 _v4) (_m 8 _v7)) (_m 10 _v0)) (_n 4)))))) (_L (_al (_le _v10 (_g (_n 1))) (_al (_le (_n 1) _v10) (_le (_m 4 _v26) (_a _v5 _v18))))))) (_B 74 (_L (_al (_le _v15 (_n 0)) (_al (_le _v7 _v15) (_al (_le _v15 (_m 2 _v28)) (_le (_a (_a _v17 _v15) (_n 1)) (_n 0)))))) (_B 75 (_L (_al (_le (_n 1) _v5) (_al (_le (_n 1) _v8) (_al (_le (_m 2 _v7) _v4) (_al (_le _v4 _v3) (_al (_le (_s _v4 _v3) (_m 2 _v23)) (_le (_n 2) _v13))))))) (_L _0)))) (_B 79 (_B 77 (_L _0) (_B 78 (_L _0) (_L _0))) (_B 80 (_L _0) (_B 81 (_L _0) (_L _0))))) (_B 88 (_B 85 (_B 83 (_L _0) (_B 84 (_L _0) (_L _0))) (_B 86 (_L _0) (_B 87 (_L _0) (_L _0)))) (_B 91 (_B 89 (_L _0) (_B 90 (_L _0) (_L _0))) (_B 92 (_L _0) (_B 93 (_L _0) (_L _0)))))))) (_J 65 (_J 67 (_C 25 1 (_V 18 0xafe103cd0151fd0f2c3f482c57d960b100d10143c1afe10aacf89abf842a20151fd0e840a8fe839f0fd20a76887029bb7ca0a66df2829602d65e0e546f54294015fc20e343f48287) (_C 23 (-1) (_V 19 0x51c0b38d112b90c09f42c1993a01320ae5e89406bc2a401470a885480057029e01470a76b870045829a01d80a540c50051c28d028e0a24051c287) (_C 4 10 (_V 7 0x34f0244052d01250124011a0117) (_C 22 4 (_V 19 0x4a40b4022102cd984423436b41312b01f00a9008842a22320461e01220a75507007c029a01ba0a640c8029801ba0a5ab85414500dd0287) (_C 12 1 (_C 23 3 (_C 24 1 (_C 25 2 (_V 20 0xd302d474536c50254bb8443a3b4b2d9d2b011e0a90051c2a225214a1f741d781c011e0a6804b0299012c0a580c50086828d3e07) (_C 22 6 (_V 19 0x4a40b5422102d4984423436b41312b01f00a9008842a22320461e01220a75507007c029a01ba0a640c8029801ba0a5ab85414500dd0287) (_C 28 1 (_V 9 0x85602550143013a012e012a0124011d0413) (_C 3 8 (_V 19 0x54c2d77455a6440743037d0ab4e8aa9c91b4881c803878e874cc6e9c6b8064cc6005d0297e01601146d0d) (_C 6 18 (_V 18 0x6e82d8014e0b5406002c4074301770b069ca804502a46d2207200e1e3a1da01b01140a68cc6004b029501146d0d6d06) (_C 20 1 (_C 19 6 (_C 25 3 (_V 8 0x45b025a01580157012f012b011c010d) (_C 28 2 (_J 73 (_V 8 0x25504490143013a012e012a0124011d) (_J 73 (_V 17 0x6d51a04b06100b2410702c401770b05b8e698e005342a8014d0a8db48ab480072029ea01bda18181501146d0d) (_J 73 (_V 21 0x4a402dc08840b6c25202c9984402750b0dad0409482ba02210aa811082a402210a888c8118780dd029d541c01f00a6806e8299ce1801ba0a5ab85414500dd0287) (_V 22 0x51c0b6c07902da225701700b3005c02c971435c3af22f4b2d292b02100a90051c2a215202a1e027a0a76687006d029a012c0a6409d8298012c0a580c5009e8287)))) (_V 20 0x1fe02dc15a00b64f53d992c04e82c1010c0ae414e005682b479287923da22132001320a79986db4676861b45808500ff0292da0d))) (_V 22 0x3e00b687e002d905480b5a512eb914047c2c101f80ad2a4a2a48c051c2a215202a1e051d941ba619a61601920a540c500a9029201470a34141c07c0280)) (_V 19 0x6800b64a90cc904c49408b02a4028e0a88a8815078057029d2a1c022c0a6807d429901320a6007d4296f8150614028e0a3405702876802))))))) (_V 21 0x6653805280503a43c341402a87246d223a20741e6d1d061b871a2d192d16a51501146d0d330a40092d07)) (_V 20 0x4c521a500743092d0d2a54246d2207200e1e3a1d061b541a6019331860160c1501146d0d26082d07)) (_V 18 0x23b0b467111c10c043c2c1313a623903730a900f542a23f20e01e701c03420a680c20299019a0a600c2029601120a5424500f5428d)))))) (_J 67 (_C 19 6 (_C 25 3 (_C 22 6 (_V 14 0x44f0a4d0644052f072d022b0324021c031a01190518031701160207) (_V 20 0x1d13c05b02ce744d074c64443a2f192d212b86246d2207200e1e3a1d281c861a6419121864160114c80d)) (_C 23 1 (_C 20 1 (_J 74 (_C 19 5 (_C 25 4 (_V 14 0x8520a510644052f072d022b0324021c031a0119031803170116020d) (_C 28 2 (_V 21 0x4a402d308840b4809d42cc98446b4102520ae808842aa04420a9008842a22320461e03740a75507007c029a01ba0a67386006e8296ae15051409480a4c0dd0287) (_V 22 0x29102d303680b48ad802d0021f0b04043c2b9b33802b60ad368ab04a3048f688b04800a4429e661dda1b3319014e0a600c5ccc58085014882926607))) (_V 20 0x3e00b447e002d002a40b385532b92807342c101f80ad2a4a8051c2a215202a1eae1d941ba619a61601920a540c527836b81c07c0280)) (_J 74 (_C 19 5 (_C 25 4 (_V 14 0x8520a51034a0644052f072d022b0324021c0119031803170116020d) (_V 21 0x8840b480d802d116000b408d300a782ca050f0b07550005802b401b00abc08842aa029e0a9008842a22320461e01220a7407f829b911903260a62445814500488287)) (_V 21 0x19c0b4427002d0d44e154cae4ae5419c34352aae2401470a885480a87ab874806f8067805b90540c50044828dae07ce00)) (_J 74 (_V 5 0x24d014a0244012f0118) (_J 74 (_C 19 5 (_C 28 2 (_V 13 0x8520251014c014a0244013a012f0224011d011c011a04130107) (_V 21 0x4b80b48c1442a002d0064ca64a01770b0404b02b9a834182f012801236d220720013a0a78e47418713060045009702926d0d3907)) (_V 19 0x2260b4429802d0074ca74ae0459741a63401246d2207200e1e3a1d071c011a012c0a540451b434e81c044c280)) (_J 74 (_C 22 8 (_V 19 0x3000b440dd02cf01b40b381d3006e82ca01800b1005dc2c101130aac04502a46d2207200e1e3a1d011a0a70045029aa018012c0a54045006e8287) (_C 15 4 (_V 8 0x4520251014c013a012e012a0124011d) (_C 19 5 (_C 25 4 (_V 11 0x4540253024f014a0244012f012b0124011c011a010d) (_C 28 2 (_V 21 0x4a402d508840b5009d42cc98446b4102520ae808842aa04420a9008842a22320461e03740a75507007c029a01ba0a67386006e8296ae15051409480a4c0dd0287) (_V 22 0x29102d503680b50ad802d0021f0b04043c2b9b33802b60ad368ab04a3048f688b04800a4429e661dda1b3319014e0a600c5ccc58085014882926607))) (_C 23 0 (_V 20 0x5382d402260b4c29802d0074ca74ae0459741a63401246d2207200e1e3a1d071c011a012c0a540451b434e81c044c280) (_V 23 0xa382d4022c0b4d514804c82d11f800b4006802ce194101f80ad004042aa1528152301470a885480a87a6474040429b01130a64044c2964b150314df0d01470a200458280))))) (_C 24 (-6) (_C 28 2 (_J 73 (_V 9 0x14c014b05490144013a012e012a01290124) (_J 73 (_V 4 0x252014901440113) (_J 73 (_V 22 0x3c802d27451051c0b3806fc2cc07900b26e110e8ec07902ba4b2d01470aa80c082a401470a889485287c096029d781c011e0a6804b02993618012c0a580c500960287) (_V 23 0xee5102560b3c06d02ce01c00b24311007002c3773b703a192d01530aac04cc2a46d227021e01f01f30a74054c29cc31a6419a71864160114012b0a2407cc287)))) (_V 22 0x52202d256c00b401b402ce02750b2811102c1056c0ad006d02aa02910aa006082a301b40a880a442a005220a7b307406d029b010f0a6998640a702986616037e0a5410502910292cc07)) (_V 19 0xc05101340b3c06d02ce674c01770b05b4aad091b4899c83387a6874186ed069006004b02950114600a9a099a07))))))) (_V 10 0x6050124d0140092f052d0524051a071805170602)) (_V 21 0xa302cf01b40b3806002cd074cc02f029d0ab5b4a95091b4881c803878e875986d506b0064058029801140a5f0058045005182883a07))) (_C 25 2 (_V 21 0x3800b3a312c04902c46b41542b8c29232801cd0a9008842a22320461e731d541c01f00a6806e8299421801ba0a5ab85414500c0428d7307) (_C 20 1 (_V 20 0x1f800b3c0a902ce03e00b345532b914047c2c101f80ad2a4a8051c2a215202a1eae1d941ba619a61601920a540c527836b81c07c0280) (_V 19 0x6800b3ca930c904c49408b02a4028e0a88a8815078057029d2a1c022c0a6807d429901320a6007d4296f8150614028e0a3405702876802)))) (_C 4 10 (_V 7 0x34d0244052d01250124011a0117) (_C 20 1 (_C 19 6 (_C 28 2 (_J 73 (_V 8 0x54901440143013a012e012a01290124) (_J 73 (_V 18 0x664c04760b240c702c4fd4101490ae414e1e4a1e48f68884c8005bc29e661b6d19da183d176d160214da0d) (_J 73 (_C 0 0 (_C 22 7 (_V 14 0x45203510a4f0644052f042d022b0324021c031a0119051801160207) (_C 25 3 (_V 15 0x1453065203510a4f0644052f042d022b0324021c031a01190116050d0306) (_C 3 9 (_V 17 0x13a2900f502661003d3027bf00f485a00a03d1088e870f107a56a83ad03a4080ea81c981828603a40266100e8804f7e039d03a4080e6c18286039a09d1480e640e38a039809d1480e582260294) (_C 22 8 (_V 17 0x755580f5413a2903d40998400f4c50b0403ce08af760f04050b043b401449c0eac1c980485d03a40266100e8804f7e039d01449c0e700485d039a038e280e601bcec039508980a5013a290387) (_C 19 5 (_C 22 9 (_V 14 0x4570a5603510644052f042d022b0324021c031a0119051801160207) (_C 25 4 (_V 7 0x45802570256014d012f010d0106) (_C 8 0 (_V 16 0xf1cc03d90998400f6009efc03d7b140900f382745203cd08af760f042c50243b403a4080ea81c980f1cc03a30266100e8804f7e039d03a4080e6c0e38a039806f3b00e542260294) (_V 8 0x5591256055106440140092f05240718)))) (_C 3 10 (_V 18 0x58a0483d7111d0e0f5813df803d51330800f4c4d52ec3d10172370eb86bc4e03ad0748100ea838980e16a43a404cc200e8809efc039d0748100e6c0e16a439a0b14090e642c502439611300a50223a1c380) (_V 16 0xd76e03d704cc200f58e16a403ce013df80f141b93783c10385a90ed01c980998403a2013df80e748ca029923280a581a28e039508980a5009984038d013df80e1c099840380))))))) (_C 19 5 (_C 25 4 (_V 14 0x8530a520644052f072d022b0324021c031a0119031803170116020d) (_V 21 0x220a4203d376dbbc0f4406514f404d00a1ffe0f3728a7a03c99782020f04076a0c3c0328a7a0ee88829083aa095c0a98ca29e83a4220a420e88ca29e83a16514f40e7ce3a87839d220a420e6c71d43c3990775600e6071d43c39604452a0e50e3a878387)) (_C 22 6 (_V 14 0x4530a4f0644052f072d022b0324021c031a01190518031701160207) (_C 25 3 (_C 24 (-4) (_V 19 0x2a5504240b5004c82d30c51b64fea44153b5b2f3b2d702b015c0a90051c2a2991d701c015c0a6804a029901280a580c50094028d) (_V 18 0x16120b5470802d3238c0b445e882cf2c1b0b042f442af0e100aa808981db02a4039d0a8829cc29d0e100a6c1db029a04fb0a6384500e7428d0b090a280e74286)) (_V 18 0x35db803d4151fd00f482616003d1a90fb00f380ee7a03c50737ba0f042a43ec3b4035db80ea854981cc8c03a203b9e80e740d76e039b03c7300e640f1cc039619c80a500f51e038d03b9e80e1c2a3fa0380))))) (_C 27 (-3) (_V 21 0x190cb20f4419fd203cf046c850f2c0c0e483c10c86590ef40cfe903af046c850eac2067503a90206750ea1b49804b3843a30266100e8413308039f01dd580e77665029aeeac0a64173b44398eeac0a580a9d303952e180a50077560387) (_V 21 0x2107780f4419fd203cf0f21700f24173b443c401624c0f0c0c0e483c103c85c0ee80cfe903af01624c0ea9b4981287c03a40266100e8413308039f01dd580e77665029aeeac0a67bab029602a74c0e54b8602941083bc0e40077560387))))) (_V 20 0x1fe02d015a00b38f535993004e82c1010c0ae414e005682b479287923da22132001320a79986db4676861b45808500ff0292da0d)) (_C 25 2 (_V 20 0x54c0b43fd30691406002c4e84351416b2be8293a2801b60a9008842a22320461e541c01f00a6806e829901ba0a5ab85414500dd028d) (_V 23 0xb900b404d802cf98400b380ee82c5544305470b0426102b403380aa950a454a0548c198c2a26920d21e02fd0a740b9029b033e0a640cf829607da0a543c500dfc28d02fd0a1c26c0280))) (_V 16 0x3da5403ce0159620f04549adcd02a505c3c80e901cc8c03a203b9e80e74170f2039a05760c0e640de12039805760c0e580f06e039519c80a501cc8c038d03b9e80e1fda54282))))) (_J 65 (_V 3 0x14501410118) (_J 67 (_C 3 9 (_V 18 0x314e6d4b32440743512d6d246d2207200e1e3a1d071c6c19331818176c1601146d0d3a07) (_C 23 (-1) (_V 18 0x3ea0b3c04582cb3444154301130a9404582a401470a885480a87ab87454726460645c0a28295031401470a3407d4289ae07) (_C 4 10 (_V 17 0x13f82d0014e0b3809682cb02980b10390ccd0009d82ad01590a9409682a4da220e201c1e741d0e1c0214da0d7407) (_C 0 0 (_C 19 5 (_V 8 0x12520551054b06440140092f05240718) (_C 25 3 (_C 22 6 (_V 19 0x1895007c02cb98442343312b01f00a9008842a22320461e01220a75507006e8299ff186b1701ba0a580464295051402210a34054c287) (_V 19 0x9102d4054c0b4c07c02cb544598442343312b01f00a9008842a22320461e01220a75507006e8299171701ba0a5b145414500dd028d)) (_C 20 1 (_J 66 (_V 21 0x9c00b53514c06702d2ae4b1543e5429c34352aae2401470a885480a87ab874806f8067805b90540c50044828dae07ce00) (_J 66 (_V 3 0x14201170115) (_C 22 9 (_C 19 6 (_C 2 0 (_V 21 0x1030b62255451802d401b40b4c09482d207434f4101460ad1b4a93c8db4881c803878e875986c7464745b54540450e81c04a4280) (_C 25 4 (_V 14 0x85904580a570351034b0644052f022b0324021c011903180116020d) (_V 20 0x3680b6406d02d66252a94b524502440e43a924da220e201c1e741d0e1ca71901610a629c598c54085005382873100))) (_V 21 0x2520b5c51802d401b40b4e25141d0d3d0405182b46d2a4f236d2207200e1e3a1d661b1d197a171d16014f0a540450e81c04a4280)) (_V 20 0x5382d610551f400b500dd02d201770b141d0e990407d02b4a72aa6236d2207200e1e3a1da01b012c0a540451b435b41806e8280)))) (_V 19 0x1a002d4022c0b2ca90cc49408b02a4028e0a88a8815078057029d2a1c01f50a6404c8298321701f50a5804a82950614028e0a3405702876802)))) (_C 20 1 (_V 18 0x29802d202a30b45b1429d38052c1d0e98d00491b4881c803878e8741c70cc6005dc29701146d0d3a07) (_V 19 0x1a002d2012a0b4408b02cb2a433125022c0a900a382a22a20541e015c0a74a87007d429901320a60c85c07d42960614028e0a3405702876802)))))) (_J 67 (_C 28 1 (_V 22 0xdc20b3806342cd01390b3007c02cb6b4501d10b1005a82ba01390aa804e42a9035a0a9008842a22320461e01530a75507006e829901ba0a5ab85414501b8429302210a34054c287) (_C 3 9 (_V 18 0x314f074d6d4b3244512d6d246d2207200e1e3a1d071c6c19331818176c1601146d0d3a07) (_C 5 0 (_C 19 5 (_V 18 0x6300b440d2c2d0a74f074d012d0b2c06c82c403180abc0ce42ad012c0a9404b42a46d2207200e1e3a1d071c01146d0d3a07) (_V 19 0x625187500e4da94b52450244a924da220e201c1e741d0e1ca719a71663150214da0d74073100)) (_C 19 7 (_C 2 0 (_C 19 6 (_C 25 3 (_V 11 0x4540453014f014b0244022f012b0124011c0118010d) (_C 22 8 (_V 19 0x4a40b5422102d46b52234d01f00b2e6110c4ac07c02a402210a888c811878048829d541c01ba0a640c8029801ba0a5ab85414500dd0287) (_C 25 4 (_V 19 0x15302d602440b55ad4951408d3407c02cb9844312b01f00a9008842a22320461e01220a75507006e829901ba0a5ab85414500dd028d) (_C 20 1 (_V 20 0x20002d701b40b58040c2d2074d564b214080346d2a56246d2207200e1e3a1d661b1d195e181d16301501143a07) (_V 10 0x60571253054b0140092f052d0524071805170602))))) (_V 19 0x32532b52014f074d544b54246d2207200e1e3a1d071c53191a185316331501146d0d3a071900)) (_C 19 6 (_C 25 4 (_V 14 0x8540a530752034b0644052f022b0324021c0119031803170116020d) (_C 20 1 (_V 20 0x8000b5406d02d48952074d144b80346d2a632514246d2207200e1e3a1d661b1d19a0181d16721501143a07) (_V 10 0x205506530552014b032f01250124031801170202))) (_C 20 1 (_C 22 6 (_V 14 0x45507520a51034b0644052f022b0324021c01190518031701160207) (_V 21 0x3a15456802d402a60b4c3937b514150405682b4742a0523da220e201c1e741d661b6d194d176d16015e0a5408536834054c280)) (_V 10 0x205405520651014b032f01250124031801170202)))) (_V 21 0x2614421385137f12c04a3ec90051c2a215202a1ead1d141cfa194e187d17fa1601130a540c501048051c28dad074c00))))) (_C 23 (-1) (_V 15 0x15d8300f38170f203cb0159620f17da542c41526062d400e94170f203a40732300e880ee7a039d04d1aa0e603ab74039519c80a501cc8c038d0aec180e240ee7a0387) (_C 19 5 (_C 0 0 (_V 8 0x550124f054b06440140092f05240718) (_C 5 0 (_V 9 0x351064f014b0244032f052d012501240117) (_C 19 4 (_V 9 0x1252054b06440140092f052d052407180517) (_C 20 1 (_C 25 4 (_V 14 0x8540a4f034b0644052f072d022b0324021c0119031803170116020d) (_V 19 0x998400f51d688403d30d6cb80f480ca0d03d10b4a420f4007a8f03c1075a210ed00998403aa072601ea3c0e8c0998403a2013df80e7409984039b9efc0a6418ce183979efc0a582260294013df80e1c1ad970380)) (_V 10 0x6053124f054b0140092f052d0524071805170602))))) (_C 20 1 (_C 22 9 (_C 25 4 (_C 0 0 (_C 23 0 (_V 21 0x45102d416080b4815902cb047c0b141e702c41c4305660aac70a41ca015742a402210a888c81187bfc74160829c02d70a5c22cc295051407a30a342288289ff07) (_C 28 2 (_J 73 (_V 8 0x54901440143013a012e012a01290124) (_J 73 (_V 18 0x1993411d82c9f845031c0b101504054c2b974287923da220e20016f0a79986db464074829842176d160214da0d) (_J 73 (_C 24 (-7) (_V 14 0x25608550454035304490141013b013a042d0121021f011901160208) (_C 27 (-1) (_C 24 (-6) (_V 21 0xc580c5706540c531452024f064c0341063d063b102d0b2b032306210c1f051c04190416050d03080100) (_C 18 (-3) (_C 23 2 (_C 28 1 (_V 9 0xa5b054901440143013a012e012a01290124) (_C 25 3 (_V 20 0x15302dc09100b6ffd3407c02cb984401530aac04882a8ce2402210a888c811879507006e8299ce186b1701ba0a580464295051404880a480dd028d) (_C 2 0 (_V 22 0x11942dd07800b7039e02db995903740b609a002d001820b2c09a02b401e00aa8073c2a84d2301e00a88073c2a0039e0a7a6474078029b028e0a600e102950314073c0a4806e828a9907) (_V 16 0x45d0c5c03590a540353405002410434032a02230322031b0119031801160508)))) (_V 22 0x4682da0f53334d8e4b3443462d342a34290d288124da220e201c1e331d331bcd197318cd160214da0d8d083307)) (_V 21 0x22102d9044c0b50793c1b6c2cb01060b11c10dc0a9c0a470a01afc2a48c2001180a780ff029d07530a64102429807530a5805dc295141402260a200ff02870f00))) (_V 23 0xe2571c5602e00b55992c05c02c93745794471435c3a712ac2246d2215202a1e331d501950163c15011471106d0d0e0a3307))) (_J 66 (_C 25 3 (_V 21 0x5402d601f00b2ed110710dad08e0ac70a41ca007a42a402210a888c81187bfc75507006e8299b21801ba0a5ab854145009d428dff07) (_V 23 0x21077803d60444445013418d5d003cf1941a00f306506803c97d0ed60f083cbae03c10650680ee91111143b407c5d80ea817ec2a608de500e8c841de03a21f92080e84fc904039f29a4f00e74841de039b14d2780e645349e039668fee80e540b540039429a4f00e1cc6ae80380)) (_J 66 (_V 3 0x14201170115) (_C 27 (-3) (_V 10 0xa571050014c053d0134012b0429012801230118) (_V 9 0xa570156044901440143013a012a01240510))))))) (_V 22 0x7400b57e9500bd02d2244fcc4d01500b2ef4afa0a1a09006d02a21c20381e0f1b01770a67946005dc2964b15041403a00a4809c428d7d081200))) (_V 17 0x2e50a0f4c09fc403d0016e680f3c06bb703cb27f10ad01c9806bb703a40266100e8804f7e039d01d2040e65c3902980167660e5c07481039608980a5009984038d013df80e1edcd0280)) (_V 22 0x22102d2047a0b4404602cf019c0b2c3110710c70a41ca006542a402210a888c81187bfc7470700678299029b0a636c5c067829601dd0a5414500cf02878c00)) (_V 22 0x11df00f446cdfc03d00304580f3c0552a03c55843945c0b0406cdfc3b48f500aa960a458a0049a51c82a35e6a0a89b8837078c23829d8ef80a6c0442a0395014a0a5179a828d5e6a0a180608b0380)) (_V 16 0x3da5403d005c3c80f2c549adcd02a505c3c80e901cc8c03a203b9e80e7415d8303990378480e6005658839705760c0e58146c6839519c80a501cc8c038d03b9e80e1fda54282)))))))) 75 ⟨⟨⟨⟨⟨⟨dq0Lo,dq0Hi⟩,⟨dq1Lo,⟨dq1Hi,dq2Lo⟩⟩⟩,⟨⟨dq2Hi,⟨dq3Lo,dq3Hi⟩⟩,⟨dq4Lo,⟨dq4Hi,dq5Lo⟩⟩⟩⟩,⟨⟨⟨dq5Hi,⟨dq6Lo,dq6Hi⟩⟩,⟨dq7Lo,⟨dq7Hi,dq8Lo⟩⟩⟩,⟨⟨dq8Hi,⟨dq9Lo,dq9Hi⟩⟩,⟨badv,⟨iiv,bnv⟩⟩⟩⟩⟩,⟨⟨⟨⟨ivv,⟨euv,sov⟩⟩,⟨anv,⟨ordv.1,ordv.2⟩⟩⟩,⟨⟨lov,⟨rtv.1,rtv.2⟩⟩,⟨factorv.1,⟨factorv.2,twv⟩⟩⟩⟩,⟨⟨⟨high0v.1,⟨high0v.2,high1v⟩⟩,⟨oldv,⟨xxv,yn₁v⟩⟩⟩,⟨⟨qlov,⟨zzv.1,zzv.2⟩⟩,⟨biv,⟨vnv,env⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨erv.1,erv.2⟩,⟨rnv,⟨kiv,znv⟩⟩⟩,⟨⟨gdv.1,⟨gdv.2,zdv.1⟩⟩,⟨zdv.2,⟨mlv,tlv⟩⟩⟩⟩,⟨⟨⟨yn₀v,⟨parv.1,parv.2⟩⟩,⟨qhv.1,⟨qhv.2,gev⟩⟩⟩,⟨⟨high2v,⟨high3v,vev⟩⟩,⟨qrelX,⟨geX,veX⟩⟩⟩⟩⟩,⟨⟨⟨⟨msX,⟨maX,nwX⟩⟩,⟨qoddX,⟨specialX,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem FZ9 {j:ℕ} {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:Middle69 i v k r e w g a)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:0<g->e=0->a=0->r<2*g->k<r->(r-k)%2=1->2<=m)
 (par:(m-w)%2=0)
 (pay:u55 i r e w g a z u D H xx0 yn)
 (tw: -((e+u)%4)<=feeY) (nw:u=0->4*((e+n)/4)<=e+feeY):
 0<=300*i-375*v+160*k+123*r-58*e-13*w-154*g+51*D-7*m+109*feeY:=by
 have old:=uBRs ft hj mid ml tl rt xx yn₀ yn₁ factor special par pay tw nw
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 unfold u55 at pay
 obtain ⟨_,_,_,_,qh,qlo,qodd,qrel⟩:=pay
 dsimp only at qrel
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·by_contra! bad
  have dd: -1<=D:=by clear*-lo;omega
  have fy: -3<=feeY:=by clear*-tw;omega
  have mm:m<=2*r+1:=by clear*-rt xx factor an yn₁;omega
  have rr:r<=8:=by clear*-bad dd fy mm wi ki iv ii vn en eu g0;omega
  have kb:k<=5:=by clear*-bad dd fy mm wi iv ii vn en eu g0 rn;omega
  have kL: -1<=k:=by clear*-ki ii iv vn;omega
  have wb: -5<=w:=by clear*-kb zero;by_cases hw:w<0<;>omega
  have wU:w<=9:=by clear*-wi rr ii vn iv;omega
  have remU:u%2=(k-r+w)%2:=by clear*-ord zd;omega
  have remY:(e+u)%4=(e+k-r+w)%4:=by clear*-ord zd;omega
  rw[remU] at lo
  rw[remY] at tw
  have val:
   (D+k-r+w=a-w-r+4*xx0-e-yn)\/
   (D+k-r+w<=a-w-r+4*xx0-e-yn/\(D+k-r+w)%2=0)\/
   (a-w-r+4*xx0-e-yn<=D+k-r+w/\(a-w-r+4*xx0-e-yn)%2=0):=by
   rw[g0] at qrel
   rcases qrel with ⟨a1,a2⟩|⟨a1,a2⟩|⟨a1,a2⟩
   ·left;clear*-a1 ord;omega
   ·right;left;clear*-a1 a2 ord qh zd;omega
   ·right;right;clear*-a1 a2 ord qh zd;omega
  have cond:i=0/\v=0\/i=1/\v=0\/i=0/\v=1:=by clear*-ii vn iv;omega
  have mv:v=1->k=1-2*w\/2+r-2*w<=2*k:=mt g0
  have zr: ¬ (r=1/\w=1):=fun p=>mz g0 p.1 p.2
  have ms:a-2*w<=k\/r-2*w<=2*k:=by simpa [g0] using ms
  clear*-bad rr kb kL wb wU val cond mv zr ms lo tw er en eu g0 rn wi zero z3 zl bi bn ki so an ml tl rt xx yn₀ yn₁ factor par old
  rcases cond with ⟨hi,hv⟩ | ⟨hi,hv⟩ | ⟨hi,hv⟩ <;>
   rcases val with hv0 | ⟨hv0,hv1⟩ | ⟨hv0,hv1⟩ <;>
   interval_cases r<;>first | omega | (interval_cases k<;>first | omega | (interval_cases w<;>omega))
 ·exact qs8 ml tl rt xx yn₀ yn₁ factor special par tw nw old an zn lo ii bi bn vn iv en eu er rn ki so gd zd ms mt mz ma ord qh qlo qodd qrel ge zz ve far
 ·exact qnH ml tl rt xx yn₀ yn₁ factor special par tw nw old an zn lo ii bi bn vn iv en eu er rn ki so gd zd ms mt mz ma ord qh qlo qodd qrel ge zz ve near
 ·exact qmg ml tl rt xx yn₀ yn₁ factor special par tw nw old an zn lo ii bi bn vn iv en eu er rn ki so gd zd ms mt mz ma ord qh qlo qodd qrel ge zz ve high
end
set_option maxHeartbeats 9200000 in
theorem xHx (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df₂:(J*e).derivative≠0)
 (j4:4<=j) (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)):
 NativeBill77 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)\/uoJ A B r:=by
 let y:=(alphaY (C A.eta) B.num B.den).map jK
 let a:=(jK A.eta)^2
 let P:=mpol y f
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=rationalDerivative v₀/v₀
 let χ:=rationalDerivative (ux6 A B)
 let J₃:=J^(2^(j-3))
 let e₃:=e^(2^(j-3))
 have gp:A.secondG B=J₃^(2^3):=by
  rw[gPow];unfold J₃;rw[<-pow_mul,<-pow_add,show j-3+3=j by omega]
 have dp:B.den=e₃^(2^3):=by
  rw[dPow];unfold e₃;rw[<-pow_mul,<-pow_add,show j-3+3=j by omega]
 let S₀:=why A B ∪ terminalSupport (rationalDerivative f/f) ∪ terminalSupport Λ ∪ terminalSupport l ∪ terminalSupport χ ∪ P.roots.toFinset
 have ac:=account data input j J e Jn en gPow dPow df₂ S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have fn:=Z5.nz df
 have dn:=wnJ f fn df S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have lc:terminalSupport l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have nddeg:=ucP.udu
 have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
 have nz:=plane_ne input.bn
 have nn':=plane_ne nn
 have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
  rw[ucW l S₀ lc]
  unfold l
  rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
   spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  rfl
 have hp:=at_frame data input j 0 (by omega) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have yn:y≠0:=
  (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr (uic (c:=C A.eta) B.coprime).ne_zero
 have ty:twist a y=0:=by
  have hh:y=alphaY (C (jK A.eta)) (B.num.map jK) (B.den.map jK):=by
   simp only[y,alphaY,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]
  rw[hh];exact tw_Y _ _ _
 have ey (x:L):ord x (ext (A.terminalY B))=(y.rootMultiplicity x:ℤ):=
  ucj _ _
 by_cases dlog:rationalDerivative v₀=0
 case neg =>
  left;apply NativeBill77.hPayNon73
  have hΛ:=wnJ v₀ (Z5.nz dlog) dlog S₀ (by dsimp only[S₀];intro x hx;simp[Λ,hx])
  change (∑ x∈S₀,ord x Λ)<=0 at hΛ
  have pt (x:L):
   let k:=ord x (ext A.terminalK)
   let y:=ord x (ext (A.terminalY B))
   let t:=2*ord x (ext (A.terminalD B))+y
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let i:=ucY D x
   let v:=udQ D x
   let d:=ord x (rationalDerivative f/f)
   0<=10009*(i)-1408*(uem D x)-8131*(v)+3162*(k)+2835*(t)-1142*(y)-1083*(w)-3021*(g)+3158*(d)+737*(ord x Λ+ord x l):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have md:=uqy data input x (hp x)
   have ft:=hp x
   rw[ai,av] at ft md
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=FlO data input x atx pr
   dsimp only
   rw[ai,av]
   have fee:=uAsG data input x e₃ dp hf pr dlog N.middle le_rfl
   have mm:=uA8z data input x
   rw[ai] at mm
   have vm:kind.threeCredit=1->N.leading=1/\2<=N.middle:=by
    intro he
    have hk:kind=.three:=by clear*-he;cases kind<;>simp [TerminalSiteKind.threeCredit] at he ⊢
    exact ⟨pr.three_leading hk,pr.three_middle hk⟩
   have res:=jsu ft j4 md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
    (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp fee.1 fee.2 mm vm
   simpa only [sub_eq_add_neg,neg_mul] using res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ =>pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  have hh:=Int.cast_le (R:=ℚ).mpr hΛ
  simp only[Int.cast_zero] at hh
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hh]
 by_cases bc:χ=0
 ·left;apply NativeBill77.hPayNo73
  have pt (x:L):
   let k:=ord x (ext A.terminalK)
   let y:=ord x (ext (A.terminalY B))
   let t:=2*ord x (ext (A.terminalD B))+y
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let i:=ucY D x
   let v:=udQ D x
   let d:=ord x (rationalDerivative f/f)
   0<=800*(i)-1452*(v)+400*(k)+800*(t)-400*(y)-775*(g)+400*(d):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have md:=uqy data input x (hp x)
   have ft:=hp x
   rw[ai,av] at ft md
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=FlO data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
    rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
    omega
   have fee:=(uAFB data x J₃ e₃ gp dp df hf pr dlog).1 bc
   have res:=uBRq ft j4 md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
    (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp par fee
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ =>pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,pp,dd]
 by_cases zero:twist a P=0
 ·have tw (x:L):(ord x (ext (A.terminalY B))+ord x f)%4<=1:=by
   rw[ey];exact (tw_local yn fn x a).1 zero
  obtain jh|jh|jh:j=4\/j=5\/6<=j:=by omega
  ·subst j
   let G:=ext (planeMap (A.secondG B))
   let h:ℤ:=16
   have charges (x:L):
    0<=uf0 4 J x/\ord x G-h<=uf0 4 J x/\
    (ord x G<=0\/h<=ord x G)/\(ord x G<=h\/2*h<=ord x G):=by
    have t:=uk9 4 J Jn x
    dsimp only at t
    rw[<-gPow,Nat.cast_pow,Nat.cast_ofNat] at t
    exact t.2.2.2
   have aux (x:L):
    (ord x G<=2*h\/3*h<=ord x G)/\(ord x G<=3*h\/4*h<=ord x G)/\
    (ord x G<=h\/3*h<=ord x G\/ord x G<=uf0 4 J x):=by
    have t:=uk9 4 J Jn x
    dsimp only at t
    rw[<-gPow,Nat.cast_pow,Nat.cast_ofNat] at t
    exact uAaZ (by positivity) t.2.1 t.2.2.1 (charges x).2.2.2
   have hdv16:16∣h:=by decide
   have hb:16<=h:=by decide
   have pt (x:L):=uBSt (hp x) (by decide) (uqy data input x (hp x)) (tw x)
    (height:=h) (by omega) hdv16 (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 (by rfl)
   left;apply ac.uAQJNative77 dn
   have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ =>pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] using pay
  ·subst j
   exact uCDD data input J e Jn en gPow dPow df₂ f df hf dlog bc tw
  left;exact uD2G data input j J e Jn en gPow dPow df₂ jh f df hf tw
 ·left
  have pt (x:L):
   let k:=ord x (ext A.terminalK)
   let y:=ord x (ext (A.terminalY B))
   let t:=2*ord x (ext (A.terminalD B))+y
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let i:=ucY D x
   let v:=udQ D x
   let d:=ord x (rationalDerivative f/f)
   0<=300*(i)-375*(v)+160*(k)+123*(t)-58*(y)-13*(w)-154*(g)+51*(d)-7*(ord x l)+109*(twcost a P x):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have md:=uqy data input x (hp x)
   have ft:=hp x
   rw[ai,av] at ft md
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=FlO data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
    rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
    omega
   have fee:=(uAFB data x J₃ e₃ gp dp df hf pr dlog).2 bc
   have res:=FZ9 ft j4 md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
    (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp par fee
     (show -((ord x (ext (A.terminalY B))+ord x f)%4)<=twcost a P x by rw[ey];exact ((tw_local yn fn x a).2 zero).2)
     (by rw[ey];intro hu;exact tw_near yn fn (add_one df) x a hu ty zero)
   rw[me]
   exact res
  refine NativeBill77.hPayYes73 ?_ ?_
  ·have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ =>pt x)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
   have pp:=Int.cast_le (R:=ℚ).mpr pay
   have dd:=Int.cast_le (R:=ℚ).mpr dn
   simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
   have yg:(∑x∈S₀,twcost a P x)<=0:=tw_sum a P S₀ (by dsimp only[S₀];intro x hx;simp[hx])
   have hh:=Int.cast_le (R:=ℚ).mpr yg
   simp only[Int.cast_zero] at hh
   linear_combination pp+300*ii-375*iv+80*ik+123*ir-58*ie +
    13*iw-167*ig+51*dd-7*ql+109*hh
  have log:=logSites77 data input true j 0 (by omega) (by omega) (by intro;omega)
   J e Jn en gPow dPow df₂ f df hf
  have ledger:=nativeLedger77 data input j J e Jn en gPow dPow df₂
  apply ledger.middleSites77 log j4 fn df hf gp dp dlog bc a P
   (fun x => by rw [ey];exact ((tw_local yn fn x a).2 zero).2)
   (fun x => by rw [ey];intro hu;exact tw_near yn fn (add_one df) x a hu ty zero) pt
end
section
section
variable {F:Type*} [Field F] [CharP F 2]
private theorem zPl (M J Ep source:F[X]) (j i:ℕ)
 (hlin:∀ n:ℕ,M.coeff n≠0->∃ r:ℕ,n=2 ^ r)
 (hloc:J ^ (2 ^ (j+2))=M*Ep ^ (2 ^ (j+2))+source)
 (lead:(2 ^ (j+2))*Ep.natDegree<=source.natDegree):
 4*(2 ^ j*(hasseD i J Ep).natDegree)<=4*(2 ^ j*Ep.natDegree)+source.natDegree:=by
 let ℓ:=2 ^ (j+2)
 have hℓ:ℓ=4*2 ^ j:=by unfold ℓ;rw[pow_add];ring
 have hid:=uAAy M J Ep source (j+2) i hloc
 change (hasseD i J Ep) ^ ℓ=_ at hid
 have hdeg_lhs:((hasseD i J Ep) ^ ℓ).natDegree=ℓ*(hasseD i J Ep).natDegree:=
  natDegree_pow _ _
 have hdeg1:(Ep ^ ℓ*hasseDeriv (i*ℓ) source).natDegree<=ℓ*Ep.natDegree+source.natDegree:=by
  calc
   (Ep ^ ℓ*hasseDeriv (i*ℓ) source).natDegree
    <=(Ep ^ ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _<=ℓ*Ep.natDegree+source.natDegree:=by
    rw[natDegree_pow];exact Nat.add_le_add_left (ufC.natDegree_hasseDeriv_le _ _) _
 have hdeg2:((hasseDeriv i Ep) ^ ℓ*source).natDegree<=ℓ*Ep.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i Ep) ^ ℓ*source).natDegree
    <=((hasseDeriv i Ep) ^ ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i Ep).natDegree+source.natDegree:=by rw[natDegree_pow]
   _<=ℓ*Ep.natDegree+source.natDegree:=
    Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (ufC.natDegree_hasseDeriv_le i Ep)) _
 have hdeg_sum:
  (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) Ep) ^ ℓ).natDegree<=
   ℓ*Ep.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1<=k:=(Finset.mem_Icc.mp hk).1
  have hpos:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=u2G M hlin (k*ℓ) hpos
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) Ep) ^ ℓ).natDegree
    <=(hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) Ep) ^ ℓ).natDegree:=natDegree_mul_le
   _<=0+ℓ*(hasseDeriv (i-k) Ep).natDegree:=by
    rw[natDegree_pow];exact Nat.add_le_add_right hM0 _
   _<=ℓ*Ep.natDegree:=by
    rw[zero_add];exact Nat.mul_le_mul_left ℓ (ufC.natDegree_hasseDeriv_le _ Ep)
 have hdeg3:
  (Ep ^ ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) Ep) ^ ℓ).natDegree<=
   2*(ℓ*Ep.natDegree):=by
  calc
   _<=(Ep ^ ℓ).natDegree +
    (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) Ep) ^ ℓ).natDegree:=
    natDegree_mul_le
   _<=ℓ*Ep.natDegree+ℓ*Ep.natDegree:=by
    rw[natDegree_pow];exact Nat.add_le_add_left hdeg_sum _
   _=2*(ℓ*Ep.natDegree):=by ring
 have htot:((hasseD i J Ep) ^ ℓ).natDegree<=ℓ*Ep.natDegree+source.natDegree:=by
  change ℓ*Ep.natDegree<=source.natDegree at lead
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (Ep ^ ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i Ep) ^ ℓ*source)).trans (max_le hdeg1 hdeg2)
  exact max_le ha (hdeg3.trans (by omega))
 rw[hdeg_lhs,hℓ] at htot
 have hl1:4*(2 ^ j*(hasseD i J Ep).natDegree)=4*2 ^ j*(hasseD i J Ep).natDegree:=by ring
 have hl2:4*(2 ^ j*Ep.natDegree)=4*2 ^ j*Ep.natDegree:=by ring
 omega
private theorem zkl (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (j:ℕ) (J e:K[X]) (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
 (i:ℕ):
 4*(2 ^ j*(hasseD i J e).natDegree)<=
  4*B.den.natDegree+(alphaY (C A.eta) B.num B.den).natDegree:=by
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*Y₁
 have Y_ne:Y₁≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have hpowEq:(2:ℕ) ^ (j+2)=2 ^ j*4:=by rw[pow_add];rfl
 have hloc:J ^ (2 ^ (j+2))=Ndom*e ^ (2 ^ (j+2))+source:=by
  have loc:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator
  rw[gd,ed,<- pow_mul,<- pow_mul,<- hpowEq] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have hlin:∀ n:ℕ,Ndom.coeff n≠0->∃ r:ℕ,n=2 ^ r:=by
  have ⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have hden:B.den.natDegree=2 ^ j*e.natDegree:=by rw[ed,natDegree_pow]
 have Ybound:=uAZZ (C A.eta) B.num B.den (natDegree_C _) B.den_ne
 have lead:4*B.den.natDegree<=Y₁.natDegree:=
  (Nat.mul_le_mul_left 4 (le_max_right _ _)).trans Ybound
 rw[hden,<- sd] at lead ⊢
 apply zPl Ndom J e source j i hlin hloc
 rw[hpowEq,mul_comm (2 ^ j) 4,mul_assoc]
 exact lead
private theorem zLL (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (j:ℕ) (J e:K[X]) (Jn:J≠0)
 (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
 (root:EL) (rn:root≠0)
 (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
 (sites:Finset L)
 (hR_sub:terminalSupport (hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) ⊆ sites)
 (hroot_sub:terminalSupport root ⊆ sites):
 4*((2 ^ j:ℕ):ℤ) *
  (∑ x∈sites,(ord x (hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) -
   |ord x root|))<=
  4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJn:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have hrel:=utr root rn
 obtain ⟨hPn,hQn,hcop,hord,_,_,_⟩:=hrel
 have hP_sub:P.roots.toFinset ⊆ sites:=Finset.subset_union_left.trans hroot_sub
 have hQ_sub:Q.roots.toFinset ⊆ sites:=Finset.subset_union_right.trans hroot_sub
 have hsum:=uCNW JL eL P Q hJn hPn hQn hcop hRn sites hR_sub hP_sub hQ_sub
 have hcongr:(∑ x∈sites,(ord x (hasseR JL eL P Q) - |ord x root|))=
  ∑ x∈sites,(ord x (hasseR JL eL P Q) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|):=by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw[hord x]
 rw[hcongr]
 have hcap1:=zkl A B j J e gd ed 1
 have hcap2:=zkl A B j J e gd ed 2
 have hd1:(hasseD 1 JL eL).natDegree=(hasseD 1 J e).natDegree:=by
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
 have hd2:(hasseD 2 JL eL).natDegree=(hasseD 2 J e).natDegree:=by
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
 rw[hd1,hd2] at hsum
 have h4H:(0:ℤ)<=4*((2 ^ j:ℕ):ℤ):=by positivity
 have hmul:=mul_le_mul_of_nonneg_left hsum h4H
 have hmax:4*((2 ^ j:ℕ):ℤ) *
  max ((hasseD 1 J e).natDegree:ℤ) ((hasseD 2 J e).natDegree:ℤ)<=
  4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rcases le_total ((hasseD 1 J e).natDegree:ℤ) ((hasseD 2 J e).natDegree:ℤ) with h | h
  ·rw[max_eq_right h,mul_assoc];exact_mod_cast hcap2
  ·rw[max_eq_left h,mul_assoc];exact_mod_cast hcap1
 exact hmul.trans hmax
end
set_option maxHeartbeats 4500000 in
theorem xdn (data:A.TerminalData B r) (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
 (df₂:(J*e).derivative≠0)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^1)):NativeBill77 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let m:=hasseR (J.map jK) (e.map jK) (ratModel f).num (ratModel f).denom
 let S:=((((why A B ∪ (mpol ((alphaY (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset) ∪ terminalSupport (ext (planeMap B.den))) ∪ ((alphaY (C A.eta) B.num B.den).map (algebraMap K L)).roots.toFinset) ∪ terminalSupport (rationalDerivative f/f)) ∪
  (terminalSupport m ∪ terminalSupport f)
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S
  (by intro x hx;dsimp only[S];simp[hx])
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)<=2 by decide)
  (wnJ f fn df S (Finset.subset_union_right.trans Finset.subset_union_left))
 have hp:=at_frame data input 3 1 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 3 J x=g-g%16:=zmW 3 (by decide) J Jn gPow x
 have gm (x:L):ord x (ext (planeMap (A.secondG B)))=8*((J.map jK).rootMultiplicity x:ℤ):=by
  rw[gPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne Jn)),ucj];rfl
 have em (x:L):ord x (ext (planeMap B.den))=8*((e.map jK).rootMultiplicity x:ℤ):=by
  rw[dPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne en)),ucj];rfl
 have aux (x:L):=hpass x (J.map jK) (e.map jK)
  ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
  ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) f fn df _ _ (gm x) (em x)
 have dz:=zGl A B r S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
 have je:IsCoprime (J.map jK) (e.map jK):=by
  have gj:J ∣ A.secondG B:=by rw [gPow];exact dvd_pow_self _ (by decide)
  have be:e ∣ B.den:=by rw [dPow];exact dvd_pow_self _ (by decide)
  have h:=((A.u8l B).of_isCoprime_of_dvd_left gj).of_isCoprime_of_dvd_right be
  exact h.map (Polynomial.mapRingHom jK)
 have billAux (a:L):=Bill77.auxiliary77 a (J.map jK) (e.map jK)
  ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
  ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) je f fn df _ _ (gm a) (em a)
 have ledger:=nativeLedger77 data input 3 J e Jn en gPow dPow df₂
 have log:=logSites77 data input true 3 1 (by decide) (by decide) (by intro;decide)
  J e Jn en gPow dPow df₂ f df hf
 by_cases mz:m=0
 ·have rise (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=8) (eh:ord x (ext (planeMap B.den))=0)
   (div:ord x f%4=0):2<=ord x (rationalDerivative f/f):=by
   obtain ⟨pn,qn,cop,ofr,lr,_⟩:=utr f fn
   obtain ⟨wn,wo⟩:=lr df
   have gj:(J.map jK).rootMultiplicity x=1:=by have:=gm x;clear*-this gh;omega
   have ge:(e.map jK).rootMultiplicity x=0:=by have:=em x;clear*-this eh;omega
   rw[wo,ofr]
   rw[ofr] at div
   exact ufC.uCEE x
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en)
    pn qn cop wn mz gj ge (Int.dvd_iff_emod_eq_zero.mpr div)
  rcases uBT4 input J e Jn en gPow dPow df₂ S with high|fee
  ·have nn (x:L):0<=u4H D x:=by unfold u4H;split<;>decide
   have evD (x:L) (zero:ord x f=0):ord x (rationalDerivative f / f)%2=0:=by
    have nn:rationalOdd f≠0:=by
     intro z
     apply df
     rw[rationalDerivative,z,zero_pow (by decide)]
    rw[ord_div x df fn,zero,sub_zero,rationalDerivative,ord_pow x nn]
    norm_num
    <;>omega
   have pt (x:L):=uCHL (uBBw data input x) (xOC (hp x) (u26 data input x)) (uqy data input x (hp x)) (hp x) ((aux x).2 mz) (evD x) (rise x) (nn x) (qp9 data input x)
   have kap:=ac.ik
   have rr:terminalCoordinates A B r 10+6<=2*terminalCoordinates A B r 1\/2*terminalCoordinates A B r 1<=terminalCoordinates A B r 10+4:=by
    rw[<-kap]
    change _<=2*(((D.W_F:ℤ)-5242874:ℤ):ℚ)\/2*(((D.W_F:ℤ)-5242874:ℤ):ℚ)<=_
    exact_mod_cast (show 2*(∑x∈S,ord x (ext A.terminalK))+6<=2*((D.W_F:ℤ)-5242874)\/2*((D.W_F:ℤ)-5242874)<=2*(∑x∈S,ord x (ext A.terminalK))+4 by omega)
   have vanish:=ledger.flatSites77 log fn df (fun a => (billAux a).1 mz)
   apply ac.uAQFNative77 (sites:=vanish) dn ⟨high,rr⟩ (qzd (A:=A) (B:=B) (r:=r) S)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
   simp only[<-eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   exact pay
  ·have pt (x:L):=uCHM (uBBw data input x) (xOC (hp x) (u26 data input x)) (uqy data input x (hp x)) (hp x) ((aux x).2 mz)
   have flat (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=8) (eh:ord x (ext (planeMap B.den))=0)
    (zero:ord x f=0):2<=ord x (rationalDerivative f/f)/\(4<=ord x (f+1)->6<=ord x (rationalDerivative f/f)):=by
    refine ⟨rise x gh eh (by rw[zero];decide),?_⟩
    intro nn
    have a0:=((aux x).2 mz zero (by omega) eh gh).2 nn
    clear*-a0;omega
   have jy:=(uDCN input J e Jn en gPow dPow S).1
   have alt:((0<=12*((terminalCoordinates A B r) 10/2)+4*uDegree (terminalCoordinates A B r)-16*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6*qDegree (terminalCoordinates A B r)+41*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-20*(terminalCoordinates A B r) 5-19*(terminalCoordinates A B r) 6+4*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+19*yDegree (terminalCoordinates A B r)/\0<=12*((terminalCoordinates A B r) 10/2)+4*uDegree (terminalCoordinates A B r)-16*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6*qDegree (terminalCoordinates A B r)+41*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-20*(terminalCoordinates A B r) 5-19*(terminalCoordinates A B r) 6+4*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+19*((2097152+33*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/96))):=by
    apply ac.pz3 dn dz jy fee
    have pt (x:L):=xz374 (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
   apply ac.uAQGNative77 (sites:=ledger.squareSites77 log fn df flat) alt dn fee
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
   simp only[<-eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   exact pay
 have cp:=zLL A B 3 J e Jn gPow dPow f fn mz S
  (Finset.subset_union_left.trans Finset.subset_union_right)
  (Finset.subset_union_right.trans Finset.subset_union_right)
 have ym:(32:ℚ)*((∑x∈S,ord x m-∑x∈S,|ord x f|:ℤ):ℚ)<=
  2*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
  have h:=Int.cast_le (R:=ℚ).mpr cp
  rw[Finset.sum_sub_distrib] at h
  push_cast at h ⊢
  rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at h
  unfold m
  linarith only[h]
 have extra (x:L) (gz:ord x (ext (planeMap (A.secondG B)))=0) (hu:ord x f%4=3):
  -1<=ord x m-|ord x f|:=by
  obtain ⟨pn,qn,cop,ofr,_⟩:=utr f fn
  have gj:(J.map jK).rootMultiplicity x=0:=by have:=gm x;clear*-this gz;omega
  rw[ofr] at hu ⊢
  exact ufC.uCNX x
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn cop mz gj hu
 rcases Fsz input J e Jn en gPow dPow S with ⟨high,h75⟩|fee
 ·have pt (x:L):=uCHJ (uBOC data input x) (uqy data input x (hp x)) (hp x) ((aux x).1 mz) (extra x)
  apply ac.u3hi63Native77 dn ym high h75
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  exact pay
 ·obtain ⟨dFee,cFee⟩:=uDCN input J e Jn en gPow dPow S
  have pt (x:L):=uCHK (uBOC data input x) (uqy data input x (hp x)) (hp x) ((aux x).1 mz) (extra x)
  have alt:((0<=287*((terminalCoordinates A B r) 10/2)+217*uDegree (terminalCoordinates A B r)-236*yDegree (terminalCoordinates A B r)-143*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-168*qDegree (terminalCoordinates A B r)+852*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-243*(terminalCoordinates A B r) 5-597*(terminalCoordinates A B r) 6+5*(terminalCoordinates A B r) 8-5*((uby.denominator (D.gj 2)).natDegree:ℚ)+90*0+46*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+54*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+162*((4*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/32)+259*yDegree (terminalCoordinates A B r)+35*0/\0<=287*((terminalCoordinates A B r) 10/2)+217*uDegree (terminalCoordinates A B r)-236*yDegree (terminalCoordinates A B r)-143*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-168*qDegree (terminalCoordinates A B r)+852*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-243*(terminalCoordinates A B r) 5-597*(terminalCoordinates A B r) 6+5*(terminalCoordinates A B r) 8-5*((uby.denominator (D.gj 2)).natDegree:ℚ)+90*0+46*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+54*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+162*((4*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/32)+259*((2097152+33*yDegree (terminalCoordinates A B r)+8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/96)+35*0/\0<=(1000009)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-240617)*((terminalCoordinates A B r) 5)+(-711393)*((terminalCoordinates A B r) 6)+(341864)*((terminalCoordinates A B r) 10/2)+(257976)*(uDegree (terminalCoordinates A B r))+(-176328)*(yDegree (terminalCoordinates A B r))+(-169881)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-200290)*(qDegree (terminalCoordinates A B r))+(106962)*(0)+(54635)*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4)+(204005)*((ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℚ))+(192951)*((2*((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)+yDegree (terminalCoordinates A B r))/32)+(41946)*(0))\/(0<=10009*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-2284)*(terminalCoordinates A B r) 5+(-7241)*(terminalCoordinates A B r) 6+2794*((terminalCoordinates A B r) 10/2)+3303*uDegree (terminalCoordinates A B r)+(-4907)*yDegree (terminalCoordinates A B r)+(-2284)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-1622)*qDegree (terminalCoordinates A B r)+1096*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+6537*yDegree (terminalCoordinates A B r)+2807*((4*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/32))):=by
   rcases zKj A B f df S ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
   ·right
    apply ac.pu3b dn ym dFee
    have pt (x:L):=jq9 (hp x) (uBOC data input x) (uqy data input x (hp x)) ((aux x).1 mz) (extra x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
   ·left
    refine ⟨?_,?_,?_⟩
    ·apply (ac.pu3a dn dz ym dFee fee tcap ?_).1
     have pt (x:L):=xS6 (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
     simp only[<-eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
     exact pay
    ·apply (ac.pu3a dn dz ym dFee fee tcap ?_).2
     have pt (x:L):=xS6 (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
     simp only[<-eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
     exact pay
    have vm (x:L):udQ D x=1->ord x (ext (planeMap (D.gj 2)))=1:=by
     obtain ⟨kind,atx⟩:=ujT D input.cap x
     obtain ⟨m0,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atx
     rw[atx.site_values.2.2]
     intro he
     exact pr.three_leading (by clear*-he;cases kind<;>simp [TerminalSiteKind.threeCredit] at he ⊢)
    apply ac.pu3a75 dn dz ym dFee fee tcap
    have pt (x:L):=jEB (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2 (xOC (hp x) (u26 data input x)) (vm x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
  have height (T₁ : Finset L) (hm:terminalSupport m ⊆ T₁) (hf' : terminalSupport f ⊆ T₁) :
   (32:ℚ)*((∑ a ∈ T₁,(ord a m - |ord a f|):ℤ):ℚ)<=
    2*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
   have h:=Int.cast_le (R:=ℚ).mpr (zLL A B 3 J e Jn gPow dPow f fn mz T₁ hm hf')
   push_cast at h ⊢
   rw [uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at h
   unfold m
   linear_combination h
  have massCover:terminalSupport (ext (planeMap (A.secondG B))) ⊆ S:=by
   intro a ha
   simp only [S,why,Finset.mem_union,ha,true_or]
  have third:=ledger.thirdSites77 log fn df m (fun a => (billAux a).2 mz) height S massCover
  apply ac.u3lo63Native77 (sites:=third) alt dn ym fee dFee cFee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  exact pay
theorem alternatives (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df₂:(J*e).derivative≠0):
 (NativeBill77 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)\/uoJ A B r)\/
  (4<=j/\∃ f:EL,rho data=f^(2^(j-2))):=by
 by_cases low:j<=1
 ·left;exact .inl (qh2 data input j J e Jn en gPow dPow df₂ (.inl low))
 by_cases mid:j=2
 ·subst j
  left;left
  by_cases z:rationalDerivative (rho data)=0
  ·exact qh2 data input 2 J e Jn en gPow dPow df₂
    (.inr ⟨rfl,(uh9 _).mp z⟩)
  have log:=logSites77 data input true 2 0 (by decide) (by decide) (by intro;decide)
   J e Jn en gPow dPow df₂ (rho data) z (by simp)
  have ledger:=nativeLedger77 data input 2 J e Jn en gPow dPow df₂
  exact FSW data input J e Jn en gPow dPow df₂ _ z (by simp)
   (ledger.fourthSites77 log (rho_ne data) z)
 have j3:3<=j:=by omega
 rcases uDHu data j j3 with h|h|⟨l,hl,f,fd,hf⟩
 ·obtain ⟨rfl,f,hf⟩:=h
  left;left
  by_cases der:rationalDerivative f=0
  ·obtain ⟨g,hg⟩:=(uh9 _).mp der
   exact FUM data input J e Jn en gPow dPow df₂ g (by rw[hf,hg,<-pow_mul])
  exact FNF data input J e Jn en gPow dPow df₂ f der hf
 ·exact .inr h
 left
 by_cases l0:l=0
 ·subst l
  by_cases h:j=3
  ·subst j;left;exact FW1 data input J e Jn en gPow dPow df₂ f fd hf
  exact xHx data input j J e Jn en gPow dPow df₂ (by omega) f fd hf
 rcases hl with ok|⟨rfl,rfl⟩
 ·exact FgF data input j J e Jn en gPow dPow df₂ l (by omega) ok f fd hf
 left;exact xdn data input J e Jn en gPow dPow df₂ f fd hf
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
structure NativeReceipt77 (data : A.TerminalData B r) (j : ℕ) (J : K[X]) : Prop where
 ledger:NativeLedger77 data j J
 bill:NativeBill77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree
theorem alternatives77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J ≠ 0) (en:e ≠ 0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df:(J*e).derivative ≠ 0) :
 (NativeReceipt77 data j J\/uoJ A B r)\/
  (4 ≤ j/\∃ f:EL,rho data=f^(2^(j-2))):=by
 rcases alternatives data input j J e Jn en gPow dPow df with (h|h)|h
 ·exact .inl (.inl ⟨nativeLedger77 data input j J e Jn en gPow dPow df,h⟩)
 ·exact .inl (.inr h)
 ·exact .inr h
/-- The extra tail condition in `uo7` can only decrease the number of
marked exceptional sites. -/
theorem tailCount77 (D:ubN):(uo7 D).card<=(urW D).card:=by
 apply Finset.card_le_card
 intro i hi
 simp only [uo7,Finset.mem_filter] at hi
 exact Finset.mem_filter.mpr ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1⟩
/-- Count each of the three disjoint classes of domain roots and each
exterior spot once. A positive integer order plus its parity is at least two. -/
theorem NativeLedger77.rootCount {data:A.TerminalData B r} {j:ℕ} {J:K[X]}
 (bill:NativeLedger77 data j J) :
 2*((D.n3:ℤ)+ucu.nativeExceptional D+(u2S D).card+(uiU.spots D).card)<=
  ((uby.denominator (D.gj 2)).natDegree:ℤ)+(D.gj 2).natDegree:=by
 let hi:=Finset.univ.filter fun i:BinaryIRSProfile.Index => 3<=D.k i
 let ex:=Finset.univ.filter fun i:BinaryIRSProfile.Index =>
  D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 let node:BinaryIRSProfile.Index ↪ L:=
  ⟨fun i => jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
 let selected:=((hi ∪ ex) ∪ u2S D).map node
 let roots:=selected ∪ uiU.spots D
 let S:=roots ∪ why A B
 let a:=fun x:L => ord x (ext (planeMap (D.gj 2)))
 have he:Disjoint hi ex:=by
  refine Finset.disjoint_left.mpr fun i lh le => ?_
  have u:=(Finset.mem_filter.mp lh).2
  have v:=(Finset.mem_filter.mp le).2.1
  omega
 have one:Disjoint (hi ∪ ex) (u2S D):=by
  refine Finset.disjoint_left.mpr fun i hu ho => ?_
  have u:=(Finset.mem_filter.mp ho).2.1
  rcases Finset.mem_union.mp hu with lh | le
  ·have v:=(Finset.mem_filter.mp lh).2
   omega
  ·have v:=(Finset.mem_filter.mp le).2.1
   omega
 have outside:Disjoint selected (uiU.spots D):=by
  refine Finset.disjoint_left.mpr fun x hx hs => ?_
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
  exact (Finset.mem_filter.mp hs).2.1 ⟨i,rfl⟩
 have total:(roots.card:ℤ)=(D.n3:ℤ)+ucu.nativeExceptional D+(u2S D).card+(uiU.spots D).card:=by
  unfold roots
  rw [Finset.card_union_of_disjoint outside]
  unfold selected
  rw [Finset.card_map,Finset.card_union_of_disjoint one,Finset.card_union_of_disjoint he]
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add]
  change ((hi.card:ℤ)+ex.card+(u2S D).card+(uiU.spots D).card)=_
  have heq:hi.card=D.n3:=by
   unfold ubN.n3 hi
   apply congrArg Finset.card
   ext i
   simp only [Finset.mem_filter]
  have eeq:ex.card=ucu.nativeExceptional D:=rfl
  rw [heq,eeq]
 have coeff (i:BinaryIRSProfile.Index)
  (zero:(D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0):0 < a (node i):=by
  rw [coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2] at zero
  change 0 < ord (jK (BinaryIRSProfile.domain i)) (ext (planeMap (D.gj 2)))
  rw [ucj,<- eq_rootMultiplicity_map (jK).injective]
  exact_mod_cast ((rootMultiplicity_pos D.ucc).mpr zero)
 have pos (x:L) (hx:x ∈ roots):0 < a x:=by
  rcases Finset.mem_union.mp hx with hn | hs
  ·obtain ⟨i,h,rfl⟩:=Finset.mem_map.mp hn
   rcases Finset.mem_union.mp h with h | h
   ·rcases Finset.mem_union.mp h with h | h
    ·have u:=(Finset.mem_filter.mp h).2
     have v:=bill.input.cap i
     have mem:node i ∈ uil D:=
      Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,rfl⟩
     have eq:=jfk data bill.input (node i) (by simp only [udQ,if_pos mem])
     exact lt_of_lt_of_eq (by decide:(0:ℤ) < 1) eq.symm
    ·apply coeff
     rw [(Finset.mem_filter.mp h).2.2,coeff_zero]
   ·exact coeff i (coeff_eq_zero_of_natDegree_lt (Finset.mem_filter.mp h).2.2.2.1)
  ·have nz:=(Polynomial.map_ne_zero_iff (jK).injective).mpr D.ucc
   have root:=(mem_roots nz).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hs).1)
   unfold a
   rw [ucj]
   exact_mod_cast ((rootMultiplicity_pos nz).mpr root)
 have ac:=bill.sums S Finset.subset_union_right
 have lead:(∑ x ∈ S,a x)=((D.gj 2).natDegree:ℤ):=by
  have eq:=ac.ia
  simp only [terminalCoordinates] at eq
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_natCast]
  exact eq
 have parity:(∑ x ∈ S,a x%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_natCast]
  exact ac.iz
 rw [<- total,<- lead,<- parity,<- Finset.sum_add_distrib]
 calc
  _=∑ _x ∈ roots,(2:ℤ):=by simp [mul_comm]
  _<=∑ x ∈ roots,(a x%2+a x):=by
   apply Finset.sum_le_sum
   intro x hx
   have h:=pos x hx
   omega
  _<=_:=by
   apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left:roots ⊆ S)
   intro x _ _
   unfold a
   rw [ucj]
   omega
