import ProximityPrize.SubmissionLower.LowRows107
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace SevenTen
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem flip10(F:Form k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
theorem flip20(F:Form k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
theorem flip21(F:Form k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
theorem flip30(F:Form k):pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm _ _ _
theorem flip31(F:Form k):pd 3 (pd 1 F)=pd 1 (pd 3 F):=pderiv_comm _ _ _
theorem flip32(F:Form k):pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm _ _ _
theorem naq3(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi))))))) Dp)
theorem nan1(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi)))))) Dp)
theorem nak6(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi))))) Dp)
theorem nan5(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi))))) Dp)
theorem nar3(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 1 (pd 2 (pd 3 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 3 hi)))) Dp)
theorem nar4(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 2 (pd 2 (pd 2 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 2 (index_lo 2 hi)))) Dp)
theorem nau3(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 3 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 3 (index_lo 3 hi))) Dp)
theorem naA4(hi:Raw.index H≤7):(pd 1 (pd 2 (pd 2 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 3 hi))) Dp)
theorem die2222(hi:Raw.index H≤7):(pd 2 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
theorem nbh5(hi:Raw.index H≤7):(pd 2 (pd 2 (pd 2 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 3 hi))) Dp)
theorem die233(hi:Raw.index H≤7):(pd 2 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)
theorem die333(hi:Raw.index H≤7):(pd 3 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)
theorem expand0(hi:Raw.index H≤7):
  (pd 0 (T H)) =
  (1)*T (pd 1 H) +
  (1)*z^1*T (pd 0 H):=by
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand1(hi:Raw.index H≤7):
  (pd 1 (T H)) =
  (-2)*T (pd 2 H) +
  (1)*z^2*T (pd 0 H):=by
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand2(hi:Raw.index H≤7):
  (pd 2 (T H)) =
  (6)*T (pd 3 H) +
  (1)*z^3*T (pd 0 H):=by
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand3(hi:Raw.index H≤7):
  (pd 3 (T H)) =
  (1)*z^4*T (pd 0 H):=by
 simp only[jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand00(hi:Raw.index H≤7):
  (pd 0 (pd 0 (T H))) =
  (1)*T (pd 1 (pd 1 H)) +
  (2)*z^1*T (pd 0 (pd 1 H)) +
  (1)*z^2*T (pd 0 (pd 0 H)):=by
 rw[expand0 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand01(hi:Raw.index H≤7):
  (pd 0 (pd 1 (T H))) =
  (-2)*T (pd 1 (pd 2 H)) +
  (-2)*z^1*T (pd 0 (pd 2 H)) +
  (1)*z^2*T (pd 0 (pd 1 H)) +
  (1)*z^3*T (pd 0 (pd 0 H)):=by
 rw[expand1 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand02(hi:Raw.index H≤7):
  (pd 0 (pd 2 (T H))) =
  (6)*T (pd 1 (pd 3 H)) +
  (6)*z^1*T (pd 0 (pd 3 H)) +
  (1)*z^3*T (pd 0 (pd 1 H)) +
  (1)*z^4*T (pd 0 (pd 0 H)):=by
 rw[expand2 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand03(hi:Raw.index H≤7):
  (pd 0 (pd 3 (T H))) =
  (1)*z^4*T (pd 0 (pd 1 H)) +
  (1)*z^5*T (pd 0 (pd 0 H)):=by
 rw[expand3 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand11(hi:Raw.index H≤7):
  (pd 1 (pd 1 (T H))) =
  (4)*T (pd 2 (pd 2 H)) +
  (-4)*z^2*T (pd 0 (pd 2 H)) +
  (1)*z^4*T (pd 0 (pd 0 H)):=by
 rw[expand1 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand12(hi:Raw.index H≤7):
  (pd 1 (pd 2 (T H))) =
  (-12)*T (pd 2 (pd 3 H)) +
  (6)*z^2*T (pd 0 (pd 3 H)) +
  (-2)*z^3*T (pd 0 (pd 2 H)) +
  (1)*z^5*T (pd 0 (pd 0 H)):=by
 rw[expand2 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand13(hi:Raw.index H≤7):
  (pd 1 (pd 3 (T H))) =
  (-2)*z^4*T (pd 0 (pd 2 H)) +
  (1)*z^6*T (pd 0 (pd 0 H)):=by
 rw[expand3 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand22(hi:Raw.index H≤7):
  (pd 2 (pd 2 (T H))) =
  (36)*T (pd 3 (pd 3 H)) +
  (12)*z^3*T (pd 0 (pd 3 H)) +
  (1)*z^6*T (pd 0 (pd 0 H)):=by
 rw[expand2 α β hi]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand23(hi:Raw.index H≤7):
  (pd 2 (pd 3 (T H))) =
  (6)*z^4*T (pd 0 (pd 3 H)) +
  (1)*z^7*T (pd 0 (pd 0 H)):=by
 rw[expand3 α β hi]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem na5W(hi:Raw.index H≤7):
  (pd 3 (pd 3 (T H))) =
  (1)*z^8*T (pd 0 (pd 0 H)):=by
 rw[expand3 α β hi]
 simp only[jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand000(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (T H)))) =
  (1)*T (pd 1 (pd 1 (pd 1 H))) +
  (3)*z^1*T (pd 0 (pd 1 (pd 1 H))) +
  (3)*z^2*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^3*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand00 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand001(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (T H)))) =
  (-2)*T (pd 1 (pd 1 (pd 2 H))) +
  (-4)*z^1*T (pd 0 (pd 1 (pd 2 H))) +
  (1)*z^2*T (pd 0 (pd 1 (pd 1 H))) +
  (-2)*z^2*T (pd 0 (pd 0 (pd 2 H))) +
  (2)*z^3*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand01 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand002(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 2 (T H)))) =
  (6)*T (pd 1 (pd 1 (pd 3 H))) +
  (12)*z^1*T (pd 0 (pd 1 (pd 3 H))) +
  (1)*z^3*T (pd 0 (pd 1 (pd 1 H))) +
  (6)*z^2*T (pd 0 (pd 0 (pd 3 H))) +
  (2)*z^4*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand02 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand003(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 3 (T H)))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 H))) +
  (2)*z^5*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand03 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand011(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 1 (T H)))) =
  (4)*T (pd 1 (pd 2 (pd 2 H))) +
  (4)*z^1*T (pd 0 (pd 2 (pd 2 H))) +
  (-4)*z^2*T (pd 0 (pd 1 (pd 2 H))) +
  (-4)*z^3*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand11 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand012(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 2 (T H)))) =
  (-12)*T (pd 1 (pd 2 (pd 3 H))) +
  (-12)*z^1*T (pd 0 (pd 2 (pd 3 H))) +
  (6)*z^2*T (pd 0 (pd 1 (pd 3 H))) +
  (-2)*z^3*T (pd 0 (pd 1 (pd 2 H))) +
  (6)*z^3*T (pd 0 (pd 0 (pd 3 H))) +
  (-2)*z^4*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand12 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand013(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 3 (T H)))) =
  (-2)*z^4*T (pd 0 (pd 1 (pd 2 H))) +
  (-2)*z^5*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand13 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand022(hi:Raw.index H≤7):
  (pd 0 (pd 2 (pd 2 (T H)))) =
  (36)*T (pd 1 (pd 3 (pd 3 H))) +
  (36)*z^1*T (pd 0 (pd 3 (pd 3 H))) +
  (12)*z^3*T (pd 0 (pd 1 (pd 3 H))) +
  (12)*z^4*T (pd 0 (pd 0 (pd 3 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand22 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand023(hi:Raw.index H≤7):
  (pd 0 (pd 2 (pd 3 (T H)))) =
  (6)*z^4*T (pd 0 (pd 1 (pd 3 H))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 3 H))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand23 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem nbj8(hi:Raw.index H≤7):
  (pd 0 (pd 3 (pd 3 (T H)))) =
  (1)*z^8*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[na5W α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand111(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 1 (T H)))) =
  (-8)*T (pd 2 (pd 2 (pd 2 H))) +
  (12)*z^2*T (pd 0 (pd 2 (pd 2 H))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand11 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand112(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 2 (T H)))) =
  (24)*T (pd 2 (pd 2 (pd 3 H))) +
  (-24)*z^2*T (pd 0 (pd 2 (pd 3 H))) +
  (4)*z^3*T (pd 0 (pd 2 (pd 2 H))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 3 H))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand12 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand113(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 3 (T H)))) =
  (4)*z^4*T (pd 0 (pd 2 (pd 2 H))) +
  (-4)*z^6*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand13 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand122(hi:Raw.index H≤7):
  (pd 1 (pd 2 (pd 2 (T H)))) =
  (36)*z^2*T (pd 0 (pd 3 (pd 3 H))) +
  (-24)*z^3*T (pd 0 (pd 2 (pd 3 H))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 3 H))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand22 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die233 hi]
 all_goals ring1
theorem expand123(hi:Raw.index H≤7):
  (pd 1 (pd 2 (pd 3 (T H)))) =
  (-12)*z^4*T (pd 0 (pd 2 (pd 3 H))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 3 H))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand23 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem na18(hi:Raw.index H≤7):
  (pd 2 (pd 2 (pd 2 (T H)))) =
  (108)*z^3*T (pd 0 (pd 3 (pd 3 H))) +
  (18)*z^6*T (pd 0 (pd 0 (pd 3 H))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand22 α β hi]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die333 hi]
 all_goals ring1
theorem expand0000(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (T H))))) =
  (1)*T (pd 1 (pd 1 (pd 1 (pd 1 H)))) +
  (4)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
  (6)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0001(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (T H))))) =
  (-2)*T (pd 1 (pd 1 (pd 1 (pd 2 H)))) +
  (-6)*z^1*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
  (1)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
  (-6)*z^2*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (3)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (-2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (3)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand001 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0002(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) =
  (6)*T (pd 1 (pd 1 (pd 1 (pd 3 H)))) +
  (18)*z^1*T (pd 0 (pd 1 (pd 1 (pd 3 H)))) +
  (1)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
  (18)*z^2*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (3)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (6)*z^3*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (3)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand002 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0003(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
  (3)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (3)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand003 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0011(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) =
  (4)*T (pd 1 (pd 1 (pd 2 (pd 2 H)))) +
  (8)*z^1*T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
  (-4)*z^2*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
  (4)*z^2*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-8)*z^3*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (-4)*z^4*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (2)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand011 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0012(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) =
  (-12)*T (pd 1 (pd 1 (pd 2 (pd 3 H)))) +
  (-24)*z^1*T (pd 0 (pd 1 (pd 2 (pd 3 H)))) +
  (6)*z^2*T (pd 0 (pd 1 (pd 1 (pd 3 H)))) +
  (-2)*z^3*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
  (-12)*z^2*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (12)*z^3*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (-4)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-2)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (2)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand012 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0013(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) =
  (-2)*z^4*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand013 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0022(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) =
  (72)*z^1*T (pd 0 (pd 1 (pd 3 (pd 3 H)))) +
  (12)*z^3*T (pd 0 (pd 1 (pd 1 (pd 3 H)))) +
  (36)*z^2*T (pd 0 (pd 0 (pd 3 (pd 3 H)))) +
  (24)*z^4*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand022 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nau3 hi]
 all_goals ring1
theorem na0P(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) =
  (6)*z^4*T (pd 0 (pd 1 (pd 1 (pd 3 H)))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (2)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand023 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem na0Q(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 3 (pd 3 (T H))))) =
  (1)*z^8*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[nbj8 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0111(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) =
  (-8)*T (pd 1 (pd 2 (pd 2 (pd 2 H)))) +
  (-8)*z^1*T (pd 0 (pd 2 (pd 2 (pd 2 H)))) +
  (12)*z^2*T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
  (12)*z^3*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (-6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0112(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) =
  (24)*z^1*T (pd 0 (pd 2 (pd 2 (pd 3 H)))) +
  (-24)*z^2*T (pd 0 (pd 1 (pd 2 (pd 3 H)))) +
  (4)*z^3*T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
  (-24)*z^3*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (4)*z^4*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-4)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand112 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,naA4 hi]
 all_goals ring1
theorem expand0113(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) =
  (4)*z^4*T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
  (4)*z^5*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-4)*z^6*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (-4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand113 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0122(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) =
  (36)*z^2*T (pd 0 (pd 1 (pd 3 (pd 3 H)))) +
  (-24)*z^3*T (pd 0 (pd 1 (pd 2 (pd 3 H)))) +
  (36)*z^3*T (pd 0 (pd 0 (pd 3 (pd 3 H)))) +
  (-24)*z^4*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand122 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem nbj7(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 2 (pd 3 (T H))))) =
  (-12)*z^4*T (pd 0 (pd 1 (pd 2 (pd 3 H)))) +
  (-12)*z^5*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-2)*z^8*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand123 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem na17(hi:Raw.index H≤7):
  (pd 0 (pd 2 (pd 2 (pd 2 (T H))))) =
  (108)*z^3*T (pd 0 (pd 1 (pd 3 (pd 3 H)))) +
  (108)*z^4*T (pd 0 (pd 0 (pd 3 (pd 3 H)))) +
  (18)*z^6*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (18)*z^7*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[na18 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand1111(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) =
  (-32)*z^2*T (pd 0 (pd 2 (pd 2 (pd 2 H)))) +
  (24)*z^4*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand111 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
 all_goals ring1
theorem expand1112(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) =
  (72)*z^2*T (pd 0 (pd 2 (pd 2 (pd 3 H)))) +
  (-8)*z^3*T (pd 0 (pd 2 (pd 2 (pd 2 H)))) +
  (-36)*z^4*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand112 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nbh5 hi]
 all_goals ring1
theorem na5U(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) =
  (-8)*z^4*T (pd 0 (pd 2 (pd 2 (pd 2 H)))) +
  (12)*z^6*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand113 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand00000(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))) =
  (1)*T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (5)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (10)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (10)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand00001(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))) =
  (-2)*T (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
  (-8)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
  (1)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (-12)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (4)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (-8)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-2)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (4)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0001 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand00002(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) =
  (6)*T (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))) +
  (24)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) +
  (1)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (36)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (4)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (24)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (4)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0002 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand00003(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0003 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand00011(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) =
  (4)*T (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))) +
  (12)*z^1*T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) +
  (-4)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
  (12)*z^2*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (-12)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-12)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (3)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (3)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0011 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand00012(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) =
  (-36)*z^1*T (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H))))) +
  (6)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) +
  (-2)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
  (-36)*z^2*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) +
  (18)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (-12)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
  (18)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (-6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (3)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (3)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0012 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar3 hi]
 all_goals ring1
theorem expand00013(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) =
  (-2)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
  (-6)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (-6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (3)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (3)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0013 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand00022(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) =
  (12)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) +
  (108)*z^2*T (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H))))) +
  (36)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (36)*z^3*T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))) +
  (36)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (3)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (3)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0022 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nau3 hi]
 all_goals ring1
theorem expand00023(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) =
  (6)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) +
  (18)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (18)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (3)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (3)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[na0P α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem nbj4(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))) =
  (1)*z^8*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (3)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (3)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[na0Q α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand00111(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) =
  (-16)*z^1*T (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))) +
  (12)*z^2*T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) +
  (-8)*z^2*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
  (24)*z^3*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (12)*z^4*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar4 hi]
 all_goals ring1
theorem expand00112(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) =
  (-24)*z^2*T (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H))))) +
  (4)*z^3*T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) +
  (24)*z^2*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H))))) +
  (-48)*z^3*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) +
  (8)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (-24)*z^4*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
  (4)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (-4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (2)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0112 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,naA4 hi]
 all_goals ring1
theorem expand00113(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) =
  (4)*z^4*T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) +
  (8)*z^5*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (-4)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (4)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-8)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0113 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand00122(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) =
  (-24)*z^3*T (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H))))) +
  (72)*z^3*T (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H))))) +
  (-48)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (36)*z^4*T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))) +
  (-24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
  (24)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (-4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (-2)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0122 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nau3 hi]
 all_goals ring1
theorem expand00123(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H)))))) =
  (-12)*z^4*T (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H))))) +
  (-24)*z^5*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (-12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (-4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (-2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (2)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[nbj7 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand00222(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H)))))) =
  (216)*z^4*T (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H))))) +
  (18)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (108)*z^5*T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))) +
  (36)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (18)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (2)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[na17 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nau3 hi]
 all_goals ring1
theorem expand01111(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) =
  (-32)*z^2*T (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))) +
  (-32)*z^3*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
  (24)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (-8)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand1111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem nbj6(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) =
  (-8)*z^3*T (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))) +
  (72)*z^3*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H))))) +
  (-8)*z^4*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
  (-36)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (-36)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
  (12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (-6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (-6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand1112 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,naA4 hi]
 all_goals ring1
theorem nb3s(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) =
  (-8)*z^4*T (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))) +
  (-8)*z^5*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
  (12)*z^6*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (-6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[na5U α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand11111(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) =
  (-80)*z^4*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
  (40)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand1111 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
 all_goals ring1
theorem expand11112(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) =
  (144)*z^4*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H))))) +
  (-32)*z^5*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
  (-48)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
  (24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (-8)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand1112 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nbh5 hi,die2222 hi]
 all_goals ring1
theorem expand000000(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))) =
  (1)*T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (6)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (15)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (20)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (15)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand000001(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) =
  (-2)*T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (-10)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (-20)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (5)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (-20)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (10)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-10)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (10)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-2)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (5)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00001 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand000002(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) =
  (30)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (1)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (60)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (5)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (60)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (10)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (30)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (10)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (5)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00002 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nak6 hi]
 all_goals ring1
theorem expand000003(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (5)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (10)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (10)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (5)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00003 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand000011(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) =
  (16)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (-4)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (24)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (-16)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (16)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (-24)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (4)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (4)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-16)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-4)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00011 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan5 hi]
 all_goals ring1
theorem expand000012(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) =
  (6)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (-2)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (-72)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))) +
  (24)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (-8)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (-48)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) +
  (36)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (-12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (4)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-12)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
  (24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00012 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar3 hi]
 all_goals ring1
theorem expand000013(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) =
  (-2)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (-8)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (-12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-8)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-2)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00013 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand000022(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) =
  (12)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (48)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (144)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))) +
  (72)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (36)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) +
  (48)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00022 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nau3 hi]
 all_goals ring1
theorem expand000023(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) =
  (6)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (24)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (4)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00023 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem na16(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) =
  (1)*z^8*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (4)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[nbj4 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand000111(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) =
  (12)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (-24)*z^2*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))) +
  (36)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (-8)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
  (36)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (-18)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-18)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (3)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (3)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar4 hi]
 all_goals ring1
theorem expand000112(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))) =
  (4)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (-72)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))) +
  (12)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (24)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))) +
  (-72)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (18)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (-12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
  (4)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (18)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (-12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (3)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (3)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00112 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar3 hi,naA4 hi]
 all_goals ring1
theorem expand000113(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) =
  (4)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (-4)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (-12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (3)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (3)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00113 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand000122(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))) =
  (-72)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (108)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))) +
  (-72)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) +
  (36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (-6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (36)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) +
  (-24)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
  (36)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (-6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (3)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (3)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00122 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar3 hi,nau3 hi]
 all_goals ring1
theorem expand000123(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H))))))) =
  (-36)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (-36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) +
  (18)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (-6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
  (18)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (-6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (3)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-2)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (3)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00123 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar3 hi]
 all_goals ring1
theorem expand000222(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H))))))) =
  (18)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (324)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))) +
  (54)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (108)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) +
  (54)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (3)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (18)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (3)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00222 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nau3 hi]
 all_goals ring1
theorem expand001111(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) =
  (-64)*z^3*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))) +
  (24)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (-32)*z^4*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
  (48)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (24)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-16)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-8)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand01111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar4 hi]
 all_goals ring1
theorem na5T(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) =
  (-16)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))) +
  (-36)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (72)*z^4*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))) +
  (-8)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
  (-72)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) +
  (24)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (-6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (-36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (-12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (2)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[nbj6 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar4 hi,naA4 hi]
 all_goals ring1
theorem na25(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) =
  (-16)*z^5*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))) +
  (12)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
  (24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (-6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (2)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[nb3s α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar4 hi]
 all_goals ring1
theorem expand011111(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) =
  (-80)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))) +
  (-80)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
  (40)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (40)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (-10)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand11111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand011112(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) =
  (-32)*z^5*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))) +
  (144)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))) +
  (-32)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
  (-48)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) +
  (24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (-48)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
  (24)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (-8)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-8)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand11112 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,naA4 hi]
 all_goals ring1
theorem nbj9(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) =
  (-160)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
  (60)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-12)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand11111 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
 all_goals ring1
theorem expand0000000(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) =
  (1)*T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (7)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (21)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (35)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (35)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (21)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (7)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0000001(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) =
  (-12)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-30)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (6)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-40)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (15)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-30)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (20)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (-12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (15)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000001 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan1 hi]
 all_goals ring1
theorem expand0000002(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) =
  (1)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (90)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (120)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (15)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (90)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (20)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (36)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (15)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000002 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nak6 hi]
 all_goals ring1
theorem expand0000003(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (15)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (20)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (15)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000003 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0000011(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) =
  (-4)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (40)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-20)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (40)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-40)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (5)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (20)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (-40)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (10)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (4)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (-20)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (10)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (5)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000011 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan5 hi]
 all_goals ring1
theorem expand0000012(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))) =
  (-2)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (30)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (-10)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-120)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H))))))) +
  (60)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (-20)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (5)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-60)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) +
  (60)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (-20)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (10)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (-12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
  (30)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (-10)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (-2)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (5)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000012 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nak6 hi,nar3 hi]
 all_goals ring1
theorem expand0000013(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) =
  (-2)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (-10)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-20)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (5)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-20)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (-10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (10)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (5)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000013 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0000022(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) =
  (60)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (120)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (5)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (180)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H))))))) +
  (120)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (36)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) +
  (60)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (10)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (5)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000022 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nak6 hi,nau3 hi]
 all_goals ring1
theorem na22(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) =
  (30)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (60)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (5)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (60)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (10)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (30)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (10)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (5)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000023 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nak6 hi]
 all_goals ring1
theorem na5Q(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))))) =
  (1)*z^8*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (5)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (10)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (10)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (5)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[na16 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0000111(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) =
  (48)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (-32)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))))) +
  (72)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-8)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) +
  (48)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (-36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (-24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan5 hi,nar4 hi]
 all_goals ring1
theorem expand0000112(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))) =
  (16)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (-144)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H))))))) +
  (24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (-16)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (24)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H))))))) +
  (-96)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) +
  (16)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (-24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (-24)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (-16)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (-4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (4)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000112 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan5 hi,nar3 hi,naA4 hi]
 all_goals ring1
theorem na5R(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) =
  (16)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-4)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (24)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-16)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (16)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (-24)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (-16)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-4)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (4)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000113 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan5 hi]
 all_goals ring1
theorem nb3n(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))))) =
  (12)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (-144)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H))))))) +
  (48)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (-8)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (144)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H))))))) +
  (-96)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) +
  (72)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (-12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) +
  (-24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
  (48)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (-8)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (-2)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (4)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000122 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar3 hi,nau3 hi]
 all_goals ring1
theorem expand0001111(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) =
  (24)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-96)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))))) +
  (72)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (-32)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) +
  (72)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (-24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (-24)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (3)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-8)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (3)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand001111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar4 hi]
 all_goals ring1
theorem nb3o(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))))) =
  (12)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))))) +
  (-108)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H))))))) +
  (36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (-6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (72)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H))))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) +
  (-108)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) +
  (36)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (18)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (-18)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (-36)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
  (12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (18)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (-18)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (3)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (-6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (3)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[na5T α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar4 hi,nar3 hi,naA4 hi]
 all_goals ring1
theorem nbj2(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))))) =
  (12)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-24)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))))) +
  (36)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (-8)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) +
  (36)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (-18)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (-18)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (3)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-6)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (3)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[na25 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar4 hi]
 all_goals ring1
theorem na24(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) =
  (-160)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))))) +
  (40)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-80)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) +
  (80)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (-10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (40)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (-20)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-10)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (2)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand011111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar4 hi]
 all_goals ring1
theorem nbj5(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) =
  (-160)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))))) +
  (-160)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) +
  (60)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (60)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (-12)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (-12)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[nbj9 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand00000000(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) =
  (8)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (28)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (56)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (70)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (56)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (28)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (8)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,naq3 hi]
 all_goals ring1
theorem expand00000001(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) =
  (1)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-42)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (7)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-70)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (21)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-70)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (35)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-42)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (35)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-14)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (21)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (7)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000001 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan1 hi]
 all_goals ring1
theorem expand00000002(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) =
  (1)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (7)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (210)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (21)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (210)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (35)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (126)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (35)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (42)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (21)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (7)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000002 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nak6 hi]
 all_goals ring1
theorem expand00000003(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (7)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (21)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (35)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (35)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (21)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (7)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000003 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand00000011(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) =
  (-24)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (80)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-60)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (60)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-80)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (15)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-60)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (20)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (4)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (15)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000011 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan1 hi,nan5 hi]
 all_goals ring1
theorem expand00000012(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))) =
  (-12)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (90)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-30)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-180)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))))) +
  (120)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-40)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (15)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-72)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) +
  (90)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-30)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (20)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
  (36)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (-12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (15)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (-2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000012 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan1 hi,nak6 hi,nar3 hi]
 all_goals ring1
theorem expand00000013(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) =
  (-12)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-30)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-40)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (15)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-30)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (20)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (15)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-2)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (6)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000013 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan1 hi]
 all_goals ring1
theorem expand00000022(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) =
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (180)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (240)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (15)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (216)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))))) +
  (180)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (20)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) +
  (72)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (15)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (6)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000022 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nak6 hi,nau3 hi]
 all_goals ring1
theorem expand00000023(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) =
  (1)*z^7*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (90)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (120)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (15)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (90)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (20)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (36)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (15)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (6)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[na22 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nak6 hi]
 all_goals ring1
theorem expand00000111(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) =
  (-6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (120)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-30)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-40)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))) +
  (120)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-60)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (5)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-8)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
  (60)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-60)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-30)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (10)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (5)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan5 hi,nar4 hi]
 all_goals ring1
theorem expand00000112(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))))) =
  (-4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (40)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (30)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-20)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-240)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))))) +
  (40)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (60)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-40)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (5)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))))) +
  (-120)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) +
  (20)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (60)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-40)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (10)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
  (4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (30)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (-20)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (10)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (-4)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (5)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000112 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan5 hi,nak6 hi,nar3 hi,naA4 hi]
 all_goals ring1
theorem na0g(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) =
  (-4)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (40)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-20)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (40)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-40)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (5)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (20)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-40)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (10)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-20)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (10)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-4)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (5)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[na5R α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan5 hi]
 all_goals ring1
theorem expand00000122(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))))) =
  (-2)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (60)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-10)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-240)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))))) +
  (120)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-20)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (5)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (180)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))))) +
  (-120)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) +
  (120)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-20)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (10)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (36)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) +
  (-24)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
  (60)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (-10)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (10)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (12)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (-2)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (5)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[nb3n α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nak6 hi,nar3 hi,nau3 hi]
 all_goals ring1
theorem expand00001111(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) =
  (96)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (-128)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))) +
  (144)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-32)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-32)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
  (96)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-48)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (24)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-32)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-8)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (4)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0001111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan5 hi,nar4 hi]
 all_goals ring1
theorem nb3m(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))))) =
  (48)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (-32)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))) +
  (-216)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))))) +
  (72)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-24)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (72)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))))) +
  (-8)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
  (-144)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) +
  (48)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (36)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-36)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (4)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-36)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
  (12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (24)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (-24)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (6)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (-6)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (4)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[nb3o α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan5 hi,nar4 hi,nar3 hi,naA4 hi]
 all_goals ring1
theorem naU8(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) =
  (40)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-240)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))) +
  (120)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (-80)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
  (120)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-30)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (40)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-30)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (3)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-10)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (3)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[na24 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar4 hi]
 all_goals ring1
end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
