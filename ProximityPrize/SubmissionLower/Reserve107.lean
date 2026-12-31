import ProximityPrize.SubmissionLower.OrdinaryTen
import ProximityPrize.SubmissionLower.FlexibleHalt
import ProximityPrize.SubmissionLower.RowBounds
import ProximityPrize.SubmissionLower.Odd107
import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.CoverPack
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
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
namespace QuadJ
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
private theorem flip10(F:Form k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
private theorem flip20(F:Form k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
private theorem flip21(F:Form k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
private theorem flip30(F:Form k):pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm _ _ _
private theorem flip31(F:Form k):pd 3 (pd 1 F)=pd 1 (pd 3 F):=pderiv_comm _ _ _
private theorem flip32(F:Form k):pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm _ _ _
private theorem die1111111(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) Dp)
private theorem die111112(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) Dp)
private theorem die11122(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) Dp)
private theorem die1222(hi:Raw.index H≤6):(pd 1 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
private theorem die133(hi:Raw.index H≤6):(pd 1 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)
private theorem die2222(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
private theorem die233(hi:Raw.index H≤6):(pd 2 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)
private theorem expand0(hi:Raw.index H≤6):
  (pd 0 (T H)) =
  (1)*T (pd 1 H) +
  (1)*z^1*T (pd 0 H):=by
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand1(hi:Raw.index H≤6):
  (pd 1 (T H)) =
  (-2)*T (pd 2 H) +
  (1)*z^2*T (pd 0 H):=by
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand2(hi:Raw.index H≤6):
  (pd 2 (T H)) =
  (6)*T (pd 3 H) +
  (1)*z^3*T (pd 0 H):=by
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand3(hi:Raw.index H≤6):
  (pd 3 (T H)) =
  (1)*z^4*T (pd 0 H):=by
 simp only[jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand00(hi:Raw.index H≤6):
  (pd 0 (pd 0 (T H))) =
  (1)*T (pd 1 (pd 1 H)) +
  (2)*z^1*T (pd 0 (pd 1 H)) +
  (1)*z^2*T (pd 0 (pd 0 H)):=by
 rw[expand0 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand01(hi:Raw.index H≤6):
  (pd 0 (pd 1 (T H))) =
  (-2)*T (pd 1 (pd 2 H)) +
  (-2)*z^1*T (pd 0 (pd 2 H)) +
  (1)*z^2*T (pd 0 (pd 1 H)) +
  (1)*z^3*T (pd 0 (pd 0 H)):=by
 rw[expand1 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand03(hi:Raw.index H≤6):
  (pd 0 (pd 3 (T H))) =
  (1)*z^4*T (pd 0 (pd 1 H)) +
  (1)*z^5*T (pd 0 (pd 0 H)):=by
 rw[expand3 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand11(hi:Raw.index H≤6):
  (pd 1 (pd 1 (T H))) =
  (4)*T (pd 2 (pd 2 H)) +
  (-4)*z^2*T (pd 0 (pd 2 H)) +
  (1)*z^4*T (pd 0 (pd 0 H)):=by
 rw[expand1 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand13(hi:Raw.index H≤6):
  (pd 1 (pd 3 (T H))) =
  (-2)*z^4*T (pd 0 (pd 2 H)) +
  (1)*z^6*T (pd 0 (pd 0 H)):=by
 rw[expand3 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand22(hi:Raw.index H≤6):
  (pd 2 (pd 2 (T H))) =
  (36)*T (pd 3 (pd 3 H)) +
  (12)*z^3*T (pd 0 (pd 3 H)) +
  (1)*z^6*T (pd 0 (pd 0 H)):=by
 rw[expand2 α β hi]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand23(hi:Raw.index H≤6):
  (pd 2 (pd 3 (T H))) =
  (6)*z^4*T (pd 0 (pd 3 H)) +
  (1)*z^7*T (pd 0 (pd 0 H)):=by
 rw[expand3 α β hi]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand000(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (T H)))) =
  (1)*T (pd 1 (pd 1 (pd 1 H))) +
  (3)*z^1*T (pd 0 (pd 1 (pd 1 H))) +
  (3)*z^2*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^3*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand00 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand001(hi:Raw.index H≤6):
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
private theorem expand003(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 3 (T H)))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 H))) +
  (2)*z^5*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand03 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand011(hi:Raw.index H≤6):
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
private theorem expand013(hi:Raw.index H≤6):
  (pd 0 (pd 1 (pd 3 (T H)))) =
  (-2)*z^4*T (pd 0 (pd 1 (pd 2 H))) +
  (-2)*z^5*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand13 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand022(hi:Raw.index H≤6):
  (pd 0 (pd 2 (pd 2 (T H)))) =
  (36)*z^1*T (pd 0 (pd 3 (pd 3 H))) +
  (12)*z^3*T (pd 0 (pd 1 (pd 3 H))) +
  (12)*z^4*T (pd 0 (pd 0 (pd 3 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand22 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die133 hi]
 all_goals ring1
private theorem expand023(hi:Raw.index H≤6):
  (pd 0 (pd 2 (pd 3 (T H)))) =
  (6)*z^4*T (pd 0 (pd 1 (pd 3 H))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 3 H))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand23 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand111(hi:Raw.index H≤6):
  (pd 1 (pd 1 (pd 1 (T H)))) =
  (-8)*T (pd 2 (pd 2 (pd 2 H))) +
  (12)*z^2*T (pd 0 (pd 2 (pd 2 H))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand11 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand113(hi:Raw.index H≤6):
  (pd 1 (pd 1 (pd 3 (T H)))) =
  (4)*z^4*T (pd 0 (pd 2 (pd 2 H))) +
  (-4)*z^6*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand13 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand122(hi:Raw.index H≤6):
  (pd 1 (pd 2 (pd 2 (T H)))) =
  (36)*z^2*T (pd 0 (pd 3 (pd 3 H))) +
  (-24)*z^3*T (pd 0 (pd 2 (pd 3 H))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 3 H))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand22 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die233 hi]
 all_goals ring1
private theorem expand123(hi:Raw.index H≤6):
  (pd 1 (pd 2 (pd 3 (T H)))) =
  (-12)*z^4*T (pd 0 (pd 2 (pd 3 H))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 3 H))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand23 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand0000(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (T H))))) =
  (1)*T (pd 1 (pd 1 (pd 1 (pd 1 H)))) +
  (4)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
  (6)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand0001(hi:Raw.index H≤6):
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
private theorem expand0003(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
  (3)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (3)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand003 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand0011(hi:Raw.index H≤6):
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
private theorem expand0013(hi:Raw.index H≤6):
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
private theorem expand0111(hi:Raw.index H≤6):
  (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) =
  (-8)*z^1*T (pd 0 (pd 2 (pd 2 (pd 2 H)))) +
  (12)*z^2*T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
  (12)*z^3*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (-6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem expand0113(hi:Raw.index H≤6):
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
private theorem expand1111(hi:Raw.index H≤6):
  (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) =
  (-32)*z^2*T (pd 0 (pd 2 (pd 2 (pd 2 H)))) +
  (24)*z^4*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand111 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
 all_goals ring1
private theorem expand00000(hi:Raw.index H≤6):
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
private theorem expand00001(hi:Raw.index H≤6):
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
private theorem expand00003(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0003 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand00011(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) =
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
 all_goals ring1
private theorem expand00013(hi:Raw.index H≤6):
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
private theorem expand00111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) =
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem expand00113(hi:Raw.index H≤6):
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
private theorem expand01111(hi:Raw.index H≤6):
  (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) =
  (-32)*z^3*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
  (24)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (-8)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand1111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem expand11111(hi:Raw.index H≤6):
  (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) =
  (-80)*z^4*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
  (40)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand1111 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
 all_goals ring1
private theorem expand000000(hi:Raw.index H≤6):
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
private theorem expand000001(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) =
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
 all_goals ring1
private theorem expand000003(hi:Raw.index H≤6):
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
private theorem expand000011(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) =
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
 all_goals ring1
private theorem expand000013(hi:Raw.index H≤6):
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
private theorem expand000111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) =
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
 all_goals ring1
private theorem expand000113(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) =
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
 all_goals ring1
private theorem expand001111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) =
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem expand011111(hi:Raw.index H≤6):
  (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) =
  (-80)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
  (40)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (40)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (-10)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand11111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem expand0000000(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) =
  (7)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (21)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (35)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (35)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (21)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (7)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem expand0000001(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) =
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
 all_goals ring1
private theorem expand0000003(hi:Raw.index H≤6):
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
private theorem expand0000011(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) =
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi]
 all_goals ring1
private theorem expand0000013(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) =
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
 all_goals ring1
private theorem expand0000111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) =
  (-6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
 all_goals ring1
private theorem expand0001111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) =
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
 all_goals ring1
private theorem expand00000000(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) =
  (28)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (56)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (70)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (56)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (28)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (8)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem expand00000001(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) =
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
 all_goals ring1
private theorem expand00000003(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) =
  (7)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (21)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (35)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (35)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (21)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (7)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000003 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem expand00000011(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) =
  (1)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi]
 all_goals ring1
private theorem expand00000013(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) =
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
 all_goals ring1
private theorem expand00000111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) =
  (-30)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
 all_goals ring1
private theorem expand00001111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) =
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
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
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
 all_goals ring1
theorem force8_222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 8-3)∣T (pd 2 (pd 2 (pd 2 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=3)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^3*T (pd 2 (pd 2 (pd 2 H)))) =
  ((-6)*z^0)*(pd 1 (pd 2 (pd 3 (T H)))) +
  ((6)*z^1)*(pd 0 (pd 2 (pd 3 (T H)))) +
  ((3)*z^1)*(pd 1 (pd 2 (pd 2 (T H)))) +
  ((3)*z^1)*(pd 1 (pd 1 (pd 3 (T H)))) +
  ((-3)*z^2)*(pd 0 (pd 2 (pd 2 (T H)))) +
  ((-1)*z^3)*(pd 1 (pd 1 (pd 1 (T H)))) +
  z^8*((-2)*z^1*T (pd 0 (pd 0 (pd 0 H))) +
  (-3)*z^0*T (pd 0 (pd 0 (pd 1 H)))):=by
  rw[expand123 α β hi,expand023 α β hi,expand122 α β hi,expand113 α β hi,expand022 α β hi,expand111 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 3 h₀))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 3 h₀))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 3 h₀))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 h₀))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _))
theorem force8_000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 8-5)∣T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=5)
 apply strip_unit (small_unit (n:=80) Dp Dp)
 have eq:(80:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) =
  ((30)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((-3)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-30)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
  ((15)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((6)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((-40)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((30)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
  ((-6)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
  z^8*((10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (30)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (15)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (18)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (3)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (-2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[expand000113 α β hi,expand011111 α β hi,expand000013 α β hi,expand001111 α β hi,expand000003 α β hi,expand000111 α β hi,expand000011 α β hi,expand000001 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _))
theorem force8_00000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 8-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=224) Dp Dp)
 have eq:(224:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) =
  ((28)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((-35)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-16)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((112)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-140)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
  ((64)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((-8)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  z^8*((35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (28)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (112)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (-14)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (16)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (-20)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  (56)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))):=by
  rw[expand00000013 α β hi,expand00001111 α β hi,expand00000003 α β hi,expand00000111 α β hi,expand00000011 α β hi,expand00000001 α β hi,expand00000000 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _))
end QuadJ
end Triple
end Aster71.Contact
end
end SlopeRows
end
section
set_option Elab.async false
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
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
namespace LineEight
set_option Elab.async false
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem budget7Odd(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=1)(hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤9 →
   ∀i,lineX (pin i)^(min (μ i) 7-(7-(11-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1441781≤(∑i,(7-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at hpv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:10≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(11-v.degree)/2
 let val:=fun i=>min (μ i) 7-(7-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(7-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 omega
theorem reserve7Odd(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=1)(hd:131071≤d):
  1441781≤(∑i,(7-μ i))+altitude d H:=by
 apply budget7Odd hi hc hp hu ht hb hpv hd
 intro x hx h₃ hn i
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact ndA2 _ _ hu.le hz hh
   · exact ndz6 _ _ hu.le hz hh
   · exact nb30 _ _ hu.le hz hh
   · exact ndy8 _ _ hu.le hz hh
   · exact nb3W _ _ hu.le hz hh
   · exact ndy1 _ _ hu.le hz hh
   · exact nb3S _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact ndA1 _ _ hu.le hz hh
   · exact ndz5 _ _ hu.le hz hh
   · exact nb3Z _ _ hu.le hz hh
   · exact ndy7 _ _ hu.le hz hh
   · exact nb3V _ _ hu.le hz hh
   · exact ndy0 _ _ hu.le hz hh
   · exact nb3R _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact ndA0 _ _ hu.le hz hh
   · exact nb32 _ _ hu.le hz hh
   · exact ndz2 _ _ hu.le hz hh
   · exact nb3Y _ _ hu.le hz hh
   · exact ndy4 _ _ hu.le hz hh
   · exact nb3U _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact ndz9 _ _ hu.le hz hh
   · exact nb31 _ _ hu.le hz hh
   · exact ndz1 _ _ hu.le hz hh
   · exact nb3X _ _ hu.le hz hh
   · exact ndy3 _ _ hu.le hz hh
   · exact nb3T _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤4:=by omega
   interval_cases x 0
   · exact ndz8 _ _ hu.le hz hh
   · exact ndz4 _ _ hu.le hz hh
   · exact ndz0 _ _ hu.le hz hh
   · exact ndy6 _ _ hu.le hz hh
   · exact ndy2 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤3:=by omega
   interval_cases x 0
   · exact ndz7 _ _ hu.le hz hh
   · exact ndz3 _ _ hu.le hz hh
   · exact ndy9 _ _ hu.le hz hh
   · exact ndy5 _ _ hu.le hz hh
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option autoImplicit false
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
open Bevel
variable{F G:Form k}
open Contact.Triple.LineEight
open Contact.Triple.SevenTen
private theorem nro0(q n:ℕ)(hq:600<q)(hl:3≤n)(hn:n≤12)
  (he:n%2=0∨n≤7):
  let κ:=10-max (10-n) ((15-n)/2)
  1754759≤(10-κ)*178295+(10-κ-1)*83849+n*(131071+q):=by
 intro κ
 unfold κ
 interval_cases n<;>omega
theorem Trace.nB47(τ:Trace ρ fam D S)(g:Nonempty (Concrete k fam jets))
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=7)
  (hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hD:600<D.natDegree):
  1754759≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H:=by
 have pay (x:Shape) (hx:ord x=7) (hl:x.degree≤12) (ht:x.degree%2=0∨x 0=0)
   (hm:∀y∈H.support,ord y=7→y.degree≤x.degree+1)
   (hn:cut x H≠0)
   (h6:x.degree=7→ ∀(a b c d:ℕ),a+b+c+d=6→ b+2*c+3*d=7 →
    iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0):
   1754759≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H:=by
  have hs:=cut_affine7 hx hm hu
  have drop (i:I):=tenDrop _ _ hu.le hx hl ht h6 (hp i).divides
  have hr:=τ.collectWide7 g hh hu (affineCost7 hn hs) hn 10
   (10-max (10-x.degree) ((15-x.degree)/2)) 1
   (by omega) drop (fun i j _=>beyond7 hs (drop i) j)
  refine(nro0 _ _ hD ?_ hl ?_).trans hr
  · rw[deg_eq]
    rw[ord_eq] at hx
    omega
  · rw[deg_eq] at ht ⊢
    rw[ord_eq] at hx
    omega
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun y=>ord y=7).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun y=>y.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hm (y:Shape) (hy:y∈H.support) (he:ord y=7):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hn':=cut_ne hv (by omega)
 by_cases hpar:v.degree%2=0
 · exact pay v hq (by omega) (Or.inl hpar)
    (fun y hy hz=>Nat.le_succ_of_le (hm y hy hz)) hn' (by intro;omega)
 by_cases h₀:0<v 0
 · let w:=v-Finsupp.single (0:Fin 4) 1
   have hw:w 0+1=v 0∧w 1=v 1∧w 2=v 2∧w 3=v 3:=by
    simp[w,Finsupp.single_apply];omega
   have hd':w.degree+1=v.degree:=by rw[deg_eq,deg_eq];omega
   have hi:ord w=7:=by rw[ord_eq] at hq ⊢;omega
   have hdiff:pd 0 (cut w H)=cut v H:=by
    unfold cut
    rw[←iter_more,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]
   have hn'':cut w H≠0:=fun hz=>hn' (by rw[←hdiff,hz,map_zero])
   exact pay w hi (by omega) (Or.inl (by omega))
    (fun y hy hz=>(hm y hy hz).trans hd'.ge) hn'' (by intro;omega)
 have hsmall:v.degree≤7:=by rw[ord_eq] at hq;rw[deg_eq];omega
 by_cases h6:∃y:Shape,ord y=7∧y.degree=6∧cut y H≠0
 · obtain⟨y,hy,hd,hn⟩:=h6
   exact pay y hy (by omega) (Or.inl (by omega))
    (fun z hz ho=>(hm z hz ho).trans (by omega)) hn (by intro;omega)
 refine pay v hq (by omega) (Or.inr (by omega))
  (fun y hy hz=>Nat.le_succ_of_le (hm y hy hz)) hn' ?_
 intro _ a b c d hdeg hord
 by_contra hne
 let y:Shape:=Finsupp.equivFunOnFinite.symm ![a,b,c,d]
 have hy:ord y=7:=by rw[ord_eq];exact hord
 have hdy:y.degree=6:=by rw[deg_eq];exact hdeg
 exact h6 ⟨y,hy,hdy,hne⟩
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
section
end
section
set_option Elab.async false
set_option autoImplicit false
section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k][CharP k 2130706433]
 {b j m n:ℕ}{H:Form k}{x:Shape}{α β:k}
namespace Triple
open Aster71.Bevel
local notation "pd" => MvPolynomial.pderiv
private theorem triad_eliminate{T:Type} [CommRing T]{factor primary secondary witnessB witnessG:T}
  (hB:factor*primary+factor^2*(5*secondary)=factor^3*witnessB)(hG:factor^2*secondary=factor^3*witnessG):
  factor*primary=factor*(factor^2*(witnessB-5*witnessG)):=by
 linear_combination hB-5*hG
private theorem row_pair_eliminate{T:Type} [CommRing T]{factor primary secondary witnessG witnessU:T}
  (hG: -2*(primary+factor*(4*secondary))=factor^2*witnessG)(hU: -2*(factor*secondary)=factor^2*witnessU):
  2*primary=factor^2*(4*witnessU-witnessG):=by
 linear_combination 4*hU-hG
theorem small_extract(i:Coord)(hx:x i=n)(hn:n≤5)
  (hh:localX α^2∣(iter i n H).coeff (x-Finsupp.single i n)):
  localX α^2∣H.coeff x:=by
 have hy:(x-Finsupp.single i n)+Finsupp.single i n=x:=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hx.ge)
 have hv:=congrArg (fun z:Shape=>z i) hy
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hv
 have he:=iter_coeff_div i (y:=x-Finsupp.single i n) (n:=n) (by omega) hh
 rwa[hy] at he
private theorem front_A:
  1*triad α β H 5 6=lineX α*tube α β (iter 1 5 H) +
  lineX α^2*(5*tube α β (iter 0 1 (iter 1 4 H))):=by
 simp only[triad,term,Nat.reduceAdd,Nat.reduceSub,iter_zero,
  show Nat.choose 5 6=0 by decide,show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 4=5 by decide,
  Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul,mul_zero,zero_add,add_zero]
private theorem front_B:
  1*triad α β H 4 6=lineX α^2*tube α β (iter 1 4 H):=by
 simp only[triad,term,Nat.reduceAdd,Nat.reduceSub,iter_zero,
  show Nat.choose 4 6=0 by decide,show Nat.choose 4 5=0 by decide,show Nat.choose 4 4=1 by decide,
  Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul,mul_zero,zero_add,add_zero]
private theorem back_A:
  pair α β H 4 4=tube α β (iter 1 4 H) +
  lineX α*(4*tube α β (iter 0 1 (iter 1 3 H))):=by
 simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_zero,
  show Nat.choose 4 4=1 by decide,show Nat.choose 4 3=4 by decide,
  Nat.cast_ofNat,Nat.cast_one,one_mul]
private theorem back_B:
  pair α β H 3 4=lineX α*tube α β (iter 1 3 H):=by
 simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_zero,
  show Nat.choose 3 4=0 by decide,show Nat.choose 3 3=1 by decide,
  Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,zero_add]
private theorem back_zero(hn:n≤4):pair α β H n 6=0:=by
 simp only[pair,term,Nat.reduceAdd,Nat.choose_eq_zero_of_lt (by omega:n<6),
  Nat.choose_eq_zero_of_lt (by omega:n<5),Nat.cast_zero,zero_mul,mul_zero,add_zero]
private theorem front_cost(ho:Raw.index H≤6)
  (h:lineX α^m∣tube α β H)(hm:5≤m):lineX α^2∣tube α β (iter 1 5 H):=by
 obtain⟨B,hB⟩:=widebase (n:=5) ho h (by omega)
 obtain⟨G,hG⟩:=wide3 (n:=4) ho h (by omega)
 rw[front_A] at hB
 rw[front_B,iter_pd 1 0 4 H] at hG
 refine⟨B-5*G,?_⟩
 apply mul_left_cancel₀ (lineX_ne α)
 exact triad_eliminate hB hG
private theorem back_cost(ho:Raw.index H≤6)
  (h:lineX α^m∣tube α β H)(hm:5≤m):lineX α^2∣tube α β (iter 1 4 (pd 2 H)):=by
 obtain⟨G,hG⟩:=row1 (n:=4) ho h (by omega)
 obtain⟨U,hU⟩:=row13 (n:=3) ho h (by omega)
 rw[back_zero le_rfl,mul_zero,zero_add,back_A] at hG
 rw[back_zero (by decide:3≤4),mul_zero,zero_add,back_B,iter_pd 1 0 3 (pd 2 H)] at hU
 have hu:IsUnit (2:Form k):=by
  simpa only[Nat.cast_ofNat] using small_unit (k:=k) (n:=2) Dp Dp
 apply strip_unit hu
 exact⟨4*U-G,row_pair_eliminate hG hU⟩
theorem five_peak(ho:Raw.index H≤6)(hs:topSlope H≤10)
  (h:lineX α^m∣tube α β H)(hm:5≤m)
  (hx:x 1=5∨(x 1=4∧x 2=1)):
  localX α^2∣H.coeff x:=by
 have hk {F:Form k} {j:ℕ} (hf:topSlope F≤j) (n:ℕ):
   topSlope (iter 1 n F)≤j-2*n:=by
  induction n with
  | zero=>simpa only[iter_zero,mul_zero,Nat.sub_zero] using hf
  | succ n ih=>
   rw[iter_more]
   have he:=(weightedTotalDegree_pderiv_le_sub Aster71.Bevel.slope 1 (iter 1 n F)).trans
    (Nat.sub_le_sub_right ih _)
   rw[show Aster71.Bevel.slope 1=2 by decide] at he
   exact he.trans (by omega)
 rcases hx with hx | ⟨hx,hy⟩
 · apply small_extract 1 hx Dp
   apply line_coeff.mp
   apply LineEight.to_flat_dvd (β:=β) (hk hs 5)
   exact front_cost ho h hm
 · apply small_extract 2 hy Dp
   have he:(x-Finsupp.single (2:Coord) (1:ℕ):Shape) (1:Coord)=4:=by
    simp[Finsupp.tsub_apply,Finsupp.single_apply,hx]
   apply small_extract 1 he Dp
   have hl:topSlope (pd 2 H)≤8:=
    (weightedTotalDegree_pderiv_le_sub Aster71.Bevel.slope 2 H).trans
     ((Nat.sub_le_sub_right hs _).trans Dp)
   have ht:iter 2 1 H=pd 2 H:=rfl
   rw[ht]
   apply line_coeff.mp
   apply LineEight.to_flat_dvd (β:=β) (hk hl 4)
   exact back_cost ho h hm
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem slope_five_peak(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=7)(hu:Raw.index H=6)(hs:topSlope H=10)
  (d:ℕ)(hd:131672≤d):
  1052036≤(∑i,(5-μ i))+altitude d H:=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight Aster71.Bevel.slope y)
 have ht:Finsupp.weight Aster71.Bevel.slope x=topSlope H:=he.symm
 have ha:x.degree≤7:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[slope_eq,deg_eq] at hz
 have he':=deg_eq x
 rw[ord_eq] at hw
 by_cases hdeg:6≤x.degree
 · refine le_trans (by decide:1052036≤262144+131672*6) ?_
   exact(Nat.add_le_add_left (Nat.mul_le_mul hd hdeg) 262144).trans
    (crest_bound hi hc hp hx ht (by omega:x 0<5) _)
 let v:=fun i=>if 5≤μ i then 2 else if 4≤μ i then 1 else (0:ℕ)
 have hv:2*262144≤(∑i,(5-μ i)) + ∑i,v i:=by
  have he:2*262144= ∑_i:ι,(2:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split_ifs<;>omega)
 have hh:=roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  · exact five_peak hu.le hs.le (hp i).divides (by omega) (by omega)
  split
  · rw[pow_one];exact peak_zero (hp i).divides hx ht (by omega)
  rw[pow_zero];exact one_dvd _)
 have hh':=Raw.ceiling d H x hx
 rw[show x.degree=5 by omega] at hh'
 omega
end Triple
end Aster71.Contact
end
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k][CharP k 2130706433]
 {b j m n:ℕ}{H:Form k}{x:Shape}{α β:k}
namespace Triple
open Aster71.Bevel
-- The sixth row for b=14 uses the minor from orders 12 and 11.
theorem two_rows_six(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hj:j≤6)(hm:j+5≤ m):
  lineX α^2∣tube α β (iter 0 j (iter 1 6 H)):=by
 by_cases h₅:j≤5
 · exact two_rows ho h h₅ hm
 have hj':j=6:=by omega
 subst j
 obtain⟨B,hB⟩:=rowbase (n:=12) ho h (by omega)
 obtain⟨G,hG⟩:=row3 (n:=11) ho h (by omega)
 simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
  show Nat.choose 12 6=924 by decide,show Nat.choose 12 5=792 by decide,
  show Nat.choose 11 6=462 by decide,show Nat.choose 11 5=462 by decide,
  Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
 apply strip_unit (small_unit (n:=924) Dp Dp)
 refine⟨7*B-12*G,?_⟩
 linear_combination 7*hB-12*hG
theorem six_coord_full(ho:Raw.index H≤6)(hs:topSlope H≤n+12)(hn:n≤6)
  (h:lineX α^m∣tube α β H)(hm:n+5≤m):lineX α^2∣iter 1 6 H:=by
 obtain⟨hi,hd⟩:=six_shape ho hs
 exact lift_dvd (β:=β) hi hd (by omega)
  (fun j hj=>two_rows_six ho h (by omega) (by omega))
theorem six_coeff_full(ho:Raw.index H≤6)(hs:topSlope H≤n+12)(hn:n≤6)
  (h:lineX α^m∣tube α β H)(hm:n+5≤m)(hx:x 1=6):
  localX α^2∣H.coeff x:=by
 have he:=six_coord_full ho hs hn h hm
 have hx':Finsupp.single (1:Coord) 6≤x:=Finsupp.single_le_iff.mpr hx.ge
 let y:=x-Finsupp.single 1 6
 have hy:y+Finsupp.single 1 6=x:=tsub_add_cancel_of_le hx'
 have h₆:y 1+6<2130706433:=by
  have hv:=congrArg (fun z:Shape=>z 1) hy
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hv
  omega
 exact hy ▸ iter_coeff_div 1 h₆ (line_coeff.mp he y)
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem slope_fourteen(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=b)(hu:Raw.index H=6)(hs:b+4≤topSlope H)
  (hl:7≤b)(hr:b≤14)(hm:b≤m+3)(d:ℕ)(hd:d≤262144):
  262144+d*(b-1)≤(∑i,(m-μ i))+altitude d H:=by
 by_cases hc13:b≤13
 · exact slope_seven hi hc hp hb hu hs hl hc13 hm d hd
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight Aster71.Bevel.slope y)
 have ht:Finsupp.weight Aster71.Bevel.slope x=topSlope H:=he.symm
 have ha:x.degree≤b:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[slope_eq,deg_eq] at hz
 have he':=deg_eq x
 rw[ord_eq] at hw
 by_cases hdeg:b-1≤x.degree
 · exact(Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
    (crest_bound hi hc hp hx ht (by omega:x 0< m) _)
 have hx₁:x 1=6:=by omega
 have ht':topSlope H≤(b-8)+12:=by omega
 let v:=fun i=>if m≤μ i then 2 else if m-1≤μ i then 1 else (0:ℕ)
 have hv:2*262144≤(∑i,(m-μ i)) + ∑i,v i:=by
  have he:2*262144= ∑_i:ι,(2:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split_ifs<;>omega)
 have hh:=roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  · exact six_coeff_full hu.le ht' (by omega) (hp i).divides (by omega) hx₁
  split
  · rw[pow_one];exact peak_zero (hp i).divides hx ht (by omega)
  rw[pow_zero];exact one_dvd _)
 have hh':=Raw.ceiling d H x hx
 rw[show b-1=x.degree+1 by omega,mul_add,mul_one]
 omega
end Triple
end Aster71.Contact
end
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
open Bevel
variable{F G:Form k}{α β:k}
open Contact.Triple.LineEight
private theorem quad_first(hu:Raw.index H≤6)(hp:lineX α^m∣tube α β H):
  lineX α^(min m 8-7) ∣
   tube α β (iter 0 7 (iter 2 3 H)):=by
 by_cases hm:8≤ m
 · rw[show min m 8-7=1 by omega,pow_one]
   have hr:Raw.index (iter 2 3 H)≤0:=index_lo 2 (index_lo 2 (index_lo 2 hu))
   have he:=(Aster71.Contact.Triple.edge hp (n:=7) hm Dp hu).1 7 le_rfl
   have hh:=(at_top hr (n:=7) Dp Dp).mp he
   simpa only[Nat.sub_zero,iter_zero] using hh
 rw[show min m 8-7=0 by omega,pow_zero]
 exact one_dvd _
private theorem quad_extra(hr:Raw.index F≤0)
  (hp:lineX α^m∣tube α β F)(hz:iter 0 (n+1) F=0)(j:ℕ):
  lineX α^(m-n)∣tube α β (iter 0 j F):=by
 by_cases hj:j≤n
 · exact(pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter hr hp j)
 obtain⟨l,hl⟩:=Nat.exists_eq_add_of_le (show n+1≤j by omega)
 have hzero:iter 0 j F=0:=by
  rw[hl,add_comm]
  unfold iter at hz ⊢
  rw[Function.iterate_add_apply,hz]
  exact iter_null l
 rw[hzero,map_zero]
 exact dvd_zero _
private theorem quad_nonzero(hu:Raw.index H=6)(hb:H.totalDegree≤11)
  (hq:Bevel.topPair H=3):iter 2 3 H≠0:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight DoubleCut.tag y)
 have ht:Finsupp.weight DoubleCut.tag x=3:=he.symm.trans hq
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun y:Shape=>ord y) hx
 rw[DoubleCut.tag_eq] at ht
 rw[ord_eq] at hw
 have hne:=cut_ne hx ((le_totalDegree hx).trans (hb.trans Dp))
 unfold cut at hne
 rw[show x 1=0 by omega,show x 2=3 by omega,show x 3=0 by omega,iter_zero,iter_zero] at hne
 exact iter_source 0 hne
private theorem quad_step(h:HugeStep H F b 0)(j:ℕ):
  HugeStep H (iter 0 j F) (b+j) 0:=by
 induction j with
 | zero=>exact h
 | succ j ih=>
  rw[iter_more]
  exact ih.step 0
private theorem quad_zero(p q:ℕ)(h:iter 0 (p+q) F=0):
  iter 0 p (iter 0 q F)=0:=by
 unfold iter at h ⊢
 rw[Function.iterate_add_apply] at h
 exact h
theorem Trace.quad_eight3(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (_ht:Clipped.endWeight H=2)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hb:H.totalDegree≤11)(hq:Bevel.topPair H=3)(hd:600<D.natDegree):
  1492000≤(∑i,(8-μ i))+altitude (131071+D.natDegree) H:=by
 let F:=iter 2 3 H
 have h0:HugeStep H F 3 0:=by
  unfold F
  rw[iter_more 2 2,iter_more 2 1,iter_more 2 0,iter_zero]
  exact(((HugeStep.start hu (hb.trans Dp)).step 2).step 2).step 2
 have h3:=quad_step h0 3
 have h5:=quad_step h0 5
 have h7:=quad_step h0 7
 by_cases hn7:iter 0 7 F≠0
 · have hv:=τ.collectWide g hh hu (HugeStep.base (n:=8) h7) hn7 8 7 1
    Dp (fun i=>quad_first hu.le (hp i).divides) (by
     intro i j _
     rw[show min (μ i) 8-7-1=0 by omega,pow_zero]
     exact one_dvd _)
   apply le_trans _ hv
   clear * - hd
   omega
 replace hn7:=not_ne_iff.mp hn7
 by_cases hn5:iter 0 5 F≠0
 · have drop (i:I):lineX (grid ρ i)^(min (μ i) 8-6) ∣
     tube (grid ρ i) (word ρ fam i) (iter 0 5 F):=by
    unfold F
    rw[iter_more 0 4,iter_more 0 3,iter_more 0 2,iter_more 0 1,iter_more 0 0,iter_zero,iter_more 2 2,iter_more 2 1,iter_more 2 0,iter_zero]
    exact QuadJ.force8_00000222 _ _ hu.le (hp i).divides
   have hv:=τ.collectWide g hh hu (HugeStep.base (n:=6) h5) hn5 8 6 1
    Dp drop (fun i j _=>quad_extra (n:=1) h5.index (drop i) (quad_zero 2 5 hn7) j)
   apply le_trans _ hv
   clear * - hd
   omega
 replace hn5:=not_ne_iff.mp hn5
 by_cases hn3:iter 0 3 F≠0
 · have drop (i:I):lineX (grid ρ i)^(min (μ i) 8-5) ∣
     tube (grid ρ i) (word ρ fam i) (iter 0 3 F):=by
    unfold F
    rw[iter_more 0 2,iter_more 0 1,iter_more 0 0,iter_zero,iter_more 2 2,iter_more 2 1,iter_more 2 0,iter_zero]
    exact QuadJ.force8_000222 _ _ hu.le (hp i).divides
   have hv:=τ.collectWide g hh hu (HugeStep.base (n:=4) h3) hn3 8 5 1
    Dp drop (fun i j _=>quad_extra (n:=1) h3.index (drop i) (quad_zero 2 3 hn5) j)
   apply le_trans _ hv
   clear * - hd
   omega
 replace hn3:=not_ne_iff.mp hn3
 have hn0:F≠0:=quad_nonzero hu hb hq
 have drop (i:I):lineX (grid ρ i)^(min (μ i) 8-3) ∣
    tube (grid ρ i) (word ρ fam i) F:=by
  unfold F
  rw[iter_more 2 2,iter_more 2 1,iter_more 2 0,iter_zero]
  exact QuadJ.force8_222 _ _ hu.le (hp i).divides
 have hv:=τ.collectWide g hh hu (HugeStep.base (n:=1) h0) hn0 8 3 2
  Dp drop (fun i j _=>quad_extra (n:=2) h0.index (drop i) hn3 j)
 apply le_trans _ hv
 clear * - hd
 omega
end Aster71.Swell
end
end SpotBalance
end
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
def na1G(ρ:K →+* k)(fam:Family)(E:Type)[Field E]
  [Algebra (Polynomial k) E](H:Form k):=
 1<(fam.labels.filter (fun z=>
  ¬ eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) H)=0)).card
theorem Trace.nCN1(τ:Trace ρ fam D S)(q:ℕ)
  (hs:na1G ρ fam E H)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  2*q*178295-132023≤(∑i,((q-μ i)+(q-1-μ i))) +
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) H):=by
 unfold na1G at hs
 obtain⟨z,hz,z',hz',hne⟩:=Finset.one_lt_card.mp hs
 obtain⟨hz,hn⟩:=mem_filter.mp hz
 obtain⟨hz',hn'⟩:=mem_filter.mp hz'
 obtain⟨J,hc,hJ⟩:=chosen ρ fam hz
 obtain⟨V,hc',hV⟩:=chosen ρ fam hz'
 have hf (z:K) (hz:z∈fam.labels):
   ((fam.g z).map ρ).natDegree≤131071+D.natDegree:=
  (Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
 have hpair:(J ∩ V).card≤132023:=by
  have hne':(fam.g z).map ρ≠(fam.g z').map ρ:=
   fun he=>fam.distinct hz hz' hne ((Polynomial.map_injective _ ρ.injective) he)
  have hx:(J ∩ V).card≤((fam.g z).map ρ-(fam.g z').map ρ).natDegree:=by
   apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (sub_ne_zero.mpr hne') (grid_inj ρ).injOn
   intro i hi
   rw[Polynomial.eval_sub,hJ i (mem_inter.mp hi).1,hV i (mem_inter.mp hi).2,sub_self]
  have hd:=hx.trans ((Polynomial.natDegree_sub_le ..).trans (max_le (hf z hz) (hf z' hz')))
  have:=τ.tight
  omega
 have short (w:K) (hw:w∈fam.labels)
   (hnw:eval (jets w) (toE H)≠0)
   (A:Finset I)(ha:A.card=178295)
   (hsw:∀i∈A,((fam.g w).map ρ).eval (grid ρ i)=word ρ fam i):
   q*178295≤(∑i∈A,(q-μ i))+altitude (131071+D.natDegree) H:=by
  have hn:eval (state ((fam.g w).map ρ)) H≠0:=fun he=>hnw (read_zero.mpr he)
  have hr:=(roots_bound (J:=A) (μ:=μ) (grid_inj ρ) hn
   (fun i h=>read_order (hsw i h) (hp i).divides)).trans (read_degree (hf w hw) H)
  have h:=sum_shortfall A μ 1 q
  simp only[ha,one_mul] at h
  exact h.trans (Nat.add_le_add_left hr _)
 have h₁:=short z hz hn J hc hJ
 have h₂:=short z' hz' hn' V hc' hV
 have hU:(∑i∈J ∪ V,(q-μ i))≤ ∑i,(q-μ i):=
  sum_le_univ_sum_of_nonneg (fun i=>Nat.zero_le _)
 have hI:(∑i∈J ∩ V,(q-μ i))≤(∑i,(q-1-μ i))+132023:=by
  refine le_trans (show(∑i∈J ∩ V,(q-μ i)) ≤
   ∑i∈J ∩ V,((q-1-μ i)+1) from sum_le_sum fun _ _=>by omega) ?_
  rw[sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  exact Nat.add_le_add (sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)) hpair
 have hu:=Finset.sum_union_inter (f:=fun i=>q-μ i) (s₁:=J) (s₂:=V)
 rw[sum_add_distrib]
 clear * - h₁ h₂ hU hI hu
 omega
structure Means(ρ:K →+* k) (fam:Family) (E:Type) [Field E]
  [Algebra (Polynomial k) E](H:Form k)(f:Info):Prop where
 money:Affine.budget (Affine.lane f.lane) H.totalDegree (Raw.index H)<(hits fam (fieldJet E ρ fam) H).card
 spare:f.gap=1→na1G ρ fam E H
theorem Trace.grant(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hf:Means ρ fam E H f)
  (hd:600<D.natDegree)(hb:f.b=H.totalDegree)(hu:f.u=Raw.index H)
  (hs:topSlope H=f.b+j)
  (hD:f.family=2→ Clipped.endWeight H=2)
  (hpair:f.family=2→Bevel.topPair H=f.r)
  (hpairL:f.family=1→Bevel.topPair H=f.r)
  (hL:f.family=1→Raw.index H=6∧Clipped.endWeight H≤1)
  (hcre:f.family=0→3≤f.parity →
   ∃y∈H.support,Finsupp.weight Aster71.Bevel.slope y=topSlope H∧y.degree=f.parity)
  (hE:f.parity=1→f.b≤13∧summit H%2=0)
  (hO:f.parity=2→f.b≤13∧summit H%2=1)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (f.fund j).met (altitude (131071+D.natDegree) H) D.natDegree μ:=by
 intro M
 by_cases h23:23≤M
 · simp only[Info.fund,Info.common,Vault.work,Vault.level,if_pos h23]
   split
   next hc=>
    exact(τ.nCN1 (Vault.pairOrder M) (hf.spare hc) hp).trans (Nat.le_add_right ..)
   exact Nat.zero_le _
 by_cases h22:M=22
 · subst M
   simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_pos rfl,if_true]
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2.1
    rw[show f.depth j 22=22 from by simp[Info.depth]]
    exact τ.oddTwentyTwo g hh hi ht (by omega) hp hv (by omega) τ.tight
   exact Nat.zero_le _
 by_cases h21:M=21
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_pos h21]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hE hc.2
    have h8:=plusReserve8' (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv τ.positive
    have h10:=τ.evenTen g hh hi ht (by omega) hp hv
    rw[show f.depth j 21=12 from by simp[Info.depth],Finset.sum_add_distrib]
    change 3419284≤((∑i,(8-μ i)) + ∑i,(10-μ i)) +
     (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) H)+12*(952-D.natDegree)
    change 1572860+4*D.natDegree≤(∑i,(8-μ i))+altitude (131071+D.natDegree) H at h8
    clear * - h8 h10
    omega
   exact Nat.zero_le _
 by_cases h20:M=20
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_pos h20]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2
    have h₀:131071≤131071+D.natDegree:=Nat.le_add_right ..
    have h7:=reserve7 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    have h9:=plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀
    apply le_trans _ (Nat.le_add_right ..)
    rw[Finset.sum_add_distrib]
    change 3014633≤((∑i,(7-μ i)) + ∑i,(9-μ i)) +
     (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) H)
    change 1310710≤(∑i,(7-μ i))+altitude (131071+D.natDegree) H at h7
    change 1703923≤(∑i,(9-μ i))+altitude (131071+D.natDegree) H at h9
    clear * - h7 h9
    omega
   exact Nat.zero_le _
 by_cases h19:M=19
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_pos h19]
   subst M
   split
   next hc=>
    have hq:Bevel.topPair H=3:=(hpair hc.1).trans hc.2.2.1
    rw[show f.depth j 19=22 from by simp[Info.depth]]
    exact τ.quadNineteen (by omega:Raw.index H=6) hq (by omega) hp τ.tight
   exact Nat.zero_le _
 by_cases h17:M=17
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_pos h17]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hE hc.2.1
    rw[show f.depth j 17=22 from by simp[Info.depth]]
    exact τ.evenBoost g hh hi ht (by omega) hp hv τ.tight
   exact Nat.zero_le _
 by_cases h16:M=16
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_pos h16]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2.1
    have hq:Bevel.topPair H=3:=(hpairL hc.1).trans hc.2.2.2
    rw[show f.depth j 16=22 from by simp[Info.depth]]
    exact τ.oddSixteen g hh hi ht hq (by omega) hp hv τ.tight
   exact Nat.zero_le _
 by_cases h15:M=15
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_neg h16,if_pos h15]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2.1
    rw[show f.depth j 15=22 from by simp[Info.depth]]
    exact τ.oddFifteen g hh hi ht (by omega) hp hv (by omega) τ.tight
   exact Nat.zero_le _
 by_cases h18:M=18
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_neg h16,if_neg h15,if_pos h18]
   subst M
   split
   next hc=>
    have hq:Bevel.topPair H=2:=(hpair hc.1).trans hc.2.2.2.1
    rw[show f.depth j 18=22 from by simp[Info.depth]]
    exact τ.nineScalar g hh (by omega) (hD hc.1) hp (by omega) hq (by omega) hd τ.tight
   exact Nat.zero_le _
 simp only[Info.fund,max_le_iff,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_neg h16,if_neg h15,if_neg h18]
 have h₀:131071≤131071+D.natDegree:=Nat.le_add_right ..
 constructor
 · apply le_trans _ (Nat.le_add_right ..)
   unfold Info.common
   rw[if_neg h23]
   split
   next hv=>
    have ht:=hf.spare hv
    unfold na1G at ht
    obtain⟨z,hm,_,_,_⟩:=Finset.one_lt_card.mp ht
    obtain⟨hz,hz'⟩:=mem_filter.mp hm
    obtain⟨J,hc,hs'⟩:=chosen ρ fam hz
    exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
     hs' hc hp (fun he=>hz' (read_zero.mpr he)) M
   exact Nat.zero_le _
 split
 next h₂=>
  rw[max_le_iff]
  constructor
  · unfold Info.double
    split
    next hc=>
     obtain⟨hu₆,hgap,hb',hr,hg,hm⟩:=hc
     subst M
     have hq:Bevel.topPair H=2:=(hpair h₂).trans hr
     rw[show f.depth j 9=12 from by simp[Info.depth,h₂,hu₆,hgap,hb',hr,hg]]
     exact τ.quadTwelve g hh (by omega) (by omega) hq.le (by omega) (hD h₂) hp τ.tight
    split
    next hc=>
     obtain⟨hu₆,hgap,hb',hr,hg,hm⟩:=hc
     subst M
     have hq:Bevel.topPair H=2:=(hpair h₂).trans hr
     rw[show f.depth j 10=13 from by simp[Info.depth,h₂,hu₆,hgap,hb',hr,hg]]
     exact τ.quadThirteen g hh (by omega) (by omega) hq.le (by omega) (hD h₂) hp τ.tight
    split
    next hc=>
     obtain⟨hu₆,hgap,hb',hr,hg,hm⟩:=hc
     subst M
     have hq:Bevel.topPair H=3:=(hpair h₂).trans hr
     rw[show f.depth j 12=15 from by simp[Info.depth,h₂,hu₆,hgap,hb',hr,hg]]
     exact τ.quadSixteen g hh (by omega) (by omega) (by omega) hp τ.tight
    apply le_trans _ (Nat.le_add_right ..)
    split
    next h=>
     have:M=7:=h.2.2
     subst M
     exact τ.quadSevenReserve g hh (by omega) (hD h₂) hp 7 Dp Dp (by omega) hd
    split
    next h=>
     have:M=8:=h.2.2
     subst M
     exact τ.quadSevenReserve g hh (by omega) (hD h₂) hp 8 Dp Dp (by omega) hd
    split
    next h=>
     have:M=10:=h.2.2
     subst M
     exact τ.nB47 g.table hh (by omega) (by omega) hp hd
    split
    next h=>
     have:M=8:=h.2.2.2.2
     subst M
     have hq:Bevel.topPair H=2:=(hpair h₂).trans h.2.2.1
     exact τ.eightBasis g hh (by omega) (hD h₂) hp (by omega) hq (by omega) hd
    split
    next h=>
     have:M=7:=h.2.2
     subst M
     exact τ.floor_reserve g hh (by omega) (hD h₂) hp 7 Dp Dp (by omega) hd
    split
    next h=>
     have:M=8:=h.2.2.2
     subst M
     have hq:Bevel.topPair H=3:=(hpair h₂).trans h.2.2.1
     exact τ.quad_eight3 g hh (by omega) (hD h₂) hp (by omega) hq hd
    split
    next h=>
     have:M=8:=h.2.2
     subst M
     exact τ.floor_reserve g hh (by omega) (hD h₂) hp 8 Dp Dp (by omega) hd
    exact Nat.zero_le _
  apply le_trans _ (Nat.le_add_right ..)
  split
  next hu₆=>
   unfold Info.slope
   split
   next hv=>
    have hx:=slope_fourteen (m:=M) (grid_inj ρ) IRSProfile.card_index hp hb.symm
     (by omega) (by omega) hv.1 hv.2.1 (by omega) (131071+D.natDegree) (by have:=τ.tight;omega)
    rw[Nat.mul_comm (131071+D.natDegree)] at hx
    have hd':131672≤131071+D.natDegree:=by omega
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd') _) hx
   exact Nat.zero_le _
  exact Nat.zero_le _
 split
 next h₁=>
  obtain⟨hi,ht⟩:=hL h₁
  rw[max_le_iff,max_le_iff]
  refine⟨?_,?_,?_⟩
  · apply le_trans _ (Nat.le_add_right ..)
    unfold Info.linear
    split_ifs with hl he he' he''
    · subst M
      exact reserve7 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · subst M
      exact reserve8 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · subst M
      exact reserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · exact Nat.zero_le _
    exact Nat.zero_le _
  · unfold Info.summit
    split
    next he=>
     obtain⟨hl,hv⟩:=hE he
     split
     next h5=>
      have:M=5:=h5.2.2
      subst M
      exact(slope_five_peak (grid_inj ρ) IRSProfile.card_index hp (by omega) hi
       (by omega) (131071+D.natDegree) (by omega)).trans (Nat.le_add_right ..)
     split_ifs with ha ha'
     · subst M
       have hv':=plusReserve8' (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv τ.positive
       rw[show f.depth j 8=4 from by simp[Info.depth,h₁,he]]
       apply le_trans _ (Nat.add_le_add_right hv' (4*(952-D.natDegree)))
       omega
     · subst M
       have hno:¬(f.family=1∧f.parity=2∧(10:ℕ)=10):=by omega
       rw[Info.depth,if_neg hno,if_pos ⟨h₁,he,rfl⟩]
       exact τ.evenTen g hh hi ht (by omega) hp hv
     exact Nat.zero_le _
    split
    next ho=>
     obtain⟨hl,hv⟩:=hO ho
     split
     next h=>
      subst M
      exact(reserve7Odd (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀).trans
       (Nat.le_add_right ..)
     split_ifs with ha ha'
     · subst M
       exact(plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀).trans (Nat.le_add_right ..)
     · subst M
       rw[Info.depth,if_pos ⟨h₁,ho,rfl⟩]
       exact τ.oddTen g hh hi ht (by omega) hp hv
     exact Nat.zero_le _
    exact Nat.zero_le _
  · apply le_trans _ (Nat.le_add_right ..)
    unfold Info.slope
    split
    next hv=>
     have hx:=slope_fourteen (m:=M) (grid_inj ρ) IRSProfile.card_index hp hb.symm hi
      (by omega) hv.1 hv.2.1 (by omega) (131071+D.natDegree) (by have:=τ.tight;omega)
     rw[Nat.mul_comm (131071+D.natDegree)] at hx
     have hd':131672≤131071+D.natDegree:=by omega
     exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd') _) hx
    exact Nat.zero_le _
 apply le_trans _ (Nat.le_add_right ..)
 unfold Info.crest
 split
 next hc=>
  obtain⟨y,hy,ht,hdeg⟩:=hcre hc.1 hc.2.1
  have hzero:y 0<M:=by
   have hv:=hc.2.2
   clear * - hv ht hs hdeg
   rw[slope_eq,deg_eq] at ht
   rw[deg_eq] at hdeg
   omega
  have hx:=crest_bound (grid_inj ρ) IRSProfile.card_index hp hy ht hzero (131071+D.natDegree)
  rw[hdeg,Nat.mul_comm (131071+D.natDegree)] at hx
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₀) _) hx
 exact Nat.zero_le _
end Aster71.Swell
end
end
