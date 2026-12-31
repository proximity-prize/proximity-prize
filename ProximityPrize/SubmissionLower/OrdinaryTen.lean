import ProximityPrize.SubmissionLower.OrdinaryJetBase
import ProximityPrize.SubmissionLower.OrdinaryJetHigh
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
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
theorem nm88(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H)))))))) =
  (6)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (-72)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H))))))) +
  (24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (-8)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-48)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) +
  (36)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (-12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (4)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (-12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
  (24)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (-8)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (6)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (-2)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (4)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000123 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar3 hi]
 all_goals ring1
theorem na5S(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H)))))))) =
  (18)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (72)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (432)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H))))))) +
  (108)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (4)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (108)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) +
  (72)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (6)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (18)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (4)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000222 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nau3 hi]
 all_goals ring1
theorem nm9c(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))))) =
  (-64)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))))) +
  (-48)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H))))))) +
  (24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (144)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H))))))) +
  (-32)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) +
  (-96)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) +
  (48)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (-8)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (-48)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
  (24)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (-16)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (-8)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (2)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand011112 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar4 hi,naA4 hi]
 all_goals ring1
theorem naQ4(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))))) =
  (1)*z^8*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (15)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (20)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (15)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (6)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^14*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[na5Q α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem na5P(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H))))))))) =
  (-2)*z^7*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (30)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-120)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))))) +
  (60)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-20)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (5)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-60)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) +
  (60)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-20)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (10)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
  (30)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (-10)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (10)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (6)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (-2)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (5)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^14*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[nm88 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nak6 hi,nar3 hi]
 all_goals ring1
theorem nb3k(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H))))))))) =
  (90)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (180)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (5)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (540)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))))) +
  (180)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (10)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (108)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) +
  (90)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (10)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (18)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (5)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^14*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[na5S α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nak6 hi,nau3 hi]
 all_goals ring1
theorem na15(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))))) =
  (48)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (-32)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))) +
  (72)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-24)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-8)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
  (48)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-36)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (4)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (12)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-24)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (6)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-6)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (4)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^14*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[nbj2 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nan5 hi,nar4 hi]
 all_goals ring1
theorem ndo5(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))))) =
  (24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-96)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))) +
  (-144)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))))) +
  (72)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-8)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (144)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))))) +
  (-32)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
  (-144)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) +
  (72)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (18)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-24)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-48)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
  (24)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (18)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (-24)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (3)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (6)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (-8)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (3)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^14*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[nm9c α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar4 hi,nar3 hi,naA4 hi]
 all_goals ring1
theorem naU9(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) =
  (-320)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))) +
  (60)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-160)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
  (120)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-12)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (60)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-24)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-12)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (2)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^14*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[nbj5 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nar4 hi]
 all_goals ring1
theorem nnd9(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^7*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) =
  ((28)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))))) +
  ((-16)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((3)*z^6)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  z^10*((-70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-168)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-168)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-80)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (-15)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
  rw[naQ4 α β hi,expand00000003 α β hi,expand00000000 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnd6(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=336) Dp Dp)
 have eq:(336:Form k)*(z^7*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) =
  ((-154)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))))) +
  ((40)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((6)*z^6)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((14)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((252)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((-56)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-88)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((140)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((-336)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((35)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((70)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
  z^10*((245)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (700)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (784)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (400)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (77)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  (-168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (-56)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-112)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (-8)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))):=by
  rw[naQ4 α β hi,expand00000003 α β hi,expand00000000 α β hi,naU9 α β hi,expand00000013 α β hi,naU8 α β hi,expand00000001 α β hi,na15 α β hi,na0g α β hi,expand00001111 α β hi,expand00000011 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnd3(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=1120) Dp Dp)
 have eq:(1120:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) =
  ((112)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))))) +
  ((-6)*z^6)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((-28)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-280)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((112)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((48)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((-140)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((336)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((-105)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  z^10*((-175)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-476)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-518)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-260)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (-49)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  (56)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-16)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))):=by
  rw[naQ4 α β hi,expand00000000 α β hi,naU9 α β hi,expand00000013 α β hi,naU8 α β hi,expand00000001 α β hi,na15 α β hi,na0g α β hi,expand00001111 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnd2(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=1680) Dp Dp)
 have eq:(1680:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) =
  ((126)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))))) +
  ((-56)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((2)*z^6)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((14)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-224)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
  ((56)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H))))))))) +
  ((84)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((80)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
  ((-56)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-40)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((140)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((-336)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((35)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((70)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
  ((336)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H))))))))) +
  ((-168)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))))) +
  z^10*((-35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-196)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-336)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-240)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (-63)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  (168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (-56)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (224)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (88)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (-336)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (-144)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))):=by
  rw[naQ4 α β hi,expand00000003 α β hi,expand00000000 α β hi,naU9 α β hi,expand00000023 α β hi,nb3k α β hi,expand00000013 α β hi,expand00000002 α β hi,naU8 α β hi,expand00000001 α β hi,na15 α β hi,na0g α β hi,expand00001111 α β hi,expand00000011 α β hi,na5P α β hi,expand00000122 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnd0(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=4480) Dp Dp)
 have eq:(4480:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))))))) =
  ((-154)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))))) +
  ((12)*z^6)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((70)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((420)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((-224)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-96)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((420)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((-672)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((105)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((70)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
  z^10*((315)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (812)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (812)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (352)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (49)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  (168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (-392)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (336)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (200)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))):=by
  rw[naQ4 α β hi,expand00000000 α β hi,naU9 α β hi,expand00000013 α β hi,naU8 α β hi,expand00000001 α β hi,na15 α β hi,na0g α β hi,expand00001111 α β hi,expand00000011 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnc9(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=2520) Dp Dp)
 have eq:(2520:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H))))))))) =
  ((-490)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((-140)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))))) +
  ((14)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((14)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
  ((1134)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((490)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))))) +
  ((-112)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-826)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((-630)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))))) +
  ((630)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((184)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((350)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))) +
  ((-1120)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-80)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
  ((770)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
  ((-192)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((11)*z^6)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  z^10*((140)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (504)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (196)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (224)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (336)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (42)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (8)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (-32)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (-7)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  (-84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (-24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))):=by
  rw[na15 α β hi,ndo5 α β hi,naU9 α β hi,expand00000023 α β hi,na0g α β hi,nb3m α β hi,naU8 α β hi,expand00000013 α β hi,expand00000112 α β hi,expand00001111 α β hi,expand00000003 α β hi,expand00000012 α β hi,expand00000111 α β hi,expand00000002 α β hi,expand00000011 α β hi,expand00000001 α β hi,expand00000000 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnc7(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=40320) Dp Dp)
 have eq:(40320:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H))))))))) =
  ((518)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))))) +
  ((160)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((-32)*z^6)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((-154)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-224)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
  ((616)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H))))))))) +
  ((-1820)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((-200)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
  ((728)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((296)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((-1820)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((2688)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((-595)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-490)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
  ((336)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H))))))))) +
  ((1120)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))) +
  ((-280)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))))) +
  ((-1848)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))))) +
  ((1120)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))))) +
  z^10*((-945)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-2436)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-2380)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-976)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (-119)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  (-1176)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (728)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-1792)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (-808)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (-336)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (-144)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))):=by
  rw[naQ4 α β hi,expand00000003 α β hi,expand00000000 α β hi,naU9 α β hi,expand00000023 α β hi,nb3k α β hi,expand00000013 α β hi,expand00000002 α β hi,naU8 α β hi,expand00000001 α β hi,na15 α β hi,na0g α β hi,expand00001111 α β hi,expand00000011 α β hi,na5P α β hi,expand00000012 α β hi,ndo5 α β hi,expand00000122 α β hi,nb3m α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnc6(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=6048) Dp Dp)
 have eq:(6048:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H))))))))) =
  ((98)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))))) +
  ((16)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((3)*z^6)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((14)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-336)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
  ((84)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((-56)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((168)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) +
  ((-40)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((140)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((-336)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((35)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((70)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
  ((336)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H))))))))) +
  ((-168)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))))) +
  z^10*((35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (28)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-56)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-80)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (-28)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  (168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (-56)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (224)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (88)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))):=by
  rw[naQ4 α β hi,expand00000003 α β hi,expand00000000 α β hi,naU9 α β hi,expand00000023 α β hi,expand00000013 α β hi,naU8 α β hi,expand00000022 α β hi,expand00000001 α β hi,na15 α β hi,na0g α β hi,expand00001111 α β hi,expand00000011 α β hi,na5P α β hi,expand00000122 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
end
section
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
theorem expand133(hi:Raw.index H≤7):
  (pd 1 (pd 3 (pd 3 (T H)))) =
  (-2)*z^8*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[na5W α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand223(hi:Raw.index H≤7):
  (pd 2 (pd 2 (pd 3 (T H)))) =
  (36)*z^4*T (pd 0 (pd 3 (pd 3 H))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 3 H))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand23 α β hi]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0133(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 3 (pd 3 (T H))))) =
  (-2)*z^8*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (-2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand133 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand0223(hi:Raw.index H≤7):
  (pd 0 (pd 2 (pd 2 (pd 3 (T H))))) =
  (36)*z^4*T (pd 0 (pd 1 (pd 3 (pd 3 H)))) +
  (36)*z^5*T (pd 0 (pd 0 (pd 3 (pd 3 H)))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand223 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem na5V(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 2 (pd 2 (T H))))) =
  (48)*z^3*T (pd 0 (pd 2 (pd 2 (pd 3 H)))) +
  (36)*z^4*T (pd 0 (pd 0 (pd 3 (pd 3 H)))) +
  (-48)*z^5*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (4)*z^6*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand122 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die233 hi]
 all_goals ring1
theorem expand1123(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 2 (pd 3 (T H))))) =
  (24)*z^4*T (pd 0 (pd 2 (pd 2 (pd 3 H)))) +
  (-24)*z^6*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand123 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem expand1222(hi:Raw.index H≤7):
  (pd 1 (pd 2 (pd 2 (pd 2 (T H))))) =
  (108)*z^5*T (pd 0 (pd 0 (pd 3 (pd 3 H)))) +
  (-36)*z^6*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (18)*z^8*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[na18 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die233 hi]
 all_goals ring1
theorem nm9e(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H)))))) =
  (-2)*z^8*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (-4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-2)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (2)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0133 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem ndo7(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H)))))) =
  (72)*z^5*T (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H))))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))) +
  (24)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (2)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0223 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nau3 hi]
 all_goals ring1
theorem ndp1(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 (T H)))))) =
  (108)*z^5*T (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H))))) +
  (-36)*z^6*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) +
  (108)*z^6*T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))) +
  (-36)*z^7*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
  (18)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (-2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (18)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (-2)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand1222 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem nbk0(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) =
  (-32)*z^6*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
  (24)*z^8*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-8)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[na5U α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
 all_goals ring1
theorem nb3t(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 (T H)))))) =
  (144)*z^5*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
  (36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))) +
  (-72)*z^7*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
  (12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (-6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[na5V α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nbh5 hi,die233 hi]
 all_goals ring1
theorem na23(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H))))))) =
  (-2)*z^8*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (-6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (3)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-2)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (3)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[nm9e α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem nbj3(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H))))))) =
  (12)*z^7*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (108)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))) +
  (36)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (36)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) +
  (36)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (3)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (12)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (3)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[ndo7 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nau3 hi]
 all_goals ring1
theorem ndo6(hi:Raw.index H≤7):
  (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 (T H))))))) =
  (-36)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))) +
  (216)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))) +
  (-72)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) +
  (18)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (-2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (108)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) +
  (-36)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
  (36)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (-4)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (18)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-2)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (2)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[ndp1 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nau3 hi]
 all_goals ring1
theorem na0h(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) =
  (-32)*z^6*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))) +
  (-32)*z^7*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
  (24)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (24)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-8)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (-8)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[nbk0 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
theorem ndo9(hi:Raw.index H≤7):
  (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 (T H))))))) =
  (-8)*z^6*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))) +
  (144)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))) +
  (-8)*z^7*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
  (36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))) +
  (-72)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) +
  (12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (36)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) +
  (-72)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
  (12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (-6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (12)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-6)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[nb3t α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,naA4 hi]
 all_goals ring1
theorem na26(hi:Raw.index H≤7):
  (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) =
  (240)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))) +
  (-80)*z^7*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
  (-60)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
  (40)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-10)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand11112 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,nbh5 hi,die2222 hi]
 all_goals ring1
theorem nnf1(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-3)∣T (pd 2 (pd 2 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=72) Dp Dp)
 have eq:(72:Form k)*(z^3*T (pd 2 (pd 2 (pd 3 H)))) =
  ((3)*z^0)*(pd 1 (pd 3 (pd 3 (T H)))) +
  ((1)*z^1)*(pd 2 (pd 2 (pd 2 (T H)))) +
  ((-3)*z^2)*(pd 1 (pd 2 (pd 2 (T H)))) +
  ((-3)*z^2)*(pd 1 (pd 1 (pd 3 (T H)))) +
  ((3)*z^3)*(pd 1 (pd 1 (pd 2 (T H)))) +
  z^10*((-1)*z^0*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[expand133 α β hi,na18 α β hi,expand122 α β hi,expand113 α β hi,expand112 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 3 (partial_local 3 h₀))) _)
  (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 (partial_local 2 h₀))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 3 h₀))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h₀))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnf0(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-3)∣T (pd 1 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=108) Dp Dp)
 have eq:(108:Form k)*(z^3*T (pd 1 (pd 3 (pd 3 H)))) =
  ((3)*z^1)*(pd 0 (pd 3 (pd 3 (T H)))) +
  ((3)*z^0)*(pd 2 (pd 2 (pd 3 (T H)))) +
  ((-2)*z^1)*(pd 2 (pd 2 (pd 2 (T H)))) +
  ((-6)*z^2)*(pd 0 (pd 2 (pd 3 (T H)))) +
  ((3)*z^3)*(pd 0 (pd 2 (pd 2 (T H)))) +
  z^10*((-1)*z^0*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[nbj8 α β hi,expand223 α β hi,na18 α β hi,expand023 α β hi,expand022 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 3 (partial_local 3 h₀))) _)
  (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 (partial_local 3 h₀))) _))
  (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 (partial_local 2 h₀))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 3 h₀))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 h₀))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nne9(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 1 (pd 2 (pd 2 (pd 2 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=32) Dp Dp)
 have eq:(32:Form k)*(z^4*T (pd 1 (pd 2 (pd 2 (pd 2 H))))) =
  ((-6)*z^1)*(pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
  ((-12)*z^0)*(pd 0 (pd 1 (pd 3 (pd 3 (T H))))) +
  ((-8)*z^1)*(pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
  ((3)*z^3)*(pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((-12)*z^0)*(pd 0 (pd 2 (pd 2 (pd 3 (T H))))) +
  ((12)*z^0)*(pd 1 (pd 1 (pd 2 (pd 3 (T H))))) +
  ((8)*z^1)*(pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
  ((12)*z^2)*(pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
  ((12)*z^2)*(pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
  ((-6)*z^1)*(pd 1 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((-6)*z^3)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  ((-4)*z^4)*(pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
  z^10*((8)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (7)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[na0Q α β hi,expand0133 α β hi,na5U α β hi,expand1111 α β hi,expand0223 α β hi,expand1123 α β hi,na17 α β hi,na0P α β hi,expand0113 α β hi,na5V α β hi,expand0022 α β hi,expand0111 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nne8(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 1 (pd 1 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=72) Dp Dp)
 have eq:(72:Form k)*(z^4*T (pd 1 (pd 1 (pd 2 (pd 3 H))))) =
  ((-6)*z^1)*(pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
  ((-12)*z^0)*(pd 0 (pd 1 (pd 3 (pd 3 (T H))))) +
  ((-2)*z^1)*(pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
  ((-1)*z^3)*(pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((4)*z^0)*(pd 1 (pd 2 (pd 2 (pd 2 (T H))))) +
  ((-12)*z^0)*(pd 0 (pd 2 (pd 2 (pd 3 (T H))))) +
  ((6)*z^0)*(pd 1 (pd 1 (pd 2 (pd 3 (T H))))) +
  ((4)*z^1)*(pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
  ((6)*z^2)*(pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
  ((6)*z^3)*(pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
  ((-12)*z^1)*(pd 1 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((6)*z^2)*(pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
  ((12)*z^1)*(pd 0 (pd 1 (pd 2 (pd 3 (T H))))) +
  ((-6)*z^4)*(pd 0 (pd 0 (pd 1 (pd 2 (T H))))) +
  z^10*((8)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (7)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[na0Q α β hi,expand0133 α β hi,na5U α β hi,expand1111 α β hi,expand1222 α β hi,expand0223 α β hi,expand1123 α β hi,na17 α β hi,na0P α β hi,expand0013 α β hi,na5V α β hi,expand1112 α β hi,nbj7 α β hi,expand0012 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nne3(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 0 (pd 2 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=72) Dp Dp)
 have eq:(72:Form k)*(z^4*T (pd 0 (pd 2 (pd 2 (pd 3 H))))) =
  ((3)*z^0)*(pd 0 (pd 1 (pd 3 (pd 3 (T H))))) +
  ((1)*z^1)*(pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
  ((-3)*z^2)*(pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((-3)*z^2)*(pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
  ((3)*z^3)*(pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
  z^10*((-1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (-1)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[expand0133 α β hi,na17 α β hi,expand0122 α β hi,expand0113 α β hi,expand0112 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀)))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nne2(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 0 (pd 1 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=108) Dp Dp)
 have eq:(108:Form k)*(z^4*T (pd 0 (pd 1 (pd 3 (pd 3 H))))) =
  ((3)*z^1)*(pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
  ((3)*z^0)*(pd 0 (pd 2 (pd 2 (pd 3 (T H))))) +
  ((-2)*z^1)*(pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
  ((-6)*z^2)*(pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
  ((3)*z^3)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  z^10*((-1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (-1)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[na0Q α β hi,expand0223 α β hi,na17 α β hi,na0P α β hi,expand0022 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nne7(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-5)∣T (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=40) Dp Dp)
 have eq:(40:Form k)*(z^5*T (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) =
  ((5)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) +
  ((10)*z^1)*(pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))) +
  ((-20)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) +
  ((30)*z^2)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
  ((-4)*z^2)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((-20)*z^3)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
  ((15)*z^3)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((-20)*z^4)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((10)*z^5)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
  z^10*((-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
  (-10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-15)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))):=by
  rw[nbk0 α β hi,nbj4 α β hi,nb3s α β hi,expand00113 α β hi,expand11111 α β hi,expand00013 α β hi,expand01111 α β hi,expand00111 α β hi,expand00011 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nne6(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-5)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=6) Dp Dp)
 have eq:(6:Form k)*(z^5*T (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) =
  ((-1)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) +
  ((4)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) +
  ((1)*z^1)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
  ((-6)*z^2)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
  ((-4)*z^2)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
  ((4)*z^3)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
  ((6)*z^3)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) +
  ((-1)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
  ((-4)*z^4)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
  ((1)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))):=by
  rw[nbk0 α β hi,nb3s α β hi,expand11112 α β hi,expand00113 α β hi,nbj6 α β hi,expand00013 α β hi,expand00112 α β hi,expand00003 α β hi,expand00012 α β hi,expand00002 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _))
theorem nne5(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=4) Dp Dp)
 have eq:(4:Form k)*(z^6*T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) =
  ((-10)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) +
  ((2)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((10)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H))))))) +
  ((-5)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((3)*z^2)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((10)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
  ((20)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((-10)*z^3)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-30)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((-2)*z^6)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
  ((10)*z^4)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  z^10*((10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (12)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
  (10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (6)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))):=by
  rw[na16 α β hi,expand000003 α β hi,na23 α β hi,na0h α β hi,expand011111 α β hi,expand000013 α β hi,na25 α β hi,expand001111 α β hi,expand000113 α β hi,expand000001 α β hi,expand000111 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nne1(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 have eq:(120:Form k)*(z^6*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) =
  ((-2)*z^1)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((60)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H))))))) +
  ((-15)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((18)*z^2)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((60)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((-45)*z^3)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-90)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((40)*z^4)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  z^10*((36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (-26)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
  (-10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (-45)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-63)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))):=by
  rw[nbj9 α β hi,na23 α β hi,na0h α β hi,expand011111 α β hi,na25 α β hi,expand001111 α β hi,expand000113 α β hi,expand000111 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nne0(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=6) Dp Dp)
 have eq:(6:Form k)*(z^6*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) =
  ((-1)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((4)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((1)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
  ((-6)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((-4)*z^2)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
  ((4)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
  ((6)*z^3)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))) +
  ((-1)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((-4)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) +
  ((1)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))):=by
  rw[na0h α β hi,na25 α β hi,expand011112 α β hi,expand000113 α β hi,na5T α β hi,expand000013 α β hi,expand000112 α β hi,expand000003 α β hi,expand000012 α β hi,expand000002 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _))
theorem nnd8(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=160) Dp Dp)
 have eq:(160:Form k)*(z^6*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))))) =
  ((-30)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H))))))) +
  ((-5)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((3)*z^2)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((30)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((-10)*z^4)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  z^10*((10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (30)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-10)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (32)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (12)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[na23 α β hi,na0h α β hi,expand011111 α β hi,expand000113 α β hi,expand000111 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀)))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnd7(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=1440) Dp Dp)
 have eq:(1440:Form k)*(z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H))))))) =
  ((24)*z^1)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((30)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) +
  ((-30)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((-36)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
  ((270)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H))))))) +
  ((5)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((-12)*z^2)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-90)*z^0)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H))))))) +
  ((140)*z^1)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H))))))) +
  ((90)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
  ((100)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((-50)*z^3)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((30)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
  ((-330)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((-120)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
  ((-30)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
  ((-100)*z^0)*(pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 (T H))))))) +
  ((110)*z^4)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((90)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 (T H))))))) +
  ((60)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H))))))) +
  z^10*((148)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (-151)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
  (-160)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-430)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-433)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (220)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))):=by
  rw[nbj9 α β hi,na16 α β hi,expand000003 α β hi,na26 α β hi,na23 α β hi,na0h α β hi,expand011111 α β hi,nbj3 α β hi,expand000222 α β hi,expand000023 α β hi,na25 α β hi,expand001111 α β hi,expand000002 α β hi,expand000113 α β hi,expand000022 α β hi,expand011112 α β hi,ndo6 α β hi,expand000111 α β hi,ndo9 α β hi,expand000123 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnd5(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=2880) Dp Dp)
 have eq:(2880:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H))))))) =
  ((-8)*z^1)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-90)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) +
  ((18)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((12)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
  ((-90)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H))))))) +
  ((-15)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((-18)*z^2)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-30)*z^0)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H))))))) +
  ((-20)*z^1)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H))))))) +
  ((90)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
  ((-60)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((30)*z^3)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-18)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
  ((150)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((90)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
  ((60)*z^0)*(pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 (T H))))))) +
  ((-50)*z^4)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-90)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 (T H))))))) +
  ((-60)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H))))))) +
  z^10*((-96)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (99)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
  (100)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (270)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (273)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-120)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))):=by
  rw[nbj9 α β hi,na16 α β hi,expand000003 α β hi,na26 α β hi,na23 α β hi,na0h α β hi,expand011111 α β hi,nbj3 α β hi,expand000222 α β hi,expand000023 α β hi,na25 α β hi,expand001111 α β hi,expand000002 α β hi,expand000113 α β hi,expand011112 α β hi,ndo6 α β hi,expand000111 α β hi,ndo9 α β hi,expand000123 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nnd4(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=108) Dp Dp)
 have eq:(108:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H))))))) =
  ((3)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) +
  ((3)*z^0)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H))))))) +
  ((-2)*z^1)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H))))))) +
  ((-6)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
  ((3)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
  z^10*((-1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-3)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-3)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (-1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[na16 α β hi,nbj3 α β hi,expand000222 α β hi,expand000023 α β hi,expand000022 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nne4(hi:Raw.index H≤7)
  (h6:∀(a b c d:ℕ),a+b+c+d=6→ b+2*c+3*d=7 →
   iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=6) Dp Dp)
 have eq:(6:Form k)*(z^6*T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) =
  ((-63)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))))) +
  ((-7)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((14)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((6)*z^6)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
  ((-63)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((189)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
  ((-35)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((70)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((-210)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((70)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  z^10*((70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (147)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (112)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (29)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
  (-42)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (-14)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))):=by
  rw[na5Q α β hi,expand0000003 α β hi,nbj5 α β hi,expand0000000 α β hi,na24 α β hi,expand0000013 α β hi,expand0000001 α β hi,nbj2 α β hi,na5R α β hi,expand0001111 α β hi]
  have h0001222:(pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))))=0:=h6 2 1 3 0 Dp Dp
  have h0111112:(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0:=h6 0 5 1 0 Dp Dp
  have h0011122:(pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0:=h6 1 3 2 0 Dp Dp
  simp only[h0001222,h0111112,h0011122,map_zero,mul_zero,zero_add,add_zero]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
end
section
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
open LineEight
theorem tenDrop(hi:Raw.index H≤7)(hx:ord x=7)
  (hn:x.degree≤12)(ht:x.degree%2=0∨x 0=0)
  (h6:x.degree=7→ ∀(a b c d:ℕ),a+b+c+d=6→ b+2*c+3*d=7 →
   iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0)
  (h:z^m∣T H):
  z^(min m 10-(10-max (10-x.degree) ((15-x.degree)/2)))∣T (cut x H):=by
 rw[ord_eq] at hx
 rw[deg_eq] at hn ht h6 ⊢
 unfold cut
 have cases:(x 1=0∧x 2=2∧x 3=1) ∨
   (x 1=1∧x 2=0∧x 3=2) ∨
   (x 1=1∧x 2=3∧x 3=0) ∨
   (x 1=2∧x 2=1∧x 3=1) ∨
   (x 1=3∧x 2=2∧x 3=0) ∨
   (x 1=4∧x 2=0∧x 3=1) ∨
   (x 1=5∧x 2=1∧x 3=0) ∨
   (x 1=7∧x 2=0∧x 3=0):=by omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=1∨x 0=3∨x 0=5∨x 0=7∨x 0=9:=by omega
   rcases hu with hu|hu|hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nnf1 α β hi h
   · exact nne3 α β hi h
   · exact nnd5 α β hi h
   · exact nnc7 α β hi h
   · exact nnb9 α β hi h
   · exact nnb3 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=1∨x 0=3∨x 0=5∨x 0=7∨x 0=9:=by omega
   rcases hu with hu|hu|hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nnf0 α β hi h
   · exact nne2 α β hi h
   · exact nnd4 α β hi h
   · exact nnc6 α β hi h
   · exact nnb8 α β hi h
   · exact nnb2 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=2∨x 0=4∨x 0=6∨x 0=8:=by omega
   rcases hu with hu|hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nne9 α β hi h
   · exact nnd8 α β hi h
   · exact nnd0 α β hi h
   · exact nnc2 α β hi h
   · exact nnb5 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=2∨x 0=4∨x 0=6∨x 0=8:=by omega
   rcases hu with hu|hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nne8 α β hi h
   · exact nnd7 α β hi h
   · exact nnc9 α β hi h
   · exact nnc1 α β hi h
   · exact nnb4 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=1∨x 0=3∨x 0=5∨x 0=7:=by omega
   rcases hu with hu|hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nne7 α β hi h
   · exact nne1 α β hi h
   · exact nnd3 α β hi h
   · exact nnc5 α β hi h
   · exact nnb7 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=1∨x 0=3∨x 0=5∨x 0=7:=by omega
   rcases hu with hu|hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nne6 α β hi h
   · exact nne0 α β hi h
   · exact nnd2 α β hi h
   · exact nnc4 α β hi h
   · exact nnb6 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=2∨x 0=4∨x 0=6:=by omega
   rcases hu with hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nne5 α β hi h
   · exact nnd6 α β hi h
   · exact nnc8 α β hi h
   · exact nnc0 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=1∨x 0=3∨x 0=5:=by omega
   rcases hu with hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nne4 α β hi (h6 (by decide)) h
   · exact nnd9 α β hi h
   · exact nnd1 α β hi h
   · exact nnc3 α β hi h
theorem cut_affine7(hu:ord x=7)(hm:∀y∈H.support,ord y=7→y.degree≤x.degree+1)
  (hi:Raw.index H=7):topSlope (cut x H)≤1:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hl:ord (y+x)≤7:=(Finset.le_sup (f:=ord) h).trans hi.le
 have he:ord (y+x)=7:=by
  rw[ord_eq] at hu hl ⊢
  simp only[Finsupp.add_apply] at hl ⊢
  omega
 have hd:=hm _ h he
 rw[ord_eq] at he hu
 simp only[Finsupp.add_apply] at he
 rw[map_add Finsupp.degree,deg_eq] at hd
 rw[slope_eq,deg_eq]
 omega
end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option autoImplicit false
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
theorem flat_jet_iter7{F:Form k}{α β:k}(hr:Raw.index F≤0)
  (h:lineX α^m∣tube α β F)(j:ℕ):
  lineX α^(m-j)∣tube α β (iter 0 j F):=by
 induction j generalizing F m with
 | zero=>simpa only[iter_zero,Nat.sub_zero] using h
 | succ j ih=>
  have step:=partial_local 0 h
  rw[jet0,gone (i:=1) (lt_of_le_of_lt hr (by decide)),map_zero,add_zero] at step
  have hh:=ih (index_lo 0 hr) (cancel_line step)
  rw[Nat.sub_sub,Nat.add_comm 1] at hh
  rw[iter_next]
  exact hh
theorem beyond7{α β:k}(hs:topSlope F≤1)
  (hx:lineX α^m∣tube α β F)(j:ℕ):
  lineX α^(m-1)∣tube α β (iter 0 j F):=by
 obtain⟨hr,hb⟩:=linear_shape hs
 by_cases hj:j≤1
 · exact(pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter7 hr hx j)
 have hn:iter 0 j F=0:=by
  by_contra hh
  obtain⟨x,hx⟩:=support_nonempty.mpr hh
  have hd:=(le_totalDegree (step_mem 0 j hx)).trans hb
  change (x+Finsupp.single (0:Fin 4) j).degree≤1 at hd
  rw[map_add Finsupp.degree] at hd
  simp only[Finsupp.degree_single] at hd
  omega
 rw[hn,map_zero]
 exact dvd_zero _
structure QBase7(H F:Form k) (n:ℕ):Prop where
 mem:F∈box k 10 0 0
 cost:∀(P:Polynomial k) d,P.natDegree≤d→eval (state P) F≠0 →
   (eval (state P) F).natDegree+n*d≤altitude d H
theorem affineCost7{x:Shape}(hn:cut x H≠0)(hs:topSlope (cut x H)≤1):
  QBase7 H (cut x H) x.degree:=by
 obtain⟨hi,hb⟩:=linear_shape hs
 refine⟨full_box.mpr ⟨hb.trans (by decide),hi⟩,?_⟩
 intro P d hp _
 exact(Nat.add_le_add_right (read_degree hp _) _).trans (cut_cost hn d)
theorem Trace.collectWide7(τ:Trace ρ fam D S)(g:Nonempty (Concrete k fam jets))
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=7)
  (hbase:QBase7 H F b)(hn:F≠0)(M κ n:ℕ)(hn₁:n≤M-κ)
  (drop:∀i,lineX (grid ρ i)^(min (μ i) M-κ)∣tube (grid ρ i) (word ρ fam i) F)
  (extra:∀i, ∀j≤10,lineX (grid ρ i)^(min (μ i) M-κ-n)∣tube (grid ρ i) (word ρ fam i) (iter 0 j F)):
  (M-κ)*178295+(M-κ-n)*83849+b*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 obtain⟨hdn,hw⟩:=full_box.mp hbase.mem
 have hb:F.totalDegree ≤251:=by omega
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (regular_section hh.toRich table.toSetup
   (full_box.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz
 have hdeg:=hbase.cost ((fam.g z).map ρ) (131071+D.natDegree) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
 let val:=fun i=>min (μ i) M-κ
 let v:=fun i=>if i∈J then val i else val i-n
 have hroot (i:I):localX (grid ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>exact read_order (hs i hi) (drop i)
  have hdiv:lineX (grid ρ i)^(val i-n)∣F:=by
   refine lift_dvd (β:=word ρ fam i) hw hdn (by omega) ?_
   intro j hj
   exact extra i j hj
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right _ _
 have hr:=(roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _=>hroot i)).trans (Nat.le_refl _)
 have hsum:(M-κ)*178295+(M-κ-n)*83849≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hi:(∑_:I,(M-κ-n))=(M-κ-n)*262144:=by simp[IRSProfile.card_index,mul_comm]
  have hj:(∑i:I,if i∈J then min (M-κ) n else (0:ℕ))=min (M-κ) n *178295:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[show(M-κ)*178295+(M-κ-n)*83849=(M-κ-n)*262144+min (M-κ) n*178295 by omega,
   ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v val;split<;>omega)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _
open Contact.Triple.SevenTen
end Aster71.Swell
end
end
