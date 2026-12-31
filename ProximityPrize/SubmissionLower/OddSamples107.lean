import ProximityPrize.SubmissionLower.OddTools107
import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.FrontJetMid
import ProximityPrize.SubmissionLower.FrontJetHigh
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.PDeriv
import ProximityPrize.SubmissionLower.LowRows107
import ProximityPrize.SubmissionLower.HaltTwelveCore
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option linter.all false
section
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
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem na3c(F:Form k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
theorem na3d(F:Form k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
theorem na3e(F:Form k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
theorem na3f(F:Form k):pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm _ _ _
theorem na3g(F:Form k):pd 3 (pd 1 F)=pd 1 (pd 3 F):=pderiv_comm _ _ _
theorem na3h(F:Form k):pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm _ _ _
private theorem die1111111(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) Dp)
private theorem die111112(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) Dp)
private theorem die11122(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) Dp)
private theorem die1222(hi:Raw.index H≤6):(pd 1 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
private theorem die2222(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
private theorem die11113(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) Dp)
private theorem die1123(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 2 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) Dp)
theorem na3b(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) Dp)
private theorem nb10(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0):
  (pd 1 (pd 1 (pd 2 (pd 2 (T H))))) =
  (-48)*z^5*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (4)*z^6*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[na4f α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,na3c,na3d,na3e,na3f,na3g,na3h,die1111111 hi,die111112 hi,die11122 hi,die1222 hi,die2222 hi,die11113 hi,die1123 hi,na3b hi,ht]
 all_goals ring1
private theorem nf9z(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0):
  (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) =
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
 rw[naU0 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,na3c,na3d,na3e,na3f,na3g,na3h,die1111111 hi,die111112 hi,die11122 hi,die1222 hi,die2222 hi,die11113 hi,die1123 hi,na3b hi,ht]
 all_goals ring1
private theorem nf9v(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) =
  (12)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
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
 rw[nf9z α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,na3c,na3d,na3e,na3f,na3g,na3h,die1111111 hi,die111112 hi,die11122 hi,die1222 hi,die2222 hi,die11113 hi,die1123 hi,na3b hi,ht]
 all_goals ring1
private theorem nf9s(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))))) =
  (36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (-6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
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
 rw[nf9v α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,na3c,na3d,na3e,na3f,na3g,na3h,die1111111 hi,die111112 hi,die11122 hi,die1222 hi,die2222 hi,die11113 hi,die1123 hi,na3b hi,ht]
 all_goals ring1
private theorem nc7m(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))))) =
  (462)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
  (462)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
  (330)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
  (165)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
  (55)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
  (11)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))):=by
 rw[na0C α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,na3c,na3d,na3e,na3f,na3g,na3h,die1111111 hi,die111112 hi,die11122 hi,die1222 hi,die2222 hi,die11113 hi,die1123 hi,na3b hi,ht]
 all_goals ring1
theorem lineEight_maxPower{rowX rowY:Form k}{a b:ℕ}(h:rowX^a∣rowY)(h':rowX^b∣rowY):
  rowX^(max a b)∣rowY:=by
 rcases le_total a b with h₀|h₀
 · rwa[max_eq_right h₀]
 rwa[max_eq_left h₀]
theorem nu40(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 1-0)∣T (pd 1 (pd 2 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 1)) h
 apply cancel_line (m:=min m 1) (w:=0)
 apply strip_unit (small_unit (n:=12) Dp Dp)
 have eq:(12:Form k)*(z^0*T (pd 1 (pd 2 (pd 3 H)))) =
  ((-1)*z^0)*(pd 0 (pd 1 (pd 2 (T H)))) +
  z^1*((-12)*z^0*T (pd 0 (pd 2 (pd 3 H))) +
  (6)*z^1*T (pd 0 (pd 1 (pd 3 H))) +
  (-2)*z^2*T (pd 0 (pd 1 (pd 2 H))) +
  (6)*z^2*T (pd 0 (pd 0 (pd 3 H))) +
  (-2)*z^3*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[na4c α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 1)) _))
theorem nu47(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 3-1)∣T (pd 1 (pd 2 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=1)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^1*T (pd 1 (pd 2 (pd 3 H)))) =
  ((1)*z^0)*(pd 1 (pd 1 (pd 2 (T H)))) +
  ((-2)*z^1)*(pd 0 (pd 1 (pd 2 (T H)))) +
  z^3*((-4)*z^0*T (pd 0 (pd 2 (pd 2 H))) +
  (12)*z^0*T (pd 0 (pd 1 (pd 3 H))) +
  (-4)*z^1*T (pd 0 (pd 1 (pd 2 H))) +
  (6)*z^1*T (pd 0 (pd 0 (pd 3 H))) +
  (2)*z^3*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[na4e α β hi ht,na4c α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))
theorem nu5k(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 5-2)∣T (pd 1 (pd 2 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=2)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^2*T (pd 1 (pd 2 (pd 3 H)))) =
  ((2)*z^0)*(pd 0 (pd 2 (pd 3 (T H)))) +
  ((1)*z^0)*(pd 1 (pd 2 (pd 2 (T H)))) +
  ((-2)*z^2)*(pd 0 (pd 1 (pd 2 (T H)))) +
  z^5*((-4)*z^0*T (pd 0 (pd 1 (pd 2 H))) +
  (-12)*z^0*T (pd 0 (pd 0 (pd 3 H))) +
  (-2)*z^1*T (pd 0 (pd 0 (pd 2 H))) +
  (-1)*z^3*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[nb1Y α β hi ht,na4f α β hi ht,na4c α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 3 h₀))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))
theorem nu4Y(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-3)∣T (pd 1 (pd 2 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=12) Dp Dp)
 have eq:(12:Form k)*(z^3*T (pd 1 (pd 2 (pd 3 H)))) =
  ((-1)*z^0)*(pd 0 (pd 3 (pd 3 (T H)))) +
  ((-1)*z^1)*(pd 1 (pd 1 (pd 3 (T H)))) +
  ((1)*z^0)*(pd 1 (pd 2 (pd 3 (T H)))) +
  ((1)*z^1)*(pd 0 (pd 2 (pd 3 (T H)))) +
  ((-1)*z^1)*(pd 1 (pd 2 (pd 2 (T H)))) +
  ((1)*z^2)*(pd 0 (pd 1 (pd 3 (T H)))) +
  ((1)*z^2)*(pd 1 (pd 1 (pd 2 (T H)))) +
  ((-1)*z^3)*(pd 0 (pd 1 (pd 2 (T H)))):=by
  rw[nc7r α β hi,na7g α β hi,nb11 α β hi ht,nb1Y α β hi ht,na4f α β hi ht,nc7q α β hi,na4e α β hi ht,na4c α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 3 (partial_local 3 h₀))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 h₀))) _))
theorem nu41(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 2-1)∣T (pd 0 (pd 1 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 2)) h
 apply cancel_line (m:=min m 2) (w:=1)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^1*T (pd 0 (pd 1 (pd 2 (pd 3 H))))) =
  ((-1)*z^0)*(pd 0 (pd 0 (pd 1 (pd 2 (T H))))) +
  z^2*((6)*z^0*T (pd 0 (pd 1 (pd 1 (pd 3 H)))) +
  (-2)*z^1*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
  (-12)*z^0*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (12)*z^1*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (-4)*z^2*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (1)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (2)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[na7f α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 2)) _))
theorem nu5b(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 0 (pd 1 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 apply cancel_line (m:=min m 4) (w:=2)
 apply strip_unit (small_unit (n:=288) Dp Dp)
 have eq:(288:Form k)*(z^2*T (pd 0 (pd 1 (pd 2 (pd 3 H))))) =
  ((1)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((12)*z^0)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  ((-4)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((12)*z^0)*(pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
  ((-24)*z^1)*(pd 0 (pd 0 (pd 1 (pd 2 (T H))))) +
  z^4*((-48)*z^0*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
  (-24)*z^0*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-72)*z^0*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (-72)*z^1*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (12)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (-72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-16)*z^2*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (16)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (3)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[naK1 α β hi,nb1X α β hi ht,naW7 α β hi,na4b α β hi ht,na7f α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))
theorem nu5x(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 6-3)∣T (pd 0 (pd 1 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=3)
 apply strip_unit (small_unit (n:=72) Dp Dp)
 have eq:(72:Form k)*(z^3*T (pd 0 (pd 1 (pd 2 (pd 3 H))))) =
  ((-1)*z^1)*(pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((2)*z^0)*(pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
  ((2)*z^2)*(pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((3)*z^0)*(pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((-6)*z^1)*(pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
  z^6*((-6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (-12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-2)*z^1*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 H))))):=by
  rw[naK1 α β hi,naU0 α β hi ht,naW7 α β hi,naZ3 α β hi ht,na4b α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem nu4U(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 0 (pd 1 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=144) Dp Dp)
 have eq:(144:Form k)*(z^4*T (pd 0 (pd 1 (pd 2 (pd 3 H))))) =
  ((-4)*z^0)*(pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
  ((-4)*z^0)*(pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
  ((-3)*z^2)*(pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((-6)*z^0)*(pd 1 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((12)*z^1)*(pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
  ((12)*z^1)*(pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
  ((4)*z^3)*(pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((-12)*z^0)*(pd 0 (pd 1 (pd 2 (pd 3 (T H))))) +
  ((24)*z^1)*(pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((-24)*z^2)*(pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
  z^10*((1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[na2J α β hi ht,naW9 α β hi,naK1 α β hi,nb10 α β hi ht,na1R α β hi,naU0 α β hi ht,naW7 α β hi,na4d α β hi ht,naZ3 α β hi ht,na4b α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nu44(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 3-2)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=2)
 apply strip_unit (small_unit (n:=144) Dp Dp)
 have eq:(144:Form k)*(z^2*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) =
  ((1)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
  ((-4)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
  z^3*((-8)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
  (-1)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (36)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (-24)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (-48)*z^0*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
  (48)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (-24)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (6)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (18)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (-8)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (8)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (3)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
  rw[na36 α β hi ht,nb1V α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))
theorem nu5h(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=3)
 apply strip_unit (small_unit (n:=144) Dp Dp)
 have eq:(144:Form k)*(z^3*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) =
  ((1)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((8)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
  ((4)*z^0)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
  ((1)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
  ((-4)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((2)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
  ((6)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) +
  ((-12)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
  z^5*((-1)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (-6)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (-8)*z^0*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-24)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (8)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (-14)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-18)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (8)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (-15)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
  rw[na4a α β hi,na7d α β hi,nb1W α β hi ht,na36 α β hi ht,na1P α β hi,na37 α β hi,nc7o α β hi ht,nb1V α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))
theorem nu48(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 4-3)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 apply cancel_line (m:=min m 4) (w:=3)
 apply strip_unit (small_unit (n:=240) Dp Dp)
 have eq:(240:Form k)*(z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) =
  ((2)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
  ((1)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
  ((-5)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) +
  z^4*((-3)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (-20)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (-10)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (-40)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (-10)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
  (60)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (-30)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (18)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-8)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (2)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[na2B α β hi ht,naK0 α β hi,na2D α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))
theorem nu5u(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=4)
 apply strip_unit (small_unit (n:=480) Dp Dp)
 have eq:(480:Form k)*(z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) =
  ((-4)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((10)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
  ((20)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
  ((5)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((6)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
  ((-2)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
  ((-20)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((15)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
  ((-40)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) +
  ((20)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))) +
  z^6*((-5)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (-20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-20)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (-35)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (16)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (-30)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (-10)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[naN0 α β hi,na7c α β hi ht,naT9 α β hi,naN2 α β hi,na2B α β hi ht,naK0 α β hi,naL2 α β hi,naN1 α β hi,na2D α β hi ht,nb1U α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem nu5e(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 5-4)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=4)
 apply strip_unit (small_unit (n:=360) Dp Dp)
 have eq:(360:Form k)*(z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) =
  ((-5)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((3)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) +
  ((2)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((-6)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))) +
  z^5*((6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-40)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (30)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (90)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (-60)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (60)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (-72)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
  (72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (-36)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (60)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (18)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (-8)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (30)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
  rw[naT8 α β hi,na68 α β hi ht,naW5 α β hi,na7b α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))
theorem nu5r(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 6-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=5)
 apply strip_unit (small_unit (n:=504) Dp Dp)
 have eq:(504:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) =
  ((-6)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((4)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
  ((3)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((-7)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))) +
  z^6*((21)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (70)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (126)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-84)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (105)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
  (84)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (-42)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (84)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (18)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (-8)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (35)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
  rw[naM9 α β hi,na66 α β hi ht,naT7 α β hi,nb1R α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem nc2T(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(Aster71.Odd.due3 m j)∣T (iter 0 j (pd 1 (pd 2 (pd 3 H)))):=by
 unfold Aster71.Odd.due3
 interval_cases j
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nu4Y α β hi ht h) (nu5k α β hi ht h)) (nu47 α β hi ht h)) (nu40 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nu4U α β hi ht h) (nu5x α β hi ht h)) (nu5b α β hi ht h)) (nu41 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.ner8 α β hi ht h) (nb3Z α β hi ht h)) (nu5h α β hi ht h)) (nu44 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nb3N α β hi ht h) (nbk9 α β hi ht h)) (nu5u α β hi ht h)) (nu48 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (nbm0 α β hi ht h) (nb3V α β hi ht h)) (nu5e α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (nb3J α β hi ht h) (nbk6 α β hi ht h)) (nu5r α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (nbl6 α β hi ht h) (nb3R α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (nb3F α β hi ht h) (nbk2 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(nbl2 α β hi ht h)
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(nb3B α β hi ht h)
   exact(pow_dvd_pow _ (by omega)).trans hv
 · rw[show max (min m 10-3-10) ((min m 10+1-10)/2)=0 by omega,pow_zero]
   exact one_dvd _
theorem ne6c(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 1-0)∣T (pd 2 (pd 2 (pd 2 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 1)) h
 apply cancel_line (m:=min m 1) (w:=0)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^0*T (pd 2 (pd 2 (pd 2 H)))) =
  ((-1)*z^0)*(pd 1 (pd 1 (pd 1 (T H)))) +
  z^1*((12)*z^1*T (pd 0 (pd 2 (pd 2 H))) +
  (-6)*z^3*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[na2K α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 1)) _))
theorem ne6f(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 3-1)∣T (pd 2 (pd 2 (pd 2 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=1)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^1*T (pd 2 (pd 2 (pd 2 H)))) =
  ((-1)*z^1)*(pd 1 (pd 1 (pd 1 (T H)))) +
  z^3*((12)*z^0*T (pd 0 (pd 2 (pd 2 H))) +
  (-6)*z^2*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[na2K α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))
theorem ne6k(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 5-2)∣T (pd 2 (pd 2 (pd 2 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=2)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^2*T (pd 2 (pd 2 (pd 2 H)))) =
  ((3)*z^0)*(pd 1 (pd 1 (pd 3 (T H)))) +
  ((-1)*z^2)*(pd 1 (pd 1 (pd 1 (T H)))) +
  z^5*((6)*z^1*T (pd 0 (pd 0 (pd 2 H))) +
  (-2)*z^3*T (pd 0 (pd 0 (pd 0 H)))):=by
  rw[na7g α β hi,na2K α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 3 h₀))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))
theorem nu4Z(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-3)∣T (pd 2 (pd 2 (pd 2 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^3*T (pd 2 (pd 2 (pd 2 H)))) =
  ((1)*z^0)*(pd 2 (pd 2 (pd 2 (T H)))) +
  ((-3)*z^1)*(pd 1 (pd 2 (pd 2 (T H)))) +
  ((-1)*z^3)*(pd 1 (pd 1 (pd 1 (T H)))) +
  ((3)*z^2)*(pd 1 (pd 1 (pd 2 (T H)))):=by
  rw[nb12 α β hi ht,na4f α β hi ht,na2K α β hi,na4e α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h₀))) _))
theorem ne6d(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 2-1)∣T (pd 0 (pd 2 (pd 2 (pd 2 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 2)) h
 apply cancel_line (m:=min m 2) (w:=1)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^1*T (pd 0 (pd 2 (pd 2 (pd 2 H))))) =
  ((-1)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
  z^2*((12)*z^0*T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
  (12)*z^1*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-6)*z^2*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (-6)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[naW7 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 2)) _))
theorem ne6h(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 0 (pd 2 (pd 2 (pd 2 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 apply cancel_line (m:=min m 4) (w:=2)
 apply strip_unit (small_unit (n:=32) Dp Dp)
 have eq:(32:Form k)*(z^2*T (pd 0 (pd 2 (pd 2 (pd 2 H))))) =
  ((-1)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
  z^4*((24)*z^0*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-8)*z^2*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[naK1 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))
theorem ne6n(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 6-3)∣T (pd 0 (pd 2 (pd 2 (pd 2 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=3)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^3*T (pd 0 (pd 2 (pd 2 (pd 2 H))))) =
  ((3)*z^0)*(pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
  ((-1)*z^2)*(pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
  z^6*((6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (6)*z^1*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (-2)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (-2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[na1R α β hi,naW7 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem nu4V(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 0 (pd 2 (pd 2 (pd 2 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^4*T (pd 0 (pd 2 (pd 2 (pd 2 H))))) =
  ((1)*z^0)*(pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
  ((-1)*z^3)*(pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((-3)*z^1)*(pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((3)*z^2)*(pd 0 (pd 1 (pd 1 (pd 2 (T H))))):=by
  rw[na2J α β hi ht,naW7 α β hi,naZ3 α β hi ht,na4b α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _))
theorem ne6e(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 3-2)∣T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=2)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^2*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) =
  ((-1)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((1)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
  z^3*((4)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
  (12)*z^0*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (6)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (-1)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (8)*z^1*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (-1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))):=by
  rw[na1P α β hi,na37 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))
theorem ne6j(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 5-3)∣T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=3)
 apply strip_unit (small_unit (n:=16) Dp Dp)
 have eq:(16:Form k)*(z^3*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) =
  ((-1)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((4)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
  ((2)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((-2)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
  z^5*((12)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (-2)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (8)*z^0*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (16)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (-8)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (4)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (-9)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (-3)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
  rw[na4a α β hi,na7d α β hi,na1P α β hi,na37 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))
theorem ne6g(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 4-3)∣T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 apply cancel_line (m:=min m 4) (w:=3)
 apply strip_unit (small_unit (n:=80) Dp Dp)
 have eq:(80:Form k)*(z^3*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) =
  ((-6)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
  ((-10)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((15)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
  z^4*((6)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (60)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (15)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (120)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (60)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (10)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (60)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-12)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[naK0 α β hi,naL2 α β hi,naN1 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))
theorem ne6m(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 6-4)∣T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=4)
 apply strip_unit (small_unit (n:=160) Dp Dp)
 have eq:(160:Form k)*(z^4*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) =
  ((-12)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((30)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
  ((-15)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((12)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
  ((40)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-45)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
  z^6*((15)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (120)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (120)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (-15)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (24)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (-30)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (-10)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[naN0 α β hi,naT9 α β hi,naN2 α β hi,naK0 α β hi,naL2 α β hi,naN1 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem ne6i(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 5-4)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=4)
 apply strip_unit (small_unit (n:=40) Dp Dp)
 have eq:(40:Form k)*(z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) =
  ((5)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((-5)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((-5)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((9)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
  z^5*((-9)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (40)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (-40)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (30)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (-70)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (-60)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (-25)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
  rw[naT8 α β hi,naW5 α β hi,naZ2 α β hi,na2A α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))
theorem ne6l(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 6-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=5)
 apply strip_unit (small_unit (n:=56) Dp Dp)
 have eq:(56:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) =
  ((7)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((-9)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((-7)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((14)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
  z^6*((-35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (-105)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (42)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (-140)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (28)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-98)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (-35)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (-5)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
  rw[naM9 α β hi,naT7 α β hi,naW6 α β hi,naZ1 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem nbm7(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(Aster71.Odd.due3 m j)∣T (iter 0 j (pd 2 (pd 2 (pd 2 H)))):=by
 unfold Aster71.Odd.due3
 interval_cases j
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nu4Z α β hi ht h) (ne6k α β hi h)) (ne6f α β hi h)) (ne6c α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nu4V α β hi ht h) (ne6n α β hi h)) (ne6h α β hi h)) (ne6d α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.ner9 α β hi ht h) (nb30 α β hi ht h)) (ne6j α β hi h)) (ne6e α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nb3O α β hi ht h) (force8_000222 α β hi ht h)) (ne6m α β hi h)) (ne6g α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (nbm1 α β hi ht h) (nb3W α β hi ht h)) (ne6i α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (nb3K α β hi ht h) (force8_00000222 α β hi ht h)) (ne6l α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (nbl7 α β hi ht h) (nb3S α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (nb3G α β hi ht h) (nbk3 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(nbl3 α β hi ht h)
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(nb3C α β hi ht h)
   exact(pow_dvd_pow _ (by omega)).trans hv
 · rw[show max (min m 10-3-10) ((min m 10+1-10)/2)=0 by omega,pow_zero]
   exact one_dvd _
theorem nu42(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 2-1)∣T (pd 1 (pd 1 (pd 1 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 2)) h
 apply cancel_line (m:=min m 2) (w:=1)
 apply strip_unit (small_unit (n:=6) Dp Dp)
 have eq:(6:Form k)*(z^1*T (pd 1 (pd 1 (pd 1 (pd 3 H))))) =
  ((1)*z^1)*(pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
  z^2*((-18)*z^0*T (pd 0 (pd 1 (pd 1 (pd 3 H)))) +
  (-1)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
  (-18)*z^1*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (-3)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-3)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[na1N α β hi ht]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 2)) _))
theorem nu5c(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 1 (pd 1 (pd 1 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 apply cancel_line (m:=min m 4) (w:=2)
 apply strip_unit (small_unit (n:=12) Dp Dp)
 have eq:(12:Form k)*(z^2*T (pd 1 (pd 1 (pd 1 (pd 3 H))))) =
  ((-3)*z^0)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  ((2)*z^2)*(pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
  z^4*((-2)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
  (36)*z^0*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (-3)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[nb1X α β hi ht,na1N α β hi ht]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))
theorem nu5y(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 6-3)∣T (pd 1 (pd 1 (pd 1 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=3)
 apply strip_unit (small_unit (n:=12) Dp Dp)
 have eq:(12:Form k)*(z^3*T (pd 1 (pd 1 (pd 1 (pd 3 H))))) =
  ((1)*z^1)*(pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((-6)*z^0)*(pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
  ((-2)*z^0)*(pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
  ((3)*z^0)*(pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((2)*z^3)*(pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
  z^6*((-2)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
  (6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (2)*z^1*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (3)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[naK1 α β hi,na2I α β hi ht,naU0 α β hi ht,naZ3 α β hi ht,na1N α β hi ht]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem nu4W(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 1 (pd 1 (pd 1 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^4*T (pd 1 (pd 1 (pd 1 (pd 3 H))))) =
  ((12)*z^0)*(pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
  ((-4)*z^0)*(pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
  ((8)*z^0)*(pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
  ((3)*z^2)*(pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((-4)*z^3)*(pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
  ((6)*z^0)*(pd 1 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((-12)*z^1)*(pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
  ((-12)*z^1)*(pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
  ((-16)*z^1)*(pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
  ((4)*z^3)*(pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((12)*z^1)*(pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((4)*z^4)*(pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
  z^10*((-1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[na1Q α β hi,na2J α β hi ht,naW9 α β hi,naK1 α β hi,na7e α β hi,nb10 α β hi ht,na2I α β hi ht,na1R α β hi,naU0 α β hi ht,naW7 α β hi,naZ3 α β hi ht,na1N α β hi ht]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nu45(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 3-2)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=2)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) =
  ((1)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
  z^3*((-1)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (-36)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (-4)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (-24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (-6)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (-4)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
  rw[na36 α β hi ht]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))
theorem nu5i(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=3)
 apply strip_unit (small_unit (n:=12) Dp Dp)
 have eq:(12:Form k)*(z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) =
  ((-1)*z^0)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
  ((1)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
  z^5*((-1)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (-3)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (-3)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (6)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (-1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))):=by
  rw[nb1W α β hi ht,na36 α β hi ht]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))
theorem nu49(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 4-3)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 apply cancel_line (m:=min m 4) (w:=3)
 apply strip_unit (small_unit (n:=60) Dp Dp)
 have eq:(60:Form k)*(z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) =
  ((1)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
  z^4*((-1)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (-5)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (-60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (-10)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-30)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (-10)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[na2B α β hi ht]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))
theorem nu5v(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=4)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 have eq:(120:Form k)*(z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) =
  ((-6)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((-5)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
  ((6)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
  z^6*((5)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (30)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (20)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[naN0 α β hi,na7c α β hi ht,na2B α β hi ht]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem nu5f(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 5-4)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=4)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 have eq:(120:Form k)*(z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) =
  ((-1)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((1)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) +
  z^5*((-90)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (-36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))):=by
  rw[naT8 α β hi,na68 α β hi ht]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))
theorem nu4Q(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have eq:(840:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) =
  ((-112)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((1)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
  ((-84)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
  ((-21)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((147)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
  ((378)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
  ((140)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) +
  ((175)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-35)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((-210)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((-350)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((210)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
  ((-105)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))))) +
  ((-630)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))) +
  ((-140)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))))) +
  ((630)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))) +
  z^10*((-14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (7)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
  rw[naT8 α β hi,na2x α β hi,na35 α β hi ht,na2H α β hi,na34 α β hi ht,na1M α β hi,na68 α β hi ht,na2F α β hi,naW5 α β hi,na2C α β hi,naZ2 α β hi,na2A α β hi,nb1T α β hi ht,na7b α β hi ht,nf9s α β hi ht,nb1S α β hi ht]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nu5s(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 6-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=5)
 apply strip_unit (small_unit (n:=210) Dp Dp)
 have eq:(210:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) =
  ((-1)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((1)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
  z^6*((-126)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-42)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))):=by
  rw[naM9 α β hi,na66 α β hi ht]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem nc2R(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤7):
  z^(Aster71.Odd.due4 m j)∣T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 unfold Aster71.Odd.due4
 interval_cases j
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nu4W α β hi ht h222 h123 h) (nu5y α β hi ht h222 h123 h)) (nu5c α β hi ht h222 h123 h)) (nu42 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.nes0 α β hi ht h) (nb31 α β hi ht h)) (nu5i α β hi ht h222 h123 h)) (nu45 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nb3P α β hi ht h) (nbl0 α β hi ht h)) (nu5v α β hi ht h222 h123 h)) (nu49 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (nu4Q α β hi ht h222 h123 h) (nb3X α β hi ht h)) (nu5f α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (nb3L α β hi ht h) (nbk7 α β hi ht h)) (nu5s α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (nbl8 α β hi ht h) (nb3T α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (nb3H α β hi ht h) (nbk4 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(nbl4 α β hi ht h)
   exact(pow_dvd_pow _ (by omega)).trans hv
theorem nu43(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 2-1)∣T (pd 1 (pd 1 (pd 2 (pd 2 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 2)) h
 apply cancel_line (m:=min m 2) (w:=1)
 apply strip_unit (small_unit (n:=4) Dp Dp)
 have eq:(4:Form k)*(z^1*T (pd 1 (pd 1 (pd 2 (pd 2 H))))) =
  ((1)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
  z^2*((-8)*z^0*T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
  (4)*z^1*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
  (-4)*z^1*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (8)*z^2*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (-1)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (-2)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[na1O α β hi]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 2)) _))
theorem nu5d(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 1 (pd 1 (pd 2 (pd 2 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 apply cancel_line (m:=min m 4) (w:=2)
 apply strip_unit (small_unit (n:=12) Dp Dp)
 have eq:(12:Form k)*(z^2*T (pd 1 (pd 1 (pd 2 (pd 2 H))))) =
  ((-2)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((3)*z^2)*(pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
  z^4*((12)*z^0*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
  (12)*z^0*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (12)*z^1*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (-3)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (-4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (-1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[naW7 α β hi,na1O α β hi]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))
theorem nu5z(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 6-3)∣T (pd 1 (pd 1 (pd 2 (pd 2 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=3)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^3*T (pd 1 (pd 1 (pd 2 (pd 2 H))))) =
  ((1)*z^1)*(pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((-12)*z^0)*(pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
  ((-12)*z^1)*(pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
  ((6)*z^3)*(pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
  z^6*((-48)*z^0*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (6)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (-40)*z^1*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (24)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (17)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[naK1 α β hi,na1R α β hi,na39 α β hi,na1O α β hi]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem nu4X(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 1 (pd 1 (pd 2 (pd 2 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^4*T (pd 1 (pd 1 (pd 2 (pd 2 H))))) =
  ((6)*z^0)*(pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
  ((-8)*z^0)*(pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
  ((4)*z^0)*(pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
  ((9)*z^2)*(pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((12)*z^0)*(pd 1 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((-24)*z^1)*(pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
  ((-12)*z^2)*(pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
  ((-4)*z^3)*(pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((12)*z^1)*(pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((6)*z^4)*(pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
  z^10*((-1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[na1Q α β hi,na2J α β hi ht,naW9 α β hi,naK1 α β hi,nb10 α β hi ht,naU0 α β hi ht,na39 α β hi,naW7 α β hi,naZ3 α β hi ht,na1O α β hi]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nu46(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 3-2)∣T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=2)
 apply strip_unit (small_unit (n:=12) Dp Dp)
 have eq:(12:Form k)*(z^2*T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) =
  ((1)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
  z^3*((-24)*z^0*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (6)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (-12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (12)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (-1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (6)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (-2)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
  rw[na1P α β hi]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))
theorem nu5j(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=3)
 apply strip_unit (small_unit (n:=12) Dp Dp)
 have eq:(12:Form k)*(z^3*T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) =
  ((-1)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((1)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
  z^5*((6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (4)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (-1)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-2)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (-1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))):=by
  rw[na4a α β hi,na1P α β hi]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))
theorem nu5a(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 4-3)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 apply cancel_line (m:=min m 4) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) =
  ((1)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  z^4*((6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (-36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (18)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (-1)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (18)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (-3)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (6)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (-3)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[naL2 α β hi]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))
theorem nu5w(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=4)
 apply strip_unit (small_unit (n:=360) Dp Dp)
 have eq:(360:Form k)*(z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) =
  ((-6)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((-30)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
  ((-15)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((6)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
  ((20)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  z^6*((30)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (100)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (120)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-60)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (135)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-48)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (90)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (25)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[naN0 α β hi,naT9 α β hi,naN2 α β hi,naK0 α β hi,naL2 α β hi]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem nu5g(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 5-4)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=4)
 apply strip_unit (small_unit (n:=360) Dp Dp)
 have eq:(360:Form k)*(z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) =
  ((1)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((-1)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((5)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  z^5*((80)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (-5)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-240)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (150)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (-20)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (-60)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (108)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (-30)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (28)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (-20)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (-5)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
  rw[naT8 α β hi,naW5 α β hi,naZ2 α β hi]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))
theorem nu4R(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have eq:(840:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) =
  ((-21)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((-2)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
  ((-168)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
  ((21)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((294)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
  ((252)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
  ((-70)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((35)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((-105)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((-35)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-210)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))))) +
  ((-420)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))) +
  ((420)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))) +
  z^10*((21)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (28)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (9)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
  rw[naT8 α β hi,na2x α β hi,na35 α β hi ht,na2H α β hi,na34 α β hi ht,na1M α β hi,na2F α β hi,naW5 α β hi,na2C α β hi,naZ2 α β hi,nb1T α β hi ht,na7b α β hi ht,nb1S α β hi ht]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nu5t(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 6-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=5)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have eq:(840:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) =
  ((3)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((-3)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((7)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  z^6*((-7)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (210)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (-35)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-420)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (294)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (-70)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-84)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (168)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (-70)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (36)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (-35)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (-7)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
  rw[naM9 α β hi,naT7 α β hi,naW6 α β hi]
  try simp only[h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem nc2S(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤7):
  z^(Aster71.Odd.due4 m j)∣T (iter 0 j (pd 1 (pd 1 (pd 2 (pd 2 H))))):=by
 unfold Aster71.Odd.due4
 interval_cases j
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nu4X α β hi ht h222 h123 h) (nu5z α β hi ht h222 h123 h)) (nu5d α β hi ht h222 h123 h)) (nu43 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.nes1 α β hi ht h) (nb32 α β hi ht h)) (nu5j α β hi ht h222 h123 h)) (nu46 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nb3Q α β hi ht h) (nbl1 α β hi ht h)) (nu5w α β hi ht h222 h123 h)) (nu5a α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (nu4R α β hi ht h222 h123 h) (nb3Y α β hi ht h)) (nu5g α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (nb3M α β hi ht h) (nbk8 α β hi ht h)) (nu5t α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (nbl9 α β hi ht h) (nb3U α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (nb3I α β hi ht h) (nbk5 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(nbl5 α β hi ht h)
   exact(pow_dvd_pow _ (by omega)).trans hv
theorem nu4S(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)(h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=20) Dp Dp)
 have eq:(20:Form k)*(z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) =
  ((5)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((8)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
  ((1)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-4)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
  ((-24)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
  ((-5)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((15)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((-15)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((20)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
  z^10*((-1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (2)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (-2)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (-1)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
  rw[naT8 α β hi,na35 α β hi ht,na2H α β hi,na34 α β hi ht,na1M α β hi,naW5 α β hi,na2C α β hi,naZ2 α β hi,na2A α β hi]
  try simp only[h222,h123,h1113,h1122,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nu4O(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)(h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=2520) Dp Dp)
 have eq:(2520:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) =
  ((-270)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
  ((55)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) +
  ((144)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))))) +
  ((756)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))))) +
  ((360)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))))) +
  ((-810)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) +
  ((378)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
  ((2268)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
  ((-1848)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
  ((-2016)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))))) +
  ((1008)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))))) +
  z^10*((84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
  (144)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
  (36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
  (-216)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
  (108)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
  (-45)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
  (-25)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))):=by
  rw[na31 α β hi,na63 α β hi,nb1P α β hi ht,nb1N α β hi ht,na65 α β hi,na3Z α β hi,na69 α β hi,na32 α β hi,na33 α β hi,nb1O α β hi ht,nb1Q α β hi ht]
  try simp only[h222,h123,h1113,h1122,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nu4M(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)(h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=1848) Dp Dp)
 have eq:(1848:Form k)*(z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) =
  ((11)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))))) +
  ((16)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))))) +
  ((-77)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))))) +
  ((88)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))))) +
  ((-33)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))))) +
  z^10*((-198)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
  (198)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) +
  (-264)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
  (44)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) +
  (44)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))))) +
  (-154)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
  (-44)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
  (-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))):=by
  rw[na64 α β hi,nc7m α β hi ht,nb1J α β hi,nb1L α β hi,nb1M α β hi]
  try simp only[h222,h123,h1113,h1122,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nu4T(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)(h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=14) Dp Dp)
 have eq:(14:Form k)*(z^6*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) =
  ((-21)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((10)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
  ((-84)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
  ((-21)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((42)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
  ((168)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
  ((70)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-35)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((-105)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((-35)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  z^10*((21)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (28)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (11)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
  rw[naT8 α β hi,na2x α β hi,na35 α β hi ht,na2H α β hi,na34 α β hi ht,na1M α β hi,na2F α β hi,naW5 α β hi,na2C α β hi,naZ2 α β hi]
  try simp only[h222,h123,h1113,h1122,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nu4P(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)(h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=56) Dp Dp)
 have eq:(56:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) =
  ((54)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
  ((5)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) +
  ((-24)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))))) +
  ((-126)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))))) +
  ((-72)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))))) +
  ((60)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) +
  ((-42)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
  ((-252)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
  ((224)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
  ((336)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))))) +
  ((-168)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))))) +
  z^10*((-28)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-48)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
  (-12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
  (36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
  (-24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
  (9)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
  (5)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))):=by
  rw[na31 α β hi,na63 α β hi,nb1P α β hi ht,nb1N α β hi ht,na65 α β hi,na3Z α β hi,na69 α β hi,na32 α β hi,na33 α β hi,nb1O α β hi ht,nb1Q α β hi ht]
  try simp only[h222,h123,h1113,h1122,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nu4N(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h123:(pd 1 (pd 2 (pd 3 H)))=0)(h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=462) Dp Dp)
 have eq:(462:Form k)*(z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) =
  ((-11)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))))) +
  ((6)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))))) +
  z^10*((330)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
  (330)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
  (165)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
  (44)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
  (5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))):=by
  rw[na64 α β hi,nc7m α β hi ht]
  try simp only[h222,h123,h1113,h1122,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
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
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem cut_affine(hu:ord x=6)(hm:∀y∈H.support,ord y=6→y.degree≤x.degree+1)
  (hi:Raw.index H=6):topSlope (cut x H)≤1:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hl:ord (y+x)≤6:=(Finset.le_sup (f:=ord) h).trans hi.le
 have he:ord (y+x)=6:=by
  rw[ord_eq] at hu hl ⊢
  simp only[Finsupp.add_apply] at hl ⊢
  omega
 have hd:=hm _ h he
 rw[ord_eq] at he hu
 simp only[Finsupp.add_apply] at he
 rw[map_add Finsupp.degree,deg_eq] at hd
 rw[slope_eq,deg_eq]
 omega
theorem even10(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (x:Shape)(hx:ord x=6)(h₃:x 3≤1)(hn:x.degree≤12)(he:x.degree%2=0)(i:ι):
  lineX (pin i)^(min (μ i) 10-(10-(14-x.degree)/2))∣tube (pin i) (msg i) (cut x H):=by
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn he ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤9:=by omega
   interval_cases x 0
   · omega
   · exact ndx6 _ _ hu.le hz hh
   · omega
   · exact nb3O _ _ hu.le hz hh
   · omega
   · exact nb3K _ _ hu.le hz hh
   · omega
   · exact nb3G _ _ hu.le hz hh
   · omega
   · exact nb3C _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤9:=by omega
   interval_cases x 0
   · omega
   · exact ndx5 _ _ hu.le hz hh
   · omega
   · exact nb3N _ _ hu.le hz hh
   · omega
   · exact nb3J _ _ hu.le hz hh
   · omega
   · exact nb3F _ _ hu.le hz hh
   · omega
   · exact nb3B _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact ndx9 _ _ hu.le hz hh
   · omega
   · exact nb3Q _ _ hu.le hz hh
   · omega
   · exact nb3M _ _ hu.le hz hh
   · omega
   · exact nb3I _ _ hu.le hz hh
   · omega
   · exact nb3E _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact ndx8 _ _ hu.le hz hh
   · omega
   · exact nb3P _ _ hu.le hz hh
   · omega
   · exact nb3L _ _ hu.le hz hh
   · omega
   · exact nb3H _ _ hu.le hz hh
   · omega
   · exact nb3D _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · omega
   · exact ndx4 _ _ hu.le hz hh
   · omega
   · exact ndx2 _ _ hu.le hz hh
   · omega
   · exact ndx0 _ _ hu.le hz hh
   · omega
   · exact ndw8 _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact ndx7 _ _ hu.le hz hh
   · omega
   · exact ndx3 _ _ hu.le hz hh
   · omega
   · exact ndx1 _ _ hu.le hz hh
   · omega
   · exact ndw9 _ _ hu.le hz hh
theorem low10(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (x:Shape)(hx:ord x=6)(h₃:x 3≤1)(hn:x.degree≤5)(he:x.degree%2=1)(i:ι):
  lineX (pin i)^(min (μ i) 10-(10-(15-x.degree)/2))∣tube (pin i) (msg i) (cut x H):=by
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn he ⊢
 unfold cut
 have cases:
  (x 0=0∧x 1=0∧x 2=3∧x 3=0) ∨
  (x 0=0∧x 1=1∧x 2=1∧x 3=1) ∨
  (x 0=0∧x 1=4∧x 2=1∧x 3=0) ∨
  (x 0=1∧x 1=2∧x 2=2∧x 3=0) ∨
  (x 0=2∧x 1=0∧x 2=3∧x 3=0) ∨
  (x 0=1∧x 1=3∧x 2=0∧x 3=1) ∨
  (x 0=2∧x 1=1∧x 2=1∧x 3=1):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩
 · rw[a,b,c,e]
   exact LowRows.np9n _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact LowRows.np9m _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact LowRows.np9l _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact LowRows.nes1 _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact LowRows.ner9 _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact LowRows.nes0 _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact LowRows.ner8 _ _ hu.le hz hh
theorem smallOdd(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hd:131071≤d)
  (v:Shape)(hq:ord v=6)(hv:v∈H.support)(hl:v.degree≤5)(hpv:v.degree%2=1)
  (hmax:∀y∈H.support,ord y=6→y.degree≤v.degree):
  1756865≤(∑i,(10-μ i))+altitude d H:=by
 have hn:=cut_ne hv (by omega)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq hmax hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(15-v.degree)/2
 let val:=fun i=>min (μ i) 10-(10-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (low10 hp hu ht v hq ht' hl hpv i)) y)
 have hv:R*262144≤(∑i,(10-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 interval_cases v.degree<;>omega
end LineEight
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
variable{F G:Form k}
open Contact.Triple.LineEight
theorem affineCost{x:Shape}(hn:cut x H≠0)(hs:topSlope (cut x H)≤1):
  QBase H (cut x H) x.degree:=by
 obtain⟨hi,hb⟩:=linear_shape hs
 refine⟨full_box.mpr ⟨hb.trans (by decide),hi⟩,?_⟩
 intro P d hp _
 exact(Nat.add_le_add_right (read_degree hp _) _).trans (cut_cost hn d)
theorem beyond{α β:k}(hs:topSlope F≤1)
  (hx:lineX α^m∣tube α β F)(j:ℕ):
  lineX α^(m-1)∣tube α β (iter 0 j F):=by
 obtain⟨hr,hb⟩:=linear_shape hs
 by_cases hj:j≤1
 · exact(pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter hr hx j)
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
theorem Trace.oddTen(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=1):
  1756865≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H+6*(952-D.natDegree):=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho
 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 by_cases hsmall:v.degree≤5
 · exact(smallOdd (grid_inj ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
    v hq hv hsmall ho hm).trans (Nat.le_add_right ..)
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hn:=cut_ne hv (by omega)
 have h₃:v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 have h₀:0<v 0:=by
  rw[deg_eq] at ho hsmall
  rw[ord_eq] at hq
  omega
 let x:=v-Finsupp.single (0:Fin 4) 1
 have hx:x 0+1=v 0∧x 1=v 1∧x 2=v 2∧x 3=v 3:=by
  simp[x,Finsupp.single_apply];omega
 have hd':x.degree+1=v.degree:=by rw[deg_eq,deg_eq];omega
 have hi:ord x=6:=by rw[ord_eq] at hq ⊢;omega
 have hdiff:pd 0 (cut x H)=cut v H:=by
  unfold cut
  rw[←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
 have hn':cut x H≠0:=fun hz=>hn (by rw[←hdiff,hz,map_zero])
 have hs:=cut_affine hi (fun y hy he=>(hm y hy he).trans hd'.ge) hu
 have drop:=even10 hp hu ht x hi (by omega) (by omega) (by omega)
 have short:=τ.short
 have pos:=τ.positive
 have hr:=τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(14-x.degree)/2) 1
  (by omega) drop (fun i j _=>beyond hs (drop i) j)
 have lo:6≤x.degree:=by omega
 have up:x.degree≤12:=by omega
 interval_cases x.degree<;>omega
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{H:Form k}
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
/-- A derivative at maximal weight with a positive zeroth coordinate has no
support when all top terms of that degree omit the zeroth coordinate. -/
theorem pure_vanish{a b c d n:ℕ}(hu:Raw.index H=6)
  (hm:∀y∈H.support,ord y=6→n≤y.degree→y 0=0)
  (h0:0<a)(hw:b+2*c+3*d=6)(hd:n≤a+b+c+d):
  iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0:=by
 by_contra hn
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let v:Shape:=y+Finsupp.single 0 a+Finsupp.single 1 b +
  Finsupp.single 2 c+Finsupp.single 3 d
 have hx:v∈H.support:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 have hl:ord v≤6:=(Finset.le_sup (f:=ord) hx).trans hu.le
 have he:ord v=6:=by
  rw[ord_eq] at hl ⊢
  simp[v,Finsupp.single_apply] at hl ⊢
  omega
 have hd':n≤v.degree:=by
  rw[deg_eq]
  simp[v,Finsupp.single_apply]
  omega
 have hv:=hm v hx he hd'
 simp[v,Finsupp.single_apply] at hv
 omega
theorem pure_drop(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (x:Shape)(hx:ord x=6)(h₃:x 3≤1)(hs:x.degree≤6)
  (he:x.degree%2=0)(h0:x 0=0)
  (hm:∀y∈H.support,ord y=6→x.degree≤y.degree→y 0=0)(i:ι):
  lineX (pin i)^(min (μ i) 10-(10-(16-x.degree)/2))∣tube (pin i) (msg i) (cut x H):=by
 have hz:=two_zero ht
 have hd:=deg_eq x
 rw[ord_eq] at hx
 have cases:(x 1=2∧x 2=2∧x 3=0)∨(x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=6∧x 2=0∧x 3=0):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · have h0222:=pure_vanish (a:=1) (b:=0) (c:=3) (d:=0) hu hm Dp Dp (by omega)
   have h0123:=pure_vanish (a:=1) (b:=1) (c:=1) (d:=1) hu hm Dp Dp (by omega)
   rw[deg_eq,cut,h0,a,b,c]
   simp only[iter_more,iter_zero] at h0222 h0123 ⊢
   exact nw0K _ _ hu.le hz h0222 h0123 (hp i).divides
 · have h0123:=pure_vanish (a:=1) (b:=1) (c:=1) (d:=1) hu hm Dp Dp (by omega)
   rw[deg_eq,cut,h0,a,b,c]
   simp only[iter_more,iter_zero] at h0123 ⊢
   exact nw0J _ _ hu.le hz h0123 (hp i).divides
 · have h000222:=pure_vanish (a:=3) (b:=0) (c:=3) (d:=0) hu hm Dp Dp (by omega)
   have h000123:=pure_vanish (a:=3) (b:=1) (c:=1) (d:=1) hu hm Dp Dp (by omega)
   have h011112:=pure_vanish (a:=1) (b:=4) (c:=1) (d:=0) hu hm Dp Dp (by omega)
   rw[deg_eq,cut,h0,a,b,c]
   simp only[iter_more,iter_zero] at h000222 h000123 h011112 ⊢
   exact nw0I _ _ hu.le hz h000222 h000123 h011112 (hp i).divides
/- At positive height each even summit has degree at least four.
Keeping the measured cost of these four derivatives strengthens the bound. -/
theorem plusBudget8'{h:ℕ}(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=0)(hd:0<h)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤10 →
   ∀i,lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1572860+4*h≤(∑i,(8-μ i))+altitude (131071+h) H:=by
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
 have hcost:=cut_cost hn (131071+h)
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 by_cases hl:11≤v.degree
 · have hbase:=Nat.mul_le_mul_right (131071+h) (show 12≤v.degree by omega)
   omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(12-v.degree)/2
 let val:=fun i=>min (μ i) 8-(8-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(8-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling (131071+h) _ y hy
 unfold R at hv
 have hlow:4≤v.degree:=by
  have hdeg:=deg_eq v
  rw[ord_eq] at hq
  omega
 have hup:v.degree≤10:=by omega
 interval_cases v.degree<;>omega
set_option maxHeartbeats 8000000 in
theorem plusReserve8'{h:ℕ}(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=0)(hd:0<h):
  1572860+4*h≤(∑i,(8-μ i))+altitude (131071+h) H:=by
 apply plusBudget8' hi hc hp hu ht hb hpv hd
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
   (x 1=6∧x 2=0∧x 3=0):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact force8_222 _ _ hu.le hz hh
   · exact nb4p _ _ hu.le hz hh
   · exact nb4j _ _ hu.le hz hh
   · exact force8_000222 _ _ hu.le hz hh
   · exact nb4b _ _ hu.le hz hh
   · exact force8_00000222 _ _ hu.le hz hh
   · exact nb34 _ _ hu.le hz hh
   · exact nbk3 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact nb4u _ _ hu.le hz hh
   · exact nb4o _ _ hu.le hz hh
   · exact nb4i _ _ hu.le hz hh
   · exact nbk9 _ _ hu.le hz hh
   · exact nb4a _ _ hu.le hz hh
   · exact nbk6 _ _ hu.le hz hh
   · exact nb33 _ _ hu.le hz hh
   · exact nbk2 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact nb4t _ _ hu.le hz hh
   · exact nb4n _ _ hu.le hz hh
   · exact nbl1 _ _ hu.le hz hh
   · exact nb4f _ _ hu.le hz hh
   · exact nbk8 _ _ hu.le hz hh
   · exact nb37 _ _ hu.le hz hh
   · exact nbk5 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact nb4s _ _ hu.le hz hh
   · exact nb4m _ _ hu.le hz hh
   · exact nbl0 _ _ hu.le hz hh
   · exact nb4e _ _ hu.le hz hh
   · exact nbk7 _ _ hu.le hz hh
   · exact nb36 _ _ hu.le hz hh
   · exact nbk4 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact nb4r _ _ hu.le hz hh
   · exact nb4l _ _ hu.le hz hh
   · exact nb4h _ _ hu.le hz hh
   · exact nb4d _ _ hu.le hz hh
   · exact nb39 _ _ hu.le hz hh
   · exact nb35 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤4:=by omega
   interval_cases x 0
   · exact nb4q _ _ hu.le hz hh
   · exact nb4k _ _ hu.le hz hh
   · exact nb4g _ _ hu.le hz hh
   · exact nb4c _ _ hu.le hz hh
   · exact nb38 _ _ hu.le hz hh
/- An odd summit of weight six has degree at least three.
The actual height contributes once for each derivative. -/
theorem plusBudget9'{h:ℕ}(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=1)(hd:0<h)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤11 →
   ∀i,lineX (pin i)^(min (μ i) 9-(9-(13-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1703933+3*h≤(∑i,(9-μ i))+altitude (131071+h) H:=by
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
 have hcost:=cut_cost hn (131071+h)
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 by_cases hl:12≤v.degree
 · have hbase:=Nat.mul_le_mul_right (131071+h) (show 13≤v.degree by omega)
   omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(13-v.degree)/2
 let val:=fun i=>min (μ i) 9-(9-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(9-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling (131071+h) _ y hy
 unfold R at hv
 have hlow:3≤v.degree:=by
  have hdeg:=deg_eq v
  rw[ord_eq] at hq
  omega
 have hup:v.degree≤11:=by omega
 interval_cases v.degree<;>omega
set_option maxHeartbeats 8000000 in
theorem plusReserve9'{h:ℕ}(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=1)(hd:0<h):
  1703933+3*h≤(∑i,(9-μ i))+altitude (131071+h) H:=by
 apply plusBudget9' hi hc hp hu ht hb hpv hd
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
   (x 1=6∧x 2=0∧x 3=0):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact nb45 _ _ hu.le hz hh
   · exact nb4Z _ _ hu.le hz hh
   · exact nb4T _ _ hu.le hz hh
   · exact nb4N _ _ hu.le hz hh
   · exact nbm1 _ _ hu.le hz hh
   · exact nb4D _ _ hu.le hz hh
   · exact nbl7 _ _ hu.le hz hh
   · exact nb4w _ _ hu.le hz hh
   · exact nbl3 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact nb44 _ _ hu.le hz hh
   · exact nb4Y _ _ hu.le hz hh
   · exact nb4S _ _ hu.le hz hh
   · exact nb4M _ _ hu.le hz hh
   · exact nbm0 _ _ hu.le hz hh
   · exact nb4C _ _ hu.le hz hh
   · exact nbl6 _ _ hu.le hz hh
   · exact nb4v _ _ hu.le hz hh
   · exact nbl2 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact nb43 _ _ hu.le hz hh
   · exact nb4X _ _ hu.le hz hh
   · exact nb4R _ _ hu.le hz hh
   · exact nb4L _ _ hu.le hz hh
   · exact nb4H _ _ hu.le hz hh
   · exact nbl9 _ _ hu.le hz hh
   · exact nb4z _ _ hu.le hz hh
   · exact nbl5 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact nb42 _ _ hu.le hz hh
   · exact nb4W _ _ hu.le hz hh
   · exact nb4Q _ _ hu.le hz hh
   · exact nb4K _ _ hu.le hz hh
   · exact nb4G _ _ hu.le hz hh
   · exact nbl8 _ _ hu.le hz hh
   · exact nb4y _ _ hu.le hz hh
   · exact nbl4 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact nb41 _ _ hu.le hz hh
   · exact nb4V _ _ hu.le hz hh
   · exact nb4P _ _ hu.le hz hh
   · exact nb4J _ _ hu.le hz hh
   · exact nb4F _ _ hu.le hz hh
   · exact nb4B _ _ hu.le hz hh
   · exact nb4x _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact nb40 _ _ hu.le hz hh
   · exact nb4U _ _ hu.le hz hh
   · exact nb4O _ _ hu.le hz hh
   · exact nb4I _ _ hu.le hz hh
   · exact nb4E _ _ hu.le hz hh
   · exact nb4A _ _ hu.le hz hh
theorem even_cost(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hu:Raw.index H=6)(v:Shape)(hq:ord v=6)(hv:v∈H.support)
  (hl:v.degree≤12)(hmax:∀y∈H.support,ord y=6→y.degree≤v.degree)
  (d R:ℕ)(hr:R≤10)
  (drop:∀i,lineX (pin i)^(min (μ i) 10-(10-R))∣tube (pin i) (msg i) (cut v H)):
  R*262144+v.degree*d≤(∑i,(10-μ i))+altitude d H:=by
 have hn:=cut_ne hv (by omega)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq hmax hu
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let val:=fun i=>min (μ i) 10-(10-R)
 have hroots:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop i)) y)
 have hv:R*262144≤(∑i,(10-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val;omega)
 have he:=Raw.ceiling d _ y hy
 have haux:=hroots.trans ((Nat.le_add_right _ _).trans he)
 apply(Nat.add_le_add_right hv _).trans
 rw[Nat.add_assoc]
 exact add_le_add le_rfl ((Nat.add_le_add_right haux _).trans hcost)
end LineEight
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
variable{F G:Form k}
open Contact.Triple.LineEight
theorem Trace.evenTen(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=0):
  1842616≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H+8*(952-D.natDegree):=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho
 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have short:=τ.short
 have pos:=τ.positive
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hl:v.degree≤12:=by omega
 have h₃:v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 by_cases hlarge:8≤v.degree
 · have hr:=even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
    (131071+D.natDegree) ((14-v.degree)/2) (by omega) (even10 hp hu ht v hq h₃ hl ho)
   interval_cases v.degree<;>omega
 by_cases hex:∃w∈H.support,ord w=6∧w.degree=v.degree∧0<w 0
 · obtain⟨w,hw,hwq,hwdeg,hw₀⟩:=hex
   have hn:=cut_ne hw (by omega)
   have hw₃:w 3≤1:=by
    rw[←Clipped.tag_eq]
    exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hw).trans ht
   let x:=w-Finsupp.single (0:Fin 4) 1
   have hx:x 0+1=w 0∧x 1=w 1∧x 2=w 2∧x 3=w 3:=by
    simp[x,Finsupp.single_apply];omega
   have hd':x.degree+1=w.degree:=by rw[deg_eq,deg_eq];omega
   have hi:ord x=6:=by rw[ord_eq] at hwq ⊢;omega
   have hdiff:pd 0 (cut x H)=cut w H:=by
    unfold cut
    rw[←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
   have hn':cut x H≠0:=fun hz=>hn (by rw[←hdiff,hz,map_zero])
   have hs:=cut_affine hi (fun y hy he=>(hm y hy he).trans (by omega)) hu
   have drop:=low10 hp hu ht x hi (by omega) (by omega) (by omega)
   have hr:=τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(15-x.degree)/2) 1
    (by omega) drop (fun i j _=>beyond hs (drop i) j)
   have up:x.degree≤5:=by omega
   interval_cases x.degree<;>omega
 have hpure:∀y∈H.support,ord y=6→v.degree≤y.degree→y 0=0:=by
  intro y hy he hy'
  by_contra hne
  exact hex ⟨y,hy,he,le_antisymm (hm y hy he) hy',Nat.pos_of_ne_zero hne⟩
 have hv0:=hpure v hv hq le_rfl
 have hr:=even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
  (131071+D.natDegree) ((16-v.degree)/2) (by omega) (pure_drop hp hu ht v hq h₃ (by omega) ho hv0 hpure)
 interval_cases v.degree<;>omega
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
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
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem singleOfCut(hi:Raw.index H=6)(hu:ord x=6)
  (hm:∀y∈H.support,ord y=6→y.degree≤r+x.degree)
  (hn:cut x H≠0)(d:ℕ):
  ∃P:Polynomial (Polynomial k),Odd.lift P=cut x H∧P≠0∧P.natDegree≤r ∧
   Odd.height d P+d*x.degree≤altitude d H:=by
 have hs (y:Shape) (hy:y∈(cut x H).support):y=Finsupp.single 0 (y 0)∧y.degree≤r:=by
  unfold cut at hy
  have hv:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
  rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
    + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at hv
  have hl:ord (y+x)≤6:=(Finset.le_sup (f:=ord) hv).trans hi.le
  have he:ord (y+x)=6∧y 1=0∧y 2=0∧y 3=0:=by
   rw[ord_eq] at hu hl ⊢
   simp only[Finsupp.add_apply] at hl ⊢
   omega
  have hd:=hm _ hv he.1
  rw[map_add Finsupp.degree] at hd
  refine⟨?_,by omega⟩
  ext i
  fin_cases i<;>simp[he.2.1,he.2.2.1,he.2.2.2]
 obtain⟨P,hp⟩:=Odd.from_single (G:=cut x H) (fun y hy=>(hs y hy).1)
 have hp':P≠0:=by intro he;exact hn (hp.symm.trans (by simp[he,Odd.lift]))
 have hy (i:ℕ) (hc:P.coeff i≠0):Finsupp.single 0 i∈(cut x H).support:=by
  rwa[MvPolynomial.mem_support_iff,←hp,Odd.lift_coeff]
 refine⟨P,hp,hp',?_,?_⟩
 · simpa using (hs _ (hy _ (Polynomial.leadingCoeff_ne_zero.mpr hp'))).2
 have hv:Odd.height d P≤altitude d (cut x H):=by
  refine Odd.height_upper hp' fun i hc=> ?_
  have hx:=Raw.ceiling d _ _ (hy i hc)
  rwa[←hp,Odd.lift_coeff,Finsupp.degree_single,hp] at hx
 rw[Nat.mul_comm d]
 exact(Nat.add_le_add_right hv _).trans (cut_cost hn d)
theorem atTube(α β:k):
  eval (0:Fin 4→ Polynomial k) (tube α β (xx 0))=Polynomial.C β:=by
 simp[tube_X,lead]
theorem mapCut{P:Polynomial (Polynomial k)}(hp:Odd.lift P=F)(hj:j≤10)
  (h:lineX α^m∣tube α β (iter 0 j F)):
  (Polynomial.X-Polynomial.C α)^m∣(Polynomial.taylor (Polynomial.C β) P).coeff j:=by
 rw[←hp] at h
 exact Odd.lift_divides (atTube α β) hj h
def axis22(a b c:ℕ):Shape:=Finsupp.equivFunOnFinite.symm ![0,a,b,c]
theorem axisOrd(a b c:ℕ):ord (axis22 a b c)=a+2*b+3*c:=by
 rw[ord_eq]<;>rfl
theorem axisDegree(a b c:ℕ):(axis22 a b c).degree=a+b+c:=by
 rw[deg_eq]
 change 0+a+b+c=a+b+c
 rw[Nat.zero_add]
theorem axisCut(a b c:ℕ)(H:Form k):
  cut (axis22 a b c) H=iter 1 a (iter 2 b (iter 3 c H)):=by
 have h0:axis22 a b c 0=0:=rfl
 have h1:axis22 a b c 1=a:=rfl
 have h2:axis22 a b c 2=b:=rfl
 have h3:axis22 a b c 3=c:=rfl
 rw[cut,h0,iter_zero,h1,h2,h3]
theorem axisNil(n:ℕ):iter 0 n (0:Form k)=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[iter_more,ih,map_zero]
theorem nfp2(hi:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (hs:topSlope H≤16∨H.totalDegree≤12)(hb:H.totalDegree≤13)
  (h222:pd 2 (pd 2 (pd 2 H))=0)(h123:pd 1 (pd 2 (pd 3 H))=0)
  (ho:summit H%2=1):summit H≤11:=by
 have h₁:summit H≤12:=by
  apply Finset.sup_le
  intro x hx
  obtain⟨hx,he⟩:=mem_filter.mp hx
  have h₃:x 3≤1:=by
   rw[←Clipped.tag_eq]
   exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hx).trans ht
  have hd:x.degree≤13:=(le_totalDegree hx).trans hb
  have hn:=cut_ne hx (by omega)
  rcases hs with hs|hs
  swap
  · exact(le_totalDegree hx).trans hs
  have hl:=(Finset.le_sup (f:=Finsupp.weight slope) hx).trans hs
  rw[slope_eq] at hl
  by_contra! hu
  rw[ord_eq] at he
  rw[deg_eq] at hu hl
  have hs:(x 1=0∧x 2=3∧x 3=0)∨(x 1=1∧x 2=1∧x 3=1):=by omega
  apply hn
  unfold cut
  rcases hs with ⟨a,b,c⟩|⟨a,b,c⟩
  · rw[a,b,c]
    change iter 0 _ (pd 2 (pd 2 (pd 2 H)))=0
    rw[h222]
    exact axisNil _
  rw[a,b,c]
  change iter 0 _ (pd 1 (pd 2 (pd 3 H)))=0
  rw[h123]
  exact axisNil _
 omega
section EvenSummit
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem nm7N(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h222:pd 2 (pd 2 (pd 2 H))=0)(h123:pd 1 (pd 2 (pd 3 H))=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤8):
  z^(Aster71.Odd.due4 m j)∣T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 by_cases he:j≤7
 · exact nc2R α β hi ht h222 h123 h j he
 rw[show j=8 by omega,show Aster71.Odd.due4 m 8=min m 10-9 by unfold Aster71.Odd.due4;omega]
 exact nb3D α β hi ht h
theorem nm7O(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h222:pd 2 (pd 2 (pd 2 H))=0)(h123:pd 1 (pd 2 (pd 3 H))=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤8):
  z^(Aster71.Odd.due4 m j)∣T (iter 0 j (pd 1 (pd 1 (pd 2 (pd 2 H))))):=by
 by_cases he:j≤7
 · exact nc2S α β hi ht h222 h123 h j he
 rw[show j=8 by omega,show Aster71.Odd.due4 m 8=min m 10-9 by unfold Aster71.Odd.due4;omega]
 exact nb3E α β hi ht h
end EvenSummit
section QuadContact
theorem nfp1(hu:Raw.index H=6)(hpair:Bevel.topPair H=3)
  (hb:H.totalDegree≤13):pd 2 (pd 2 (pd 2 H))≠0:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (Finsupp.weight DoubleCut.tag)
 have hp:Finsupp.weight DoubleCut.tag x=3:=he.symm.trans hpair
 rw[DoubleCut.tag_eq] at hp
 have hq:ord x≤6:=(Finset.le_sup (f:=ord) hx).trans hu.le
 have hv:=cut_ne hx ((le_totalDegree hx).trans (show H.totalDegree≤16 by omega))
 rw[ord_eq] at hq
 unfold cut at hv
 rw[show x 3=0 by omega,show x 2=3 by omega,show x 1=0 by omega] at hv
 intro hz
 apply hv
 change iter 0 _ (pd 2 (pd 2 (pd 2 H)))=0
 rw[hz]
 exact axisNil _
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem quadBase(hi:Raw.index H≤6)(h:z^m∣T H):
  z^(m-3)∣T (pd 2 (pd 2 (pd 2 H))):=by
 apply cancel_line (m:=m) (w:=3)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^3*T (pd 2 (pd 2 (pd 2 H)))) =
   pd 2 (pd 2 (pd 2 (T H)))-3*z*pd 1 (pd 2 (pd 2 (T H))) +
   3*z^2*pd 1 (pd 1 (pd 2 (T H)))-z^3*pd 1 (pd 1 (pd 1 (T H))):=by
  simp only[jet1,jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,na3c,na3d,na3e,na3f,na3g,na3h,na3b hi,gone (i:=2) (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp),gone (i:=3) (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact dvd_sub (dvd_add (dvd_sub (partial_local 2 (partial_local 2 (partial_local 2 h))) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h))) _)
theorem nw0W(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 7-4)∣T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=4)
 apply strip_unit (small_unit (n:=80) Dp Dp)
 have eq:(80:Form k)*(z^4*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) =
  ((-1)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((5)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((-20)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
  ((30)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
  ((-20)*z^2)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((10)*z^3)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
  z^7*((10)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (40)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (30)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (5)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (-4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
  rw[nb1Z α β hi,na4a α β hi,na7d α β hi,nc7p α β hi,na1P α β hi,na37 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 7)) _))
theorem nw0T(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=160) Dp Dp)
 have eq:(160:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) =
  ((-1)*z^0)*(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-15)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) +
  ((-12)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((12)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((60)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((90)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
  ((-75)*z^2)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-120)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((12)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
  ((120)*z^3)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-75)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
  z^10*((15)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (18)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (4)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[na1S α β hi,na2E α β hi,naN0 α β hi,naW8 α β hi,na38 α β hi,naT9 α β hi,naN2 α β hi,na0E α β hi,naK0 α β hi,naL2 α β hi,naN1 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nw0Z(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 8-5)∣T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=5)
 apply strip_unit (small_unit (n:=80) Dp Dp)
 have eq:(80:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) =
  ((6)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((-3)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-30)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
  ((15)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((30)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
  ((-6)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
  ((-40)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((30)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
  z^8*((10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (30)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (15)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (18)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (3)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (-2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
  rw[naN0 α β hi,naW8 α β hi,naT9 α β hi,naN2 α β hi,na0E α β hi,naK0 α β hi,naL2 α β hi,naN1 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _))
theorem nw02(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=280) Dp Dp)
 have eq:(280:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) =
  ((35)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((4)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
  ((-21)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-126)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
  ((105)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-63)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((105)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
  ((-245)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((210)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
  z^9*((35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (42)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (42)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (7)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (-4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
  rw[naT8 α β hi,na2x α β hi,na2H α β hi,na1M α β hi,na2F α β hi,naW5 α β hi,na2C α β hi,naZ2 α β hi,na2A α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nw0V(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 7-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=280) Dp Dp)
 have eq:(280:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) =
  ((-21)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((-4)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
  ((42)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
  ((-35)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((49)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((105)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-126)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
  z^7*((35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (210)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (35)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (168)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (-21)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (28)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (-35)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (-10)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
  rw[naT8 α β hi,na2x α β hi,na1M α β hi,na2F α β hi,naW5 α β hi,naZ2 α β hi,na2A α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 7)) _))
theorem nw0S(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=112) Dp Dp)
 have eq:(112:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) =
  ((18)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((5)*z^5)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((-14)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-56)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((-50)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((42)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
  ((70)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-154)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((140)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
  z^10*((14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (28)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (14)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (2)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (-1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
  rw[naM9 α β hi,naY9 α β hi,na2G α β hi,na1L α β hi,naT7 α β hi,na7a α β hi,na0D α β hi,naW6 α β hi,naZ1 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nw0Y(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 8-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=224) Dp Dp)
 have eq:(224:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) =
  ((-16)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((-8)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  ((28)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((64)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((-35)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((112)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-140)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
  z^8*((35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (28)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (56)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (112)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (-14)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (16)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (-20)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
  rw[naM9 α β hi,naY9 α β hi,na1L α β hi,naT7 α β hi,na0D α β hi,naW6 α β hi,naZ1 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _))
theorem nw01(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=672) Dp Dp)
 have eq:(672:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) =
  ((-45)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
  ((-41)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) +
  ((72)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))))) +
  ((270)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) +
  ((-126)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
  ((-540)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
  ((420)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
  z^9*((126)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (504)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
  (84)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
  (144)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))) +
  (288)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
  (-36)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
  (36)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
  (-45)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
  (-10)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))):=by
  rw[na31 α β hi,na63 α β hi,na65 α β hi,na3Z α β hi,na69 α β hi,na32 α β hi,na33 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nw0U(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 7-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=6)
 apply strip_unit (small_unit (n:=112) Dp Dp)
 have eq:(112:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) =
  ((14)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
  ((-21)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) +
  ((30)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
  ((-14)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
  z^7*((-154)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
  (-350)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))) +
  (84)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
  (-378)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
  (48)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))) +
  (-224)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
  (-6)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
  (-70)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
  (-9)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))):=by
  rw[na31 α β hi,na3Z α β hi,na32 α β hi,na33 α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 7)) _))
theorem nw0R(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=192) Dp Dp)
 have eq:(192:Form k)*(z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
  ((-12)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
  ((-17)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))))) +
  ((18)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))))) +
  ((100)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))) +
  ((-189)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))) +
  ((-42)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))))) +
  ((144)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))))) +
  z^10*((42)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (144)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))) +
  (72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
  (-9)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
  (8)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
  (-10)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
  (-2)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))):=by
  rw[naZ0 α β hi,na0C α β hi,na30 α β hi,na1K α β hi,na2y α β hi,na67 α β hi,na2z α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem nw0X(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 8-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=96) Dp Dp)
 have eq:(96:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
  ((12)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
  ((-20)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))) +
  ((27)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))) +
  ((-12)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))))) +
  z^8*((-252)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (-462)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (144)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))) +
  (72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (-420)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))) +
  (-216)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
  (-4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
  (-60)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
  (-7)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))):=by
  rw[naZ0 α β hi,na1K α β hi,na2y α β hi,na2z α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _))
theorem nw00(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 have eq:(120:Form k)*(z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) =
  ((15)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))))) +
  ((-27)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))))) +
  ((35)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))))) +
  ((-15)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))))) +
  z^9*((-546)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
  (240)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
  (-840)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
  (180)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))))) +
  (90)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) +
  (-660)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
  (40)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) +
  (-300)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
  (-4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))))) +
  (-75)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
  (-8)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))):=by
  rw[na64 α β hi,nb1J α β hi,nb1L α β hi,nb1M α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _))
theorem nw0Q(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=440) Dp Dp)
 have eq:(440:Form k)*(z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) =
  ((55)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))))) +
  ((-105)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))))) +
  ((132)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))))) +
  ((-55)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))))))) +
  z^10*((-3234)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
  (990)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
  (-4290)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
  (660)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))))) +
  (330)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))))) +
  (-2970)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))))) +
  (132)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))))) +
  (-1210)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))))) +
  (-12)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))))) +
  (-275)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))))) +
  (-27)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))))):=by
  rw[na1J α β hi,na3Y α β hi,nb1K α β hi,nc7n α β hi]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))
theorem quadGuard(hi:Raw.index H≤6)
  (h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(Aster71.Odd.due3 m j)∣T (iter 0 j (pd 2 (pd 2 (pd 2 H)))):=by
 have hbase:=quadBase α β hi h
 have hidx:Raw.index (pd 2 (pd 2 (pd 2 H)))≤0:=
  index_lo 2 (index_lo 2 (index_lo 2 hi))
 unfold Aster71.Odd.due3
 interval_cases j
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (Aster71.Swell.flat_jet_iter hidx hbase 0) (ne6k α β hi h)) (ne6f α β hi h)) (ne6c α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (Aster71.Swell.flat_jet_iter hidx hbase 1) (ne6n α β hi h)) (ne6h α β hi h)) (ne6d α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (Aster71.Swell.flat_jet_iter hidx hbase 2) (nw0W α β hi h)) (ne6j α β hi h)) (ne6e α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nw0T α β hi h) (nw0Z α β hi h)) (ne6m α β hi h)) (ne6g α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (nw02 α β hi h) (nw0V α β hi h)) (ne6i α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (nw0S α β hi h) (nw0Y α β hi h)) (ne6l α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (nw01 α β hi h) (nw0U α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (nw0R α β hi h) (nw0X α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(nw00 α β hi h)
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(nw0Q α β hi h)
   exact(pow_dvd_pow _ (by omega)).trans hv
 · rw[show max (min m 10-3-10) ((min m 10+1-10)/2)=0 by omega,pow_zero]
   exact one_dvd _
end QuadContact
theorem drop22(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (h222:pd 2 (pd 2 (pd 2 H))=0)(h123:pd 1 (pd 2 (pd 3 H))=0)
  (h1113:pd 1 (pd 1 (pd 1 (pd 3 H)))=0)(h1122:pd 1 (pd 1 (pd 2 (pd 2 H)))=0)
  (x:Shape)(hx:ord x=6)(h₃:x 3≤1)(hn:x.degree≤11)(he:x.degree%2=1)
  (hne:cut x H≠0)(i:ι):
  lineX (pin i)^(min (μ i) 10-(10-(15-x.degree)/2))∣tube (pin i) (msg i) (cut x H):=by
 by_cases hs:x.degree≤5
 · exact low10 hp hu ht x hx h₃ hs he i
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn he hs ⊢
 unfold cut at hne ⊢
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hne
   exact False.elim (hne (by change iter 0 _ (pd 2 (pd 2 (pd 2 H)))=0;rw[h222];exact axisNil _))
 · rw[a,b,c] at hne
   exact False.elim (hne (by change iter 0 _ (pd 1 (pd 2 (pd 3 H)))=0;rw[h123];exact axisNil _))
 · rw[a,b,c] at hne
   exact False.elim (hne (by change iter 0 _ (pd 1 (pd 1 (pd 2 (pd 2 H))))=0;rw[h1122];exact axisNil _))
 · rw[a,b,c] at hne
   exact False.elim (hne (by change iter 0 _ (pd 1 (pd 1 (pd 1 (pd 3 H))))=0;rw[h1113];exact axisNil _))
 · rw[a,b,c] at hn he hs ⊢
   have hv:x 0=2∨x 0=4∨x 0=6:=by omega
   rcases hv with hv|hv|hv<;>rw[hv]
   · exact nu4S _ _ hu.le hz h222 h123 h1113 h1122 hh
   · exact nu4O _ _ hu.le hz h222 h123 h1113 h1122 hh
   · exact nu4M _ _ hu.le hz h222 h123 h1113 h1122 hh
 · rw[a,b,c] at hn he hs ⊢
   have hv:x 0=1∨x 0=3∨x 0=5:=by omega
   rcases hv with hv|hv|hv<;>rw[hv]
   · exact nu4T _ _ hu.le hz h222 h123 h1113 h1122 hh
   · exact nu4P _ _ hu.le hz h222 h123 h1113 h1122 hh
   · exact nu4N _ _ hu.le hz h222 h123 h1113 h1122 hh
theorem nfi5(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hd:131071≤d)
  (h222:pd 2 (pd 2 (pd 2 H))=0)(h123:pd 1 (pd 2 (pd 3 H))=0)
  (h1113:pd 1 (pd 1 (pd 1 (pd 3 H)))=0)(h1122:pd 1 (pd 1 (pd 2 (pd 2 H)))=0)
  (v:Shape)(hq:ord v=6)(hv:v∈H.support)(hl:v.degree≤11)(hpv:v.degree%2=1)
  (hmax:∀y∈H.support,ord y=6→y.degree≤v.degree):
  1831158≤(∑i,(10-μ i))+altitude d H:=by
 have hn:=cut_ne hv (by omega)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq hmax hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(15-v.degree)/2
 let val:=fun i=>min (μ i) 10-(10-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop22 hp hu ht h222 h123 h1113 h1122 v hq ht' hl hpv hn i)) y)
 have hv:R*262144≤(∑i,(10-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 interval_cases v.degree<;>omega
end LineEight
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
variable{F G:Form k}
open Contact.Triple.LineEight
theorem Trace.oddSamples(τ:Trace ρ fam D S):
  Odd.Samples (grid ρ) (word ρ fam) (131071+D.natDegree) 178295:=by
 refine⟨IRSProfile.card_index,?_,?_⟩
 · intro U V hv
   obtain⟨z,hz,y,hy,hzy⟩:=fam.pair
   have hex:∃a∈fam.labels,U+V*((fam.g a).map ρ)≠0:=by
    by_contra! he
    have hp:=add_left_cancel ((he z hz).trans (he y hy).symm)
    exact fam.distinct hz hy hzy (Polynomial.map_injective ρ ρ.injective (mul_left_cancel₀ hv hp))
   obtain⟨a,ha,hne⟩:=hex
   obtain⟨J,hJ,hits⟩:=chosen ρ fam ha
   exact⟨_,J,(Polynomial.natDegree_map_le ..).trans (τ.fits _ ha),hJ,hits,hne⟩
 intro P m hn hd
 exact roots_bound (J:=univ) (μ:=m) (grid_inj ρ) hn (fun i _=>hd i)
private theorem widen3{n l p q a b:ℕ}
  (h:1831158≤n+(l+p)+22*((131071+b)-(131071+a))):
  1831158≤n+(l+max p (13081+q))+22*(b-a):=by
 rw[Nat.add_sub_add_left] at h
 omega
private theorem widen4{n l p q a b:ℕ}
  (h:1818077≤n+(l+q)+22*((131071+b)-(131071+a))):
  1831158≤n+(l+max p (13081+q))+22*(b-a):=by
 rw[Nat.add_sub_add_left] at h
 omega
private theorem widenSmall{n l p q a b:ℕ}
  (h:1831158≤n+l):
  1831158≤n+(l+max p (13081+q))+22*(b-a):=by omega
theorem Trace.quadNineteen(τ:Trace ρ fam D S)(hu:Raw.index H=6)
  (hpair:Bevel.topPair H=3)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hD:D.natDegree≤952):
  let level22:ℕ:=altitude (131071+D.natDegree) H
  2915867≤(∑i,(10-μ i))+(level22+(632*level22+999)/1000)+22*(952-D.natDegree):=by
 intro level22
 have hx:ord (axis22 0 3 0)=6:=by rw[axisOrd]<;>decide
 have hl:(axis22 0 3 0).degree=3:=by rw[axisDegree]<;>decide
 have hn:cut (axis22 0 3 0) H≠0:=by
  rw[axisCut]
  exact nfp1 hu hpair hb
 have hmax (y:Shape) (hy:y∈H.support) (_:ord y=6):
   y.degree≤10+(axis22 0 3 0).degree:=by
  rw[hl]
  exact(le_totalDegree hy).trans hb
 obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
 rw[hl] at hm
 have hv (i:I) (j:ℕ) (hj:j≤10):
   lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut (axis22 0 3 0) H)):=by
  rw[axisCut]
  exact quadGuard _ _ hu.le (hp i).divides j hj
 have hh:=Odd.barrier τ.oddSamples (by omega) Odd.rate3Paid hn' hr Odd.cover3
  (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
 change 233203302400+163200*((131071+D.natDegree)*(10+3))≤221716508800 +
  163200*(altitude (131071+D.natDegree) H)+100000*∑i,(10-μ i) at hh
 dsimp[level22]
 omega
private theorem evenAffine{p n h t:ℕ}(hl:5≤t)(hu:t≤11)(ho:t%2=1)
  (hr:(10-(10-(15-t)/2))*178295+(10-(10-(15-t)/2)-1)*83849+
   t*(131071+h)≤p+n):
  1886300≤p+(n+(632*(n-1558000)+999)/1000)+22*(952-h):=by
 have hf:1886300≤p+n+22*(952-h):=by interval_cases t<;>omega
 exact hf.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right ..) _) _)
private theorem evenFlat{p n h t:ℕ}(hu:t≤6)(ho:t%2=0)
  (hr:(16-t)/2*262144+t*(131071+h)≤p+n):
  1886300≤p+(n+(632*(n-1558000)+999)/1000)+22*(952-h):=by
 have hf:1886300≤p+n+22*(952-h):=by interval_cases t<;>omega
 exact hf.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right ..) _) _)
theorem Trace.evenBoost(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=0)(hD:D.natDegree≤952):
  let level17:ℕ:=altitude (131071+D.natDegree) H
  1886300≤(∑i,(10-μ i))+(level17+(632*(level17-1558000)+999)/1000) +
   22*(952-D.natDegree):=by
 intro level17
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1886300≤(∑i,(10-μ i))+(level17+(632*(level17-1558000)+999)/1000) +
    22*(952-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.evenCollect3 τ.oddSamples (by omega) hn' hr
   (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  rw[show 22*(132023-(131071+D.natDegree))=22*(952-D.natDegree) by omega] at hc
  exact hc
 have via4 (x:Shape) (hx:ord x=6) (hl:x.degree=4) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤8+x.degree)
   (hv:∀i j,j≤8→lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1886300≤(∑i,(10-μ i))+(level17+(632*(level17-1558000)+999)/1000) +
    22*(952-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.evenCollect4 τ.oddSamples (by omega) hn' hr
   (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  rw[show 22*(132023-(131071+D.natDegree))=22*(952-D.natDegree) by omega] at hc
  exact hc
 by_cases h222:(pd 2 (pd 2 (pd 2 H)))=0
 swap
 · refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h222
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact nbm7 _ _ hu.le hz (hp i).divides j hj
 by_cases h123:(pd 1 (pd 2 (pd 3 H)))=0
 swap
 · refine via3 (axis22 1 1 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h123
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact nc2T _ _ hu.le hz (hp i).divides j hj
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho
 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hl:v.degree≤12:=by omega
 have hh₀:summit H≤12:=by rw[hs₁];exact hl
 by_cases h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0
 swap
 · refine via4 (axis22 3 0 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1113
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact nm7N _ _ hu.le hz h222 h123 (hp i).divides j hj
 by_cases h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0
 swap
 · refine via4 (axis22 2 2 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1122
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact nm7O _ _ hu.le hz h222 h123 (hp i).divides j hj
 have h₃:v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 by_cases hex:∃w∈H.support,ord w=6∧w.degree=v.degree∧0<w 0
 · obtain⟨w,hw,hwq,hwdeg,hw₀⟩:=hex
   have hn:=cut_ne hw (by omega)
   have hw₃:w 3≤1:=by
    rw[←Clipped.tag_eq]
    exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hw).trans ht
   let x:=w-Finsupp.single (0:Fin 4) 1
   have hx:x 0+1=w 0∧x 1=w 1∧x 2=w 2∧x 3=w 3:=by
    simp[x,Finsupp.single_apply];omega
   have hd':x.degree+1=w.degree:=by rw[deg_eq,deg_eq];omega
   have hi:ord x=6:=by rw[ord_eq] at hwq ⊢;omega
   have hdiff:pd 0 (cut x H)=cut w H:=by
    unfold cut
    rw[←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
   have hn':cut x H≠0:=fun hz=>hn (by rw[←hdiff,hz,map_zero])
   have hs:=cut_affine hi (fun y hy he=>(hm y hy he).trans (by omega)) hu
   have hlo:5≤x.degree:=by
    by_contra! hhx
    have hodd:x.degree%2=1:=by omega
    rw[deg_eq] at hhx hodd
    rw[ord_eq] at hi
    have hvx:(x 1=0∧x 2=3∧x 3=0)∨(x 1=1∧x 2=1∧x 3=1):=by omega
    apply hn'
    unfold cut
    rcases hvx with ⟨a,b,c⟩|⟨a,b,c⟩
    · rw[a,b,c]
      change iter 0 _ (pd 2 (pd 2 (pd 2 H)))=0
      rw[h222]
      exact axisNil _
    rw[a,b,c]
    change iter 0 _ (pd 1 (pd 2 (pd 3 H)))=0
    rw[h123]
    exact axisNil _
   have drop:=drop22 hp hu ht h222 h123 h1113 h1122 x hi (by omega) (by omega) (by omega) hn'
   have hr:=τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(15-x.degree)/2) 1
    (by omega) drop (fun i j _=>beyond hs (drop i) j)
   exact evenAffine (t:=x.degree) hlo (by omega) (by omega) hr
 have hpure:∀y∈H.support,ord y=6→v.degree≤y.degree→y 0=0:=by
  intro y hy he hy'
  by_contra hne
  exact hex ⟨y,hy,he,le_antisymm (hm y hy he) hy',Nat.pos_of_ne_zero hne⟩
 have hv0:=hpure v hv hq le_rfl
 have hsmall:v.degree≤6:=by rw[deg_eq];rw[ord_eq] at hq;omega
 have hr:=even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
  (131071+D.natDegree) ((16-v.degree)/2) (by omega) (pure_drop hp hu ht v hq h₃ hsmall ho hv0 hpure)
 exact evenFlat hsmall ho hr
theorem Trace.oddSixteen(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hpair:Bevel.topPair H=3)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=1)(hD:D.natDegree≤952):
  let nag0:ℕ:=altitude (131071+D.natDegree) H
  1804888≤(∑i,(10-μ i))+(nag0+(nag0-1787000+1)/2) +
   22*(952-D.natDegree):=by
 intro nag0
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1804888≤(∑i,(10-μ i))+(nag0+(nag0-1787000+1)/2) +
    22*(952-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.viaOdd3 (H:=952) (h:=D.natDegree) τ.oddSamples Dp hD
   hn' hr (μ:=μ)
   (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact hc
 have h222:=nfp1 hu hpair hb
 refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
 · rw[axisCut]
   exact h222
 · intro y hy he
   rw[axisDegree]
   exact(le_totalDegree hy).trans hb
 intro i j hj
 rw[axisCut]
 exact nbm7 _ _ hu.le hz (hp i).divides j hj
theorem Trace.oddFifteen(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=1)(hs:topSlope H≤16∨H.totalDegree≤12)(hD:D.natDegree≤952):
  let level15:ℕ:=altitude (131071+D.natDegree) H
  1803933≤(∑i,(10-μ i))+(level15+(level15-1782000+2)/3) +
   22*(952-D.natDegree):=by
 intro level15
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1803933≤(∑i,(10-μ i))+(level15+(level15-1782000+2)/3) +
    22*(952-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.viaOdd3 (H:=952) (h:=D.natDegree) τ.oddSamples Dp hD
   hn' hr (μ:=μ)
   (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact Odd.nqz4 (n:=level15) (w:=952-D.natDegree) hc
 have via4 (x:Shape) (hx:ord x=6) (hl:x.degree=4) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤7+x.degree)
   (hv:∀i j,j≤7→lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1803933≤(∑i,(10-μ i))+(level15+(level15-1782000+2)/3) +
    22*(952-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.viaOdd4 (H:=952) (h:=D.natDegree) τ.oddSamples Dp hD
   hn' hr (μ:=μ)
   (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact hc
 by_cases h222:(pd 2 (pd 2 (pd 2 H)))=0
 swap
 · refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h222
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact nbm7 _ _ hu.le hz (hp i).divides j hj
 by_cases h123:(pd 1 (pd 2 (pd 3 H)))=0
 swap
 · refine via3 (axis22 1 1 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h123
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact nc2T _ _ hu.le hz (hp i).divides j hj
 have hh₀:=nfp2 hu ht hs hb h222 h123 ho
 by_cases h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0
 swap
 · refine via4 (axis22 3 0 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1113
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact nc2R _ _ hu.le hz h222 h123 (hp i).divides j hj
 by_cases h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0
 swap
 · refine via4 (axis22 2 2 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1122
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact nc2S _ _ hu.le hz h222 h123 (hp i).divides j hj
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho
 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hc:=nfi5 (d:=131071+D.natDegree) (grid_inj ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
  h222 h123 h1113 h1122 v hq hv (by omega) ho hm
 change 1831158≤(∑i,(10-μ i))+level15 at hc
 omega
theorem Trace.oddTwentyTwo(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=1)(hs:topSlope H≤16∨H.totalDegree≤12)(hD:D.natDegree≤952):
  let level22:ℕ:=altitude (131071+D.natDegree) H
  let delta22:ℕ:=level22-13*(131071+952)
  1831158≤(∑i,(10-μ i))+(level22+max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
   22*(952-D.natDegree):=by
 intro level22 delta22
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1831158≤(∑i,(10-μ i))+(level22+max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
    22*(952-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.collect3 τ.oddSamples (by omega) hn' hr
   (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact widen3 (b:=952) (a:=D.natDegree) (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
 have via4 (x:Shape) (hx:ord x=6) (hl:x.degree=4) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤7+x.degree)
   (hv:∀i j,j≤7→lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1831158≤(∑i,(10-μ i))+(level22+max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
    22*(952-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.collect4 τ.oddSamples (by omega) hn' hr
   (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact widen4 (b:=952) (a:=D.natDegree) (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
 by_cases h222:(pd 2 (pd 2 (pd 2 H)))=0
 swap
 · refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h222
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact nbm7 _ _ hu.le hz (hp i).divides j hj
 by_cases h123:(pd 1 (pd 2 (pd 3 H)))=0
 swap
 · refine via3 (axis22 1 1 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h123
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact nc2T _ _ hu.le hz (hp i).divides j hj
 have hh₀:=nfp2 hu ht hs hb h222 h123 ho
 by_cases h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0
 swap
 · refine via4 (axis22 3 0 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1113
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact nc2R _ _ hu.le hz h222 h123 (hp i).divides j hj
 by_cases h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0
 swap
 · refine via4 (axis22 2 2 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1122
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact nc2S _ _ hu.le hz h222 h123 (hp i).divides j hj
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho
 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hc:=nfi5 (d:=131071+D.natDegree) (grid_inj ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
  h222 h123 h1113 h1122 v hq hv (by omega) ho hm
 exact widenSmall (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
end Aster71.Swell
end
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
theorem short_crest(hu:Raw.index H≤6)(hd:H.totalDegree≤7):
  (crest H).totalDegree≤4∧Raw.index (crest H)≤0:=by
 have hd' (i j q:Coord):(pd i (pd j (pd q H))).totalDegree≤4:=
  degree_step i (degree_step j (degree_step q hd))
 have hb (i j q:Coord) (hv:i.val+j.val+q.val=6):
   pd i (pd j (pd q H))∈box k 4 0 0:=by
  have ht:=index_lo i (index_lo j (index_lo q hu))
  exact full_box.mpr ⟨hd' _ _ _,by omega⟩
 apply full_box.mp
 unfold crest
 have step (i j q:Coord) (hv:i.val+j.val+q.val=6) (t:ℕ):
   (t:Form k)* pd i (pd j (pd q H))∈box k 4 0 0:=by
  induction t with
  | zero=>rw[Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
  | succ t ih=>rw[Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q hv)
 exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
  (by simpa only[Nat.cast_ofNat] using step 2 2 2 Dp 8)
  (by simpa only[Nat.cast_ofNat] using step 1 2 3 Dp 72))
  (by simpa only[Nat.cast_ofNat] using step 0 3 3 Dp 108))
end LineEight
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
variable{F G:Form k}
open Contact.Triple.LineEight
theorem beyondFour{α β:k}(hr:Raw.index F≤0)(hb:F.totalDegree≤4)
  (hx:lineX α^m∣tube α β F)(j:ℕ):
  lineX α^(m-4)∣tube α β (iter 0 j F):=by
 by_cases hj:j≤4
 · exact(pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter hr hx j)
 have hn:iter 0 j F=0:=by
  by_contra hh
  obtain⟨x,hx⟩:=support_nonempty.mpr hh
  have hd:=(le_totalDegree (step_mem 0 j hx)).trans hb
  change (x+Finsupp.single (0:Fin 4) j).degree≤4 at hd
  rw[map_add Finsupp.degree] at hd
  simp only[Finsupp.degree_single] at hd
  omega
 rw[hn,map_zero]
 exact dvd_zero _
theorem Trace.quadSevenReserve(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H=2)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (M:ℕ)(hm:7≤M)(hu':M≤8)(hb:H.totalDegree≤7)(hd₀:600<D.natDegree):
  (if M=7 then 1322517 else 1500812) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 by_cases hz:crest H=0
 case neg=>
  obtain⟨hd,hw⟩:=short_crest hu.le hb
  have qb:QBase H (crest H) 3:=
   ⟨full_box.mpr ⟨hd.trans Dp,hw⟩,fun _ _ hP hn=>crest_height hP hn⟩
  have drop (i:I):lineX (grid ρ i)^(min (μ i) M-2) ∣
    tube (grid ρ i) (word ρ fam i) (crest H):=
   (pow_dvd_pow _ (show min (μ i) M-2≤ min (μ i) 8-2 by omega)).trans
    (crest_drop hu.le (hp i).divides)
  have hr:=τ.collectWide (μ:=μ) g hh hu qb hz M 2 4 (by omega) drop
   (fun i j _=>beyondFour hw hd (drop i) j)
  split<;>omega
 let F:=pd 3 (pd 3 H)
 have hl:F.totalDegree≤M-2:=(degree_step 3 (degree_step 3 hb)).trans (by omega)
 have hn:F≠0:=twice_ne ht
 have hw:Raw.index F≤0:=index_lo 3 (index_lo 3 hu.le)
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (regular_section hh.toRich table.toSetup
   (full_box.mpr ⟨hl.trans (by omega:M-2≤251),hw.trans (by decide:0≤109)⟩)
   hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz',hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz'
 have hdeg:=read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
 let v:=fun i=>if i∈J then μ i-2 else min (μ i-(M-2)) 2
 have hroot (i:I):localX (grid ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>
   apply read_order (hs i hi)
   simpa only[Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
  have hdiv:lineX (grid ρ i)^min (μ i-(M-2)) 2∣F:=by
   by_cases h9:M≤μ i
   · rw[min_eq_right (by omega:2≤μ i-(M-2))]
     interval_cases M
     · exact crest_twice7 (hp i).divides h9 hu.le hz hl
     exact crest_twice8 (hp i).divides h9 hu.le hz hl
   by_cases h8:M-1≤μ i
   · rw[show min (μ i-(M-2)) 2=1 by omega,pow_one]
     exact crest_flat (hp i).divides (by omega:M-2≤μ i) (by omega) (by omega) hu.le hz hl
   rw[show min (μ i-(M-2)) 2=0 by omega,pow_zero]
   exact one_dvd _
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right _ _
 have hr:=(roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _=>hroot i)).trans hdeg
 have hsum:2*262144+(M-4)*178295≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hu':(∑_:I,(2:ℕ))=2*262144:=by simp[IRSProfile.card_index]
  have hj:(∑i:I,if i∈J then M-4 else (0:ℕ))=(M-4)*178295:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[←hu',←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have he:altitude (131071+D.natDegree) F+2*(131071+D.natDegree) ≤
   altitude (131071+D.natDegree) H:=twice_height hn _
 split<;>omega
end Aster71.Swell
end
end
