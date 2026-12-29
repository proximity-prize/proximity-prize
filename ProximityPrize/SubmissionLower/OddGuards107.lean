import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.PDeriv
import ProximityPrize.SubmissionLower.LowRows107
import ProximityPrize.SubmissionLower.HaltTwelveCore
import ProximityPrize.SubmissionLower.WideRows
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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem lineEight_flip10 (F : Form k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
theorem lineEight_flip20 (F : Form k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
theorem lineEight_flip21 (F : Form k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
theorem lineEight_flip30 (F : Form k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
theorem lineEight_flip31 (F : Form k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
theorem lineEight_flip32 (F : Form k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
private theorem die1111111 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) (by decide))
private theorem die111112 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) (by decide))
private theorem die11122 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) (by decide))
private theorem die1222 (hi : Raw.index H≤6) : (pd 1 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die2222 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die11113 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) (by decide))
private theorem die1123 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 2 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) (by decide))
theorem lineEight_die223 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) (by decide))
private theorem advExpand1122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 1 (pd 2 (pd 2 (T H))))) =
    (-48) * z^5 * T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
    (4) * z^6 * T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (12) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (-4) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) := by
  rw [sharedJet122 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,lineEight_flip10,lineEight_flip20,lineEight_flip21,lineEight_flip30,lineEight_flip31,lineEight_flip32,die1111111 hi,die111112 hi,die11122 hi,die1222 hi,die2222 hi,die11113 hi,die1123 hi,lineEight_die223 hi,ht]
  all_goals ring1

private theorem advExpand01112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) =
    (-8) * z^4 * T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
    (-36) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) +
    (12) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
    (-36) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
    (12) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
    (-6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
    (-6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
  rw [sharedJet1112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,lineEight_flip10,lineEight_flip20,lineEight_flip21,lineEight_flip30,lineEight_flip31,lineEight_flip32,die1111111 hi,die111112 hi,die11122 hi,die1222 hi,die2222 hi,die11113 hi,die1123 hi,lineEight_die223 hi,ht]
  all_goals ring1

private theorem advExpand001112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) =
    (12) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
    (-8) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
    (-72) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) +
    (24) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
    (-6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (-36) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
    (12) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (12) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
    (-12) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
    (-6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (2) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) := by
  rw [advExpand01112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,lineEight_flip10,lineEight_flip20,lineEight_flip21,lineEight_flip30,lineEight_flip31,lineEight_flip32,die1111111 hi,die111112 hi,die11122 hi,die1222 hi,die2222 hi,die11113 hi,die1123 hi,lineEight_die223 hi,ht]
  all_goals ring1

private theorem advExpand0001112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))))) =
    (36) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
    (-6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (-8) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) +
    (-108) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) +
    (36) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
    (18) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
    (-18) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (-36) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
    (12) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
    (18) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
    (-18) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
    (3) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
    (-6) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (3) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) := by
  rw [advExpand001112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,lineEight_flip10,lineEight_flip20,lineEight_flip21,lineEight_flip30,lineEight_flip31,lineEight_flip32,die1111111 hi,die111112 hi,die11122 hi,die1222 hi,die2222 hi,die11113 hi,die1123 hi,lineEight_die223 hi,ht]
  all_goals ring1

private theorem advExpand00000000000 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))))) =
    (462) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (462) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (330) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (165) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (55) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
    (11) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))) := by
  rw [advExpand0000000000 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,lineEight_flip10,lineEight_flip20,lineEight_flip21,lineEight_flip30,lineEight_flip31,lineEight_flip32,die1111111 hi,die111112 hi,die11122 hi,die1222 hi,die2222 hi,die11113 hi,die1123 hi,lineEight_die223 hi,ht]
  all_goals ring1

theorem lineEight_maxPower {rowX rowY : Form k} {a b : ℕ} (h : rowX^a ∣ rowY) (h' : rowX^b ∣ rowY) :
    rowX^(max a b) ∣ rowY := by
  rcases le_total a b with h₀|h₀
  · rwa [max_eq_right h₀]
  rwa [max_eq_left h₀]

theorem plus10_0123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=144) (by decide) (by decide))
  have eq : (144:Form k) * (z^4 * T (pd 0 (pd 1 (pd 2 (pd 3 H))))) =
    ((-4)*z^0) * (pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
    ((-4)*z^0) * (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((-3)*z^2) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((-6)*z^0) * (pd 1 (pd 1 (pd 2 (pd 2 (T H))))) +
    ((12)*z^1) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((12)*z^1) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    ((4)*z^3) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((-12)*z^0) * (pd 0 (pd 1 (pd 2 (pd 3 (T H))))) +
    ((24)*z^1) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    ((-24)*z^2) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
    z^10 * ((1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet0222 α β hi ht,sharedJet1113 α β hi,sharedJet1111 α β hi,advExpand1122 α β hi ht,sharedJet0113 α β hi,sharedJet1112 α β hi ht,sharedJet0111 α β hi,sharedJet0123 α β hi ht,sharedJet0122 α β hi ht,sharedJet0112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))

theorem guard123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤10) :
    z^(Aster71.Odd.due3 m j) ∣ T (iter 0 j (pd 1 (pd 2 (pd 3 H)))) := by
  unfold Aster71.Odd.due3
  interval_cases j
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (plus10_123 α β hi ht h) (plus5_123 α β hi ht h)) (plus3_123 α β hi ht h)) (plus1_123 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (plus10_0123 α β hi ht h) (plus6_0123 α β hi ht h)) (plus4_0123 α β hi ht h)) (plus2_0123 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.low10_00123 α β hi ht h) (force7_00123 α β hi ht h)) (plus5_00123 α β hi ht h)) (plus3_00123 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (force10_000123 α β hi ht h) (force8_000123 α β hi ht h)) (plus6_000123 α β hi ht h)) (plus4_000123 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (force9_0000123 α β hi ht h) (force7_0000123 α β hi ht h)) (plus5_0000123 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (force10_00000123 α β hi ht h) (force8_00000123 α β hi ht h)) (plus6_00000123 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (force9_000000123 α β hi ht h) (force7_000000123 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (force10_0000000123 α β hi ht h) (force8_0000000123 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (force9_00000000123 α β hi ht h)
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (force10_000000000123 α β hi ht h)
    exact (pow_dvd_pow _ (by omega)).trans hv
  · rw [show max (min m 10-3-10) ((min m 10+1-10)/2) = 0 by omega,pow_zero]
    exact one_dvd _

theorem guard222 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤10) :
    z^(Aster71.Odd.due3 m j) ∣ T (iter 0 j (pd 2 (pd 2 (pd 2 H)))) := by
  unfold Aster71.Odd.due3
  interval_cases j
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (plus10_222 α β hi ht h) (plus5_222 α β hi h)) (plus3_222 α β hi h)) (plus1_222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (plus10_0222 α β hi ht h) (plus6_0222 α β hi h)) (plus4_0222 α β hi h)) (plus2_0222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.low10_00222 α β hi ht h) (force7_00222 α β hi ht h)) (plus5_00222 α β hi h)) (plus3_00222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (force10_000222 α β hi ht h) (force8_000222 α β hi ht h)) (plus6_000222 α β hi h)) (plus4_000222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (force9_0000222 α β hi ht h) (force7_0000222 α β hi ht h)) (plus5_0000222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (force10_00000222 α β hi ht h) (force8_00000222 α β hi ht h)) (plus6_00000222 α β hi h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (force9_000000222 α β hi ht h) (force7_000000222 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (force10_0000000222 α β hi ht h) (force8_0000000222 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (force9_00000000222 α β hi ht h)
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (force10_000000000222 α β hi ht h)
    exact (pow_dvd_pow _ (by omega)).trans hv
  · rw [show max (min m 10-3-10) ((min m 10+1-10)/2) = 0 by omega,pow_zero]
    exact one_dvd _

theorem plus10_1113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^4 * T (pd 1 (pd 1 (pd 1 (pd 3 H))))) =
    ((12)*z^0) * (pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
    ((-4)*z^0) * (pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
    ((8)*z^0) * (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((3)*z^2) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((-4)*z^3) * (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
    ((6)*z^0) * (pd 1 (pd 1 (pd 2 (pd 2 (T H))))) +
    ((-12)*z^1) * (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
    ((-12)*z^1) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((-16)*z^1) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    ((4)*z^3) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((12)*z^1) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    ((4)*z^4) * (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
    z^10 * ((-1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet0033 α β hi,sharedJet0222 α β hi ht,sharedJet1113 α β hi,sharedJet1111 α β hi,sharedJet0003 α β hi,advExpand1122 α β hi ht,sharedJet0023 α β hi ht,sharedJet0113 α β hi,sharedJet1112 α β hi ht,sharedJet0111 α β hi,sharedJet0122 α β hi ht,sharedJet0002 α β hi ht]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))

theorem plus10_0001113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=840) (by decide) (by decide))
  have eq : (840:Form k) * (z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) =
    ((-112)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((1)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
    ((-84)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
    ((-21)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((147)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    ((378)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    ((140)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) +
    ((175)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((-35)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((-210)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    ((-350)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((210)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
    ((-105)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))))) +
    ((-630)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))) +
    ((-140)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))))) +
    ((630)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))) +
    z^10 * ((-14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (7)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) := by
    rw [sharedJet0000003 α β hi,sharedJet0000000 α β hi,sharedJet0000023 α β hi ht,sharedJet0011111 α β hi,sharedJet0000022 α β hi ht,sharedJet0000013 α β hi,sharedJet0000002 α β hi ht,sharedJet0001111 α β hi,sharedJet0000001 α β hi,sharedJet0000113 α β hi,sharedJet0000111 α β hi,sharedJet0000011 α β hi,sharedJet0000122 α β hi ht,sharedJet0000012 α β hi ht,advExpand0001112 α β hi ht,sharedJet0000112 α β hi ht]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))

theorem guard1113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤7) :
    z^(Aster71.Odd.due4 m j) ∣ T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 3 H))))) := by
  unfold Aster71.Odd.due4
  interval_cases j
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (plus10_1113 α β hi ht h222 h123 h) (plus6_1113 α β hi ht h222 h123 h)) (plus4_1113 α β hi ht h222 h123 h)) (plus2_1113 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.low10_01113 α β hi ht h) (force7_01113 α β hi ht h)) (plus5_01113 α β hi ht h222 h123 h)) (plus3_01113 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (force10_001113 α β hi ht h) (force8_001113 α β hi ht h)) (plus6_001113 α β hi ht h222 h123 h)) (plus4_001113 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (plus10_0001113 α β hi ht h222 h123 h) (force7_0001113 α β hi ht h)) (plus5_0001113 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (force10_00001113 α β hi ht h) (force8_00001113 α β hi ht h)) (plus6_00001113 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (force9_000001113 α β hi ht h) (force7_000001113 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (force10_0000001113 α β hi ht h) (force8_0000001113 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (force9_00000001113 α β hi ht h)
    exact (pow_dvd_pow _ (by omega)).trans hv

theorem plus10_1122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^4 * T (pd 1 (pd 1 (pd 2 (pd 2 H))))) =
    ((6)*z^0) * (pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
    ((-8)*z^0) * (pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
    ((4)*z^0) * (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((9)*z^2) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((12)*z^0) * (pd 1 (pd 1 (pd 2 (pd 2 (T H))))) +
    ((-24)*z^1) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    ((-12)*z^2) * (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
    ((-4)*z^3) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((12)*z^1) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    ((6)*z^4) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    z^10 * ((-1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet0033 α β hi,sharedJet0222 α β hi ht,sharedJet1113 α β hi,sharedJet1111 α β hi,advExpand1122 α β hi ht,sharedJet1112 α β hi ht,sharedJet0013 α β hi,sharedJet0111 α β hi,sharedJet0122 α β hi ht,sharedJet0011 α β hi]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))

theorem guard1122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤7) :
    z^(Aster71.Odd.due4 m j) ∣ T (iter 0 j (pd 1 (pd 1 (pd 2 (pd 2 H))))) := by
  unfold Aster71.Odd.due4
  interval_cases j
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (plus10_1122 α β hi ht h222 h123 h) (plus6_1122 α β hi ht h222 h123 h)) (plus4_1122 α β hi ht h222 h123 h)) (plus2_1122 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.low10_01122 α β hi ht h) (force7_01122 α β hi ht h)) (plus5_01122 α β hi ht h222 h123 h)) (plus3_01122 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (force10_001122 α β hi ht h) (force8_001122 α β hi ht h)) (plus6_001122 α β hi ht h222 h123 h)) (plus4_001122 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (plus10_0001122 α β hi ht h222 h123 h) (force7_0001122 α β hi ht h)) (plus5_0001122 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (force10_00001122 α β hi ht h) (force8_00001122 α β hi ht h)) (plus6_00001122 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (force9_000001122 α β hi ht h) (force7_000001122 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (lineEight_maxPower (force10_0000001122 α β hi ht h) (force8_0000001122 α β hi ht h))
    exact (pow_dvd_pow _ (by omega)).trans hv
  · have hv := (force9_00000001122 α β hi ht h)
    exact (pow_dvd_pow _ (by omega)).trans hv

theorem plus10_00000011112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1848) (by decide) (by decide))
  have eq : (1848:Form k) * (z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) =
    ((11)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))))) +
    ((16)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))))) +
    ((-77)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))))) +
    ((88)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))))) +
    ((-33)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))))) +
    z^10 * ((-198)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (198)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (-264)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (44)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) +
    (44)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))))) +
    (-154)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
    (-44)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
    (-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) := by
    rw [sharedJet00000000003 α β hi,advExpand00000000000 α β hi ht,sharedJet00000000001 α β hi,sharedJet00000000011 α β hi,sharedJet00000000111 α β hi]
    try simp only [h222,h123,h1113,h1122,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))

theorem plus10_00000111111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=462) (by decide) (by decide))
  have eq : (462:Form k) * (z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) =
    ((-11)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))))) +
    ((6)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))))) +
    z^10 * ((330)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (330)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (165)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
    (44)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
    (5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) := by
    rw [sharedJet00000000003 α β hi,advExpand00000000000 α β hi ht]
    try simp only [h222,h123,h1113,h1122,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))

end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
