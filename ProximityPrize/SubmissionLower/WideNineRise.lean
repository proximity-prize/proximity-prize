import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.FibreGrants
import ProximityPrize.SubmissionLower.WideEleven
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
namespace QuadCut
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α


theorem wideNineRiseDrop0x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=420) (by decide) (by decide))
  have eq : (420:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) =
    ((-3)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((4)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) +
    ((24)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))))) +
    ((-15)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) + z^9 * ((-10)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (-60)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (-144)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (-168)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (18)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (96)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop1x0 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
  have eq : (1008:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) =
    ((3360)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    ((60)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((-17)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) +
    ((-264)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))))) +
    ((252)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
    ((-168)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
    ((42)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))))) + z^9 * ((95)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (555)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (1284)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (1428)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (672)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-192)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (-1008)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (-1680)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop2x0 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=2016) (by decide) (by decide))
  have eq : (2016:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) =
    ((-1680)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    ((1008)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((-90)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((4)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) +
    ((216)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))))) +
    ((81)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))))) +
    ((-72)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
    ((-168)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))))) +
    ((84)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))))) + z^9 * ((-55)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (-300)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (-648)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (-672)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-294)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (144)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (672)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (1008)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
    (18)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
    (144)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))) +
    (-48)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000002 α β hi,expand000000011 α β hi,expand000000012 α β hi,expand000000112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop3x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=144) (by decide) (by decide))
  have eq : (144:Form k) * (z^7 * T ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) =
    ((9)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((2)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) +
    ((-18)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))))) +
    ((12)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))))) + z^9 * ((-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (-30)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (-72)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (-84)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-42)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
    (-144)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000002 α β hi,expand000000022 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop4x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) =
    ((-8)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((3)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) + z^8 * ((5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (32)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (84)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (112)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) := by
    rw [expand00000003 α β hi,expand00000000 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop4x1 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=84) (by decide) (by decide))
  have eq : (84:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) =
    ((-9)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((4)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) + z^8 * ((5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (36)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (108)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (168)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (126)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000000 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop5x0 (hi : Raw.index H≤6) (hz4 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=2520) (by decide) (by decide))
  have eq : (2520:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) =
    ((238)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    ((176)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((-252)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
    ((-264)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((630)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
    ((-420)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((105)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) + z^8 * ((25)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (28)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (-252)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (-700)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-595)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-192)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-840)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
    (-1008)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) := by
    rw [expand00000003 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop5x1 (hi : Raw.index H≤6) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) =
    ((1)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop6x0 (hi : Raw.index H≤6) (hz4 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0) (hz5 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=336) (by decide) (by decide))
  have eq : (336:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) =
    ((7)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    ((-1260)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) +
    ((32)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((-84)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
    ((-36)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((105)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
    ((-42)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) + z^8 * ((25)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (112)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (189)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (140)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-72)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-252)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
    (-252)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
    (84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))) := by
    rw [expand00000003 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000011 α β hi,expand00000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop6x1 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0) (hz4 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=56) (by decide) (by decide))
  have eq : (56:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
    ((-210)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    ((-252)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((49)*z^6) * T (iter 0 1 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    ((9)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((-15)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) +
    ((18)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
    ((-7)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) + z^8 * ((-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (-36)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (-105)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (-154)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-105)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (42)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
    (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop7x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=14) (by decide) (by decide))
  have eq : (14:Form k) * (z^6 * T ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) =
    ((7)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((18)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
    ((-105)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((-21)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((210)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
    ((105)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((-210)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) + z^9 * ((-4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (-21)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (-42)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (-35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000001 α β hi,expand0011111 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop7x1 (hi : Raw.index H≤6) (hz4 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0) (hz5 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=224) (by decide) (by decide))
  have eq : (224:Form k) * (z^6 * T ((2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) =
    ((112)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    ((-5040)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) +
    ((120)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((123)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
    ((-168)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
    ((-720)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((1260)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
    ((-840)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((210)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) + z^9 * ((15)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (24)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (-84)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (-168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-96)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-336)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop7x2 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))=0) (hz4 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) =
    ((15)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    ((2)*z^6) * T (iter 0 1 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop8x0 (hi : Raw.index H≤6) (hz7 : ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1680) (by decide) (by decide))
  have eq : (1680:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) =
    ((98)*z^6) * T (iter 0 0 ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    ((161)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((-102)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
    ((-756)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    ((357)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((630)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    ((21)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((-210)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
    ((-105)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) + z^9 * ((4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (189)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (546)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (455)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (252)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (504)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000011 α β hi,expand0001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop8x1 (hi : Raw.index H≤6) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) =
    ((1)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop8x2 (hi : Raw.index H≤6) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
    ((1)*z^6) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop9x0 (hi : Raw.index H≤6) (hz7 : ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^6 * T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) =
    ((6)*z^6) * T (iter 0 0 ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    ((-151)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((-3)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
    ((30)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
    ((306)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    ((150)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) +
    ((18)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((-135)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    ((-15)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    ((-360)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))) +
    ((45)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))))) +
    ((135)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))) + z^9 * ((-20)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (-66)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (-72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (-25)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (-90)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
    (18)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000023 α β hi,expand0000013 α β hi,expand0000002 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0000022 α β hi,expand0000012 α β hi,expand0000122 α β hi,expand0000112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop9x1 (hi : Raw.index H≤6) (hz4 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0) (hz7 : ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=56) (by decide) (by decide))
  have eq : (56:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) =
    ((126)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    ((-3360)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) +
    ((280)*z^6) * T (iter 0 1 ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    ((-600)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((-195)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
    ((840)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
    ((900)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
    ((600)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((210)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) +
    ((-420)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((-2520)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))) +
    ((1260)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))))) + z^9 * ((-75)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (-120)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (210)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (420)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (360)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (840)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
    (-360)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000002 α β hi,expand00000001 α β hi,expand00000022 α β hi,expand00000111 α β hi,expand00000012 α β hi,expand00000112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop9x2 (hi : Raw.index H≤6) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0) (hz3 : ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))=0) (hz4 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) =
    ((540)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) +
    ((45)*z^6) * T (iter 0 0 ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) +
    ((1)*z^6) * T (iter 0 1 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (dvd_add (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop10x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (6) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (-2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (36) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=40) (by decide) (by decide))
  have eq : (40:Form k) * (z^4 * T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (6) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (-2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (36) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) =
    ((-80)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
    ((-7)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((-20)*z^0) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
    ((240)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
    ((-150)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
    ((95)*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((100)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    ((-20)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))) +
    ((70)*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
    ((-200)*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((130)*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
    ((-100)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    ((-420)*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
    ((-60)*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) +
    ((420)*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) + z^8 * ((2)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (-15)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (-10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (-30)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) := by
    rw [expand00003 α β hi,expand11111 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi,expand00122 α β hi,expand00112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop10x2 (hi : Raw.index H≤6) (hz7 : ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))=0) (hz8 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0) (hz9 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (6) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (-2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (36) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=420) (by decide) (by decide))
  have eq : (420:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (6) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (-2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (36) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) =
    ((-56)*z^5) * T (iter 0 0 ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    ((-840)*z^5) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) +
    ((28)*z^5) * T (iter 0 0 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) +
    ((84)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((48)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
    ((-126)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    ((-336)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((630)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
    ((105)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((-420)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) + z^8 * ((15)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (21)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (-63)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (-105)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (-84)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-252)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop10x3 (hi : Raw.index H≤6) (hz4 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0) (hz5 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0) (hz7 : ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))=0) (hz9 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (6) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (-2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (36) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=15) (by decide) (by decide))
  have eq : (15:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (6) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (-2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (36) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) =
    ((-3)*z^5) * T (iter 0 0 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    ((90)*z^5) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) +
    ((-30)*z^5) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) +
    ((1)*z^5) * T (iter 0 1 ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    ((1)*z^5) * T (iter 0 1 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop10x4 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0) (hz3 : ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (6) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (-2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (36) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (6) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (-2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (36) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) =
    ((1)*z^5) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    ((6)*z^5) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((36)*z^5) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) +
    ((3)*z^5) * T (iter 0 0 ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) +
    ((-2)*z^5) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop11x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T ((5) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (216) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=4)
  apply strip_unit (small_unit (n:=2) (by decide) (by decide))
  have eq : (2:Form k) * (z^4 * T ((5) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (216) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) =
    ((-11)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
    ((-1)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((-8)*z^0) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
    ((36)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
    ((-18)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
    ((17)*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((16)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    ((-5)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))) +
    ((22)*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
    ((-48)*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((34)*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
    ((-16)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    ((-84)*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
    ((-18)*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) +
    ((84)*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) + z^9 * ((-1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) := by
    rw [expand00003 α β hi,expand11111 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi,expand00122 α β hi,expand00112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop11x4 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0) (hz3 : ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (48) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (24) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) + (48) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (216) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (48) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (24) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) + (48) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (216) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) =
    ((5)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    ((48)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((216)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) +
    ((24)*z^7) * T (iter 0 0 ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) +
    ((24)*z^7) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop12x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-3) ∣ T ((9) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (8) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (9) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (72) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=3)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^3 * T ((9) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (8) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (9) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (72) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H)))))) =
    ((-12)*z^2) * (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
    ((9)*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((-24)*z^0) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((-12)*z^0) * (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
    ((48)*z^1) * (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
    ((-12)*z^0) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    ((-32)*z^2) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((12)*z^3) * (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
    ((30)*z^1) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    ((18)*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    ((-24)*z^0) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    ((84)*z^1) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
    ((-84)*z^2) * (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) + z^8 * ((-1)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (-4)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H))))) := by
    rw [expand0003 α β hi,expand1111 α β hi,expand0113 α β hi,expand0023 α β hi,expand0013 α β hi,expand1112 α β hi,expand0111 α β hi,expand0002 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi,expand0112 α β hi,expand0012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop12x4 (hi : Raw.index H≤6) (hz4 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0) (hz5 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0) (hz7 : ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))=0) (hz9 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))=0) (hz11 : ((5) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (216) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (8) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) + (27) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=30) (by decide) (by decide))
  have eq : (30:Form k) * (z^6 * T ((9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (8) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) + (27) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) =
    ((12)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    ((-450)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) +
    ((-120)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) +
    ((-5)*z^6) * T (iter 0 1 ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    ((-2)*z^6) * T (iter 0 1 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) +
    ((15)*z^6) * T (iter 0 3 ((5) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (216) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop12x5 (hi : Raw.index H≤6) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0) (hz3 : ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (8) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) + (27) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (8) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) + (27) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) =
    ((9)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((72)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) +
    ((9)*z^6) * T (iter 0 0 ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) +
    ((8)*z^6) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop13x0 (hi : Raw.index H≤6) (hz12 : ((9) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (8) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (9) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (72) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H)))))=0)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T ((pd 0 (pd 2 (pd 2 (pd 2 H))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=4)
  apply strip_unit (small_unit (n:=144) (by decide) (by decide))
  have eq : (144:Form k) * (z^4 * T ((pd 0 (pd 2 (pd 2 (pd 2 H)))))) =
    ((-4)*z^4) * T (iter 0 0 ((9) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (8) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (9) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (72) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H)))))) +
    ((9)*z^0) * (pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
    ((-14)*z^0) * (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((-6)*z^3) * (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
    ((-6)*z^2) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((42)*z^1) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((18)*z^1) * (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
    ((-18)*z^2) * (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
    ((14)*z^0) * (pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
    ((-24)*z^0) * (pd 0 (pd 1 (pd 2 (pd 3 (T H))))) +
    ((36)*z^1) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    ((-20)*z^3) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((6)*z^4) * (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
    ((-21)*z^0) * (pd 1 (pd 1 (pd 2 (pd 2 (T H))))) +
    ((-18)*z^2) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    ((9)*z^4) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) + z^9 * ((-7)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (-12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H))))) := by
    rw [expand0033 α β hi,expand1113 α β hi,expand0003 α β hi,expand1111 α β hi,expand0113 α β hi,expand0023 α β hi,expand0013 α β hi,expand0222 α β hi,expand0123 α β hi,expand1112 α β hi,expand0111 α β hi,expand0002 α β hi,expand1122 α β hi,expand0022 α β hi,expand0011 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop13x2 (hi : Raw.index H≤6) (hz10 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (6) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (-2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (36) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))=0) (hz11 : ((5) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (216) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=80) (by decide) (by decide))
  have eq : (80:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) =
    ((-40)*z^5) * T (iter 0 1 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (6) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (-2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (36) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) +
    ((10)*z^5) * T (iter 0 1 ((5) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (216) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) +
    ((-19)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((20)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
    ((30)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    ((-5)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-30)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((20)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
    ((-1)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((25)*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-40)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
    ((-10)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    ((-20)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
    ((30)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))) + z^9 * ((-5)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (-5)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (-12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000003 α β hi,expand000023 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000002 α β hi,expand000001 α β hi,expand001111 α β hi,expand000022 α β hi,expand000011 α β hi,expand001112 α β hi,expand000122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop13x3 (hi : Raw.index H≤6) (hz8 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) =
    ((1)*z^5) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop13x4 (hi : Raw.index H≤6) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) =
    ((1)*z^5) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop13x5 (hi : Raw.index H≤6) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
    ((1)*z^5) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop14x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-3) ∣ T ((pd 2 (pd 2 (pd 2 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=3)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^3 * T ((pd 2 (pd 2 (pd 2 H))))) =
    ((1)*z^0) * (pd 2 (pd 2 (pd 2 (T H)))) +
    ((-1)*z^3) * (pd 1 (pd 1 (pd 1 (T H)))) +
    ((-3)*z^1) * (pd 1 (pd 2 (pd 2 (T H)))) +
    ((3)*z^2) * (pd 1 (pd 1 (pd 2 (T H)))) + z^8 * (0) := by
    rw [expand222 α β hi,expand111 α β hi,expand122 α β hi,expand112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop14x2 (hi : Raw.index H≤6) (hz13 : ((pd 0 (pd 2 (pd 2 (pd 2 H)))))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) =
    ((1)*z^4) * T (iter 0 1 ((pd 0 (pd 2 (pd 2 (pd 2 H)))))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop14x3 (hi : Raw.index H≤6) (hz13 : ((pd 0 (pd 2 (pd 2 (pd 2 H)))))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) =
    ((1)*z^4) * T (iter 0 2 ((pd 0 (pd 2 (pd 2 (pd 2 H)))))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop14x4 (hi : Raw.index H≤6) (hz8 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) =
    ((1)*z^4) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop14x5 (hi : Raw.index H≤6) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) =
    ((1)*z^4) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop14x6 (hi : Raw.index H≤6) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
    ((1)*z^4) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop15x0 (hi : Raw.index H≤6) (hz14 : ((pd 2 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 9-3) ∣ T ((7) * (pd 1 (pd 2 (pd 3 H))) + (3) * (pd 0 (pd 3 (pd 3 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=3)
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  have eq : (36:Form k) * (z^3 * T ((7) * (pd 1 (pd 2 (pd 3 H))) + (3) * (pd 0 (pd 3 (pd 3 H))))) =
    ((-8)*z^3) * T (iter 0 0 ((pd 2 (pd 2 (pd 2 H))))) +
    ((-21)*z^0) * (pd 0 (pd 3 (pd 3 (T H)))) +
    ((3)*z^1) * (pd 1 (pd 1 (pd 3 (T H)))) +
    ((-7)*z^0) * (pd 2 (pd 2 (pd 2 (T H)))) +
    ((-27)*z^0) * (pd 1 (pd 2 (pd 3 (T H)))) +
    ((21)*z^1) * (pd 0 (pd 2 (pd 3 (T H)))) +
    ((21)*z^2) * (pd 0 (pd 1 (pd 3 (T H)))) +
    ((-1)*z^3) * (pd 1 (pd 1 (pd 1 (T H)))) +
    ((24)*z^1) * (pd 1 (pd 2 (pd 2 (T H)))) +
    ((-21)*z^3) * (pd 0 (pd 1 (pd 2 (T H)))) + z^9 * ((8)*z^0*T (pd 0 (pd 0 (pd 0 H)))) := by
    rw [expand033 α β hi,expand113 α β hi,expand222 α β hi,expand123 α β hi,expand023 α β hi,expand013 α β hi,expand111 α β hi,expand122 α β hi,expand012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 3 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop15x4 (hi : Raw.index H≤6) (hz7 : ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))=0) (hz8 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0) (hz9 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))=0) (hz10 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (6) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (-2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (36) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))=0) (hz11 : ((5) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (216) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))=0) (hz12 : ((9) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (8) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (9) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (72) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H)))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=72) (by decide) (by decide))
  have eq : (72:Form k) * (z^6 * T ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) =
    ((1)*z^6) * T (iter 0 0 ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    ((124)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) +
    ((-2)*z^6) * T (iter 0 0 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) +
    ((50)*z^6) * T (iter 0 2 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (6) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (-2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (36) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) +
    ((-13)*z^6) * T (iter 0 2 ((5) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (216) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) +
    ((36)*z^6) * T (iter 0 3 ((9) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (8) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (9) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (72) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H)))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop15x5 (hi : Raw.index H≤6) (hz4 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0) (hz5 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0) (hz7 : ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))=0) (hz9 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))=0) (hz11 : ((5) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (216) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1080) (by decide) (by decide))
  have eq : (1080:Form k) * (z^6 * T ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) =
    ((66)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    ((-3600)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) +
    ((-1800)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) +
    ((-25)*z^6) * T (iter 0 1 ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    ((-16)*z^6) * T (iter 0 1 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) +
    ((75)*z^6) * T (iter 0 3 ((5) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (216) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop15x6 (hi : Raw.index H≤6) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0) (hz3 : ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) =
    ((7)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) +
    ((1)*z^6) * T (iter 0 0 ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideNineRiseDrop16x0 (hi : Raw.index H≤6) (hz14 : ((pd 2 (pd 2 (pd 2 H))))=0) (hz15 : ((7) * (pd 1 (pd 2 (pd 3 H))) + (3) * (pd 0 (pd 3 (pd 3 H))))=0)
    (h : z^m ∣ T H) : z^(min m 8-2) ∣ T ((pd 0 (pd 3 (pd 3 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=2)
  apply strip_unit (small_unit (n:=540) (by decide) (by decide))
  have eq : (540:Form k) * (z^2 * T ((pd 0 (pd 3 (pd 3 H))))) =
    ((-56)*z^2) * T (iter 0 0 ((pd 2 (pd 2 (pd 2 H))))) +
    ((-72)*z^2) * T (iter 0 0 ((7) * (pd 1 (pd 2 (pd 3 H))) + (3) * (pd 0 (pd 3 (pd 3 H))))) +
    ((-21)*z^0) * (pd 1 (pd 1 (pd 3 (T H)))) +
    ((-42)*z^0) * (pd 0 (pd 2 (pd 3 (T H)))) +
    ((42)*z^1) * (pd 0 (pd 1 (pd 3 (T H)))) +
    ((-7)*z^2) * (pd 1 (pd 1 (pd 1 (T H)))) +
    ((-21)*z^0) * (pd 1 (pd 2 (pd 2 (T H)))) +
    ((42)*z^1) * (pd 1 (pd 1 (pd 2 (T H)))) +
    ((42)*z^1) * (pd 0 (pd 2 (pd 2 (T H)))) +
    ((-42)*z^2) * (pd 0 (pd 1 (pd 2 (T H)))) + z^8 * ((7)*z^0*T (pd 0 (pd 0 (pd 0 H)))) := by
    rw [expand113 α β hi,expand023 α β hi,expand013 α β hi,expand111 α β hi,expand122 α β hi,expand112 α β hi,expand022 α β hi,expand012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem wideNineRiseDrop17x0 (hi : Raw.index H≤6) (hz12 : ((9) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (8) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (9) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (72) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H)))))=0) (hz13 : ((pd 0 (pd 2 (pd 2 (pd 2 H)))))=0) (hz15 : ((7) * (pd 1 (pd 2 (pd 3 H))) + (3) * (pd 0 (pd 3 (pd 3 H))))=0)
    (h : z^m ∣ T H) : z^(min m 9-3) ∣ T ((pd 0 (pd 0 (pd 3 (pd 3 H))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=3)
  apply strip_unit (small_unit (n:=2160) (by decide) (by decide))
  have eq : (2160:Form k) * (z^3 * T ((pd 0 (pd 0 (pd 3 (pd 3 H)))))) =
    ((-56)*z^3) * T (iter 0 0 ((9) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (8) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (9) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (72) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H)))))) +
    ((-224)*z^3) * T (iter 0 0 ((pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
    ((-288)*z^3) * T (iter 0 1 ((7) * (pd 1 (pd 2 (pd 3 H))) + (3) * (pd 0 (pd 3 (pd 3 H))))) +
    ((-84)*z^2) * (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
    ((63)*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((-252)*z^0) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((-252)*z^0) * (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
    ((504)*z^1) * (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
    ((-84)*z^0) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    ((-252)*z^2) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((84)*z^3) * (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
    ((378)*z^1) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    ((126)*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    ((-252)*z^0) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    ((756)*z^1) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
    ((-756)*z^2) * (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) + z^9 * ((21)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [expand0003 α β hi,expand1111 α β hi,expand0113 α β hi,expand0023 α β hi,expand0013 α β hi,expand1112 α β hi,expand0111 α β hi,expand0002 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi,expand0112 α β hi,expand0012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
end QuadCut
end Triple
end Aster71.Contact
end
end SlopeRows
end

section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
namespace Aster71.Fibre.Ledger
def ratesNineRise : List Rate := [
  ⟨1572844, 8, 1701915, 9⟩]

def tableNineRise : List Dual := [
  ⟨0, 1, 7, 7, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 4, 5, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 2, 10, 10, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 3, 12, 12, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 6, 10, ⟨0, 2, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 6, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 4, 18, 18, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 3, 0, 6, 0, 0⟩⟩,
  ⟨0, 4, 18, 20, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 4, 28, 28, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 12, 63, 63, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨7, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 27, 113, 113, ⟨0, 0, 0, 0⟩, ⟨1, 7, 0, 0⟩, ⟨11, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 6, 36, 36, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 12, 56, 56, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 24, 104, 104, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨17, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 8, 42, 42, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 40, 165, 165, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨13, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 10, 46, 46, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 12, 48, 48, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 7, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 10, 12, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 8, 10, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 5, 22, 22, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 7, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 6, 12, ⟨3, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 7, ⟨3, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 7, ⟨4, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 7, ⟨5, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 1, 7, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩]

theorem checkNineRise : checkList 6 7 0 1 ratesNineRise (shapes 7) tableNineRise = true := by decide +kernel

end Aster71.Fibre.Ledger

section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



open Bevel
open Contact.Triple.QuadCut

structure NineRiseStep (H F : Form k) (n w : ℕ) : Prop where
  size : F.totalDegree≤9-n
  index : Raw.index F≤w
  height : ∀ d, F≠0 → altitude d F+n*d≤altitude d H

theorem NineRiseStep.start (hu : Raw.index H=6) (hb : H.totalDegree≤9) : NineRiseStep H H 0 6 :=
  ⟨hb,hu.le,fun d _ => by simp⟩

theorem NineRiseStep.step {F : Form k} (h : NineRiseStep H F n w) (i : Coord) : NineRiseStep H (pd i F) (n+1) (w-i.val) := by
  refine ⟨(degree_step i h.size).trans (by omega), index_lo i h.index,?_⟩
  intro d hn
  have ht := h.height d (show F ≠ 0 from fun h => hn (by rw [h,map_zero]))
  have := partial_height i hn d
  rw [Nat.add_mul,one_mul];omega


theorem NineRiseStep.stop {F : Form k} (h : NineRiseStep H F 9 0) : pd 0 F = 0 := by
  have hd := (degreeOf_le_totalDegree F 0).trans h.size
  apply pderiv_eq_zero_of_notMem_vars
  rw [mem_vars_iff_degreeOf_ne_zero]
  omega

theorem Trace.wideNineRise (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree≤9) (hs : topSlope H≤15)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hq8 : (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) < 1580900)
    (hq9 : (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) < 1710978)
    : (∀ i, lineX (grid ρ i)^(min (μ i) 8 - 2) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 1 (pd 3 (pd 3 H)))) ∧
      (∀ i, lineX (grid ρ i)^(min (μ i) 9 - 3) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 2 (pd 3 (pd 3 H)))) := by
  have hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop0x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop0x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        omega)
    have ht := τ.tight
    omega
  have hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop1x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop1x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        omega)
    have ht := τ.tight
    omega
  have hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).plus (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0)))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop2x0 _ _ hu.le hz0 hz1 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop2x0 _ _ hu.le hz0 hz1 (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        omega)
    have ht := τ.tight
    omega
  have hz3 : ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) 9 := by
      convert ((((HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).times 7).minus).plus ((HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0)).times 3)) using 1 <;> push_cast <;> ring
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop3x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop3x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        omega)
    have ht := τ.tight
    omega
  have hz4 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 6 0 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop4x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop4x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop4x1 _ _ hu.le (hp i).divides)
    have ht := τ.tight
    omega
  have hz5 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 6 0 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop5x0 _ _ hu.le hz4 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop5x0 _ _ hu.le hz4 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop5x1 _ _ hu.le hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 6 0 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop6x0 _ _ hu.le hz4 hz5 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop6x0 _ _ hu.le hz4 hz5 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop6x1 _ _ hu.le hz0 hz1 hz4 (hp i).divides)
    have ht := τ.tight
    omega
  have hz7 : ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).times 2).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 15))
    have hv := τ.collectWide g hh hu hx hn 9 6 0 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop7x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop7x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop7x1 _ _ hu.le hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop7x2 _ _ hu.le hz0 hz4 (hp i).divides)
    have ht := τ.tight
    omega
  have hz8 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 6 0 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop8x0 _ _ hu.le hz7 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop8x0 _ _ hu.le hz7 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop8x1 _ _ hu.le hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop8x2 _ _ hu.le hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz9 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0).step 0).step 0)).times 225)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0).step 0).step 0)).times 540)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 3).step 3).step 0).step 0).step 0).step 0).step 0)).times 135))
    have hv := τ.collectWide g hh hu hx hn 9 6 0 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop9x0 _ _ hu.le hz7 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop9x0 _ _ hu.le hz7 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (225) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (540) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) + (135) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop9x1 _ _ hu.le hz4 hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop9x2 _ _ hu.le hz2 hz3 hz4 (hp i).divides)
    have ht := τ.tight
    omega
  have hz10 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (6) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (-2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (36) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (6) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (-2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (36) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) 5 := by
      convert ((((((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0)).times 6)).plus (((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0)).times 2).minus)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0)).times 15)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0)).times 36)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 3).step 3).step 0).step 0).step 0)).times 9)) using 1 <;> push_cast <;> ring
    have hv := τ.collectWide g hh hu hx hn 8 4 1 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop10x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop10x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (6) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (-2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (36) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (9) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop10x2 _ _ hu.le hz7 hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop10x3 _ _ hu.le hz4 hz5 hz6 hz7 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop10x4 _ _ hu.le hz0 hz1 hz2 hz3 hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz11 : ((5) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (216) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((5) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (216) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((((((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1)).times 5).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0)).times 48)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0)).times 24)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0)).times 48)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0)).times 216)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 3).step 3).step 0).step 0).step 0)).times 72))
    have hv := τ.collectWide g hh hu hx hn 9 4 3 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop11x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop11x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((5) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (48) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (216) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop11x4 _ _ hu.le hz0 hz1 hz2 hz3 hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz12 : ((9) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (8) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (9) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (72) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((9) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (8) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (9) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (72) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1)).times 9).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0)).times 8)).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1)).times 9)).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0)).times 72)).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 3).step 3).step 0).step 0)).times 27))
    have hv := τ.collectWide g hh hu hx hn 8 3 3 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop12x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop12x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 6≤t
        · have he : iter 0 6 ((9) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (8) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (9) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (72) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤5 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop12x4 _ _ hu.le hz4 hz5 hz6 hz7 hz9 hz11 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop12x5 _ _ hu.le hz1 hz2 hz3 hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz13 : ((pd 0 (pd 2 (pd 2 (pd 2 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 2 (pd 2 (pd 2 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 4 1 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop13x0 _ _ hu.le hz12 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop13x0 _ _ hu.le hz12 (hp i).divides) t)
        by_cases hupp : 6≤t
        · have he : iter 0 6 ((pd 0 (pd 2 (pd 2 (pd 2 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤5 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop13x2 _ _ hu.le hz10 hz11 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop13x3 _ _ hu.le hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop13x4 _ _ hu.le hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop13x5 _ _ hu.le hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz14 : ((pd 2 (pd 2 (pd 2 H))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 2 (pd 2 (pd 2 H)))) 3 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=1) ((((HugeStep.start hu (by omega)).step 2).step 2).step 2))
    have hv := τ.collectWide g hh hu hx hn 8 3 1 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop14x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop14x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 2 (pd 2 (pd 2 H)))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop14x2 _ _ hu.le hz13 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop14x3 _ _ hu.le hz13 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop14x4 _ _ hu.le hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop14x5 _ _ hu.le hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop14x6 _ _ hu.le hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz15 : ((7) * (pd 1 (pd 2 (pd 3 H))) + (3) * (pd 0 (pd 3 (pd 3 H))))=0 := by
    by_contra hn
    have hx : QBase H ((7) * (pd 1 (pd 2 (pd 3 H))) + (3) * (pd 0 (pd 3 (pd 3 H)))) 3 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=1) ((((HugeStep.start hu (by omega)).step 3).step 2).step 1)).times 7).plus ((HugeStep.base (n:=1) ((((HugeStep.start hu (by omega)).step 3).step 3).step 0)).times 3))
    have hv := τ.collectWide g hh hu hx hn 9 3 3 (by decide) (μ:=μ)
      (fun i => wideNineRiseDrop15x0 _ _ hu.le hz14 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideNineRiseDrop15x0 _ _ hu.le hz14 (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((7) * (pd 1 (pd 2 (pd 3 H))) + (3) * (pd 0 (pd 3 (pd 3 H)))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0),NineRiseStep.stop ((((((((((NineRiseStep.start hu hb).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop15x4 _ _ hu.le hz7 hz8 hz9 hz10 hz11 hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop15x5 _ _ hu.le hz4 hz5 hz6 hz7 hz9 hz11 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideNineRiseDrop15x6 _ _ hu.le hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  exact ⟨fun i => wideNineRiseDrop16x0 _ _ hu.le hz14 hz15 (hp i).divides, fun i => wideNineRiseDrop17x0 _ _ hu.le hz12 hz13 hz15 (hp i).divides⟩

open Aster71.Fibre Aster71.Fibre.Ledger

theorem Trace.fibreNineRise (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 9) (hs : topSlope H ≤ 15)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1580900 ≤ (∑ i, (8-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) ∨
    1710978 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hx,hy⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 7) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb'⟩ := τ.wideNineRise g hh hu (by omega) hs hp (by omega) (by omega)
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 6) (p := 0) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 1) hu (by omega) hp hb')
  have hr := M.totals.claim h0 ca cb checkNineRise M.key
    (s := ⟨1572844,8,1701915,9⟩) (by simp [ratesNineRise])
  change 1572844+8*D.natDegree ≤ (∑ i, (8-μ i)) + altitude (131071+D.natDegree) H ∨
    1701915+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H at hr
  omega


end Aster71.Swell
end
end SpotBalance
end
