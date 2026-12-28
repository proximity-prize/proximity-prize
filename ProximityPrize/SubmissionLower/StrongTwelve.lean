import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.WideLow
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
theorem strongTwelveDrop2x0 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=9)
  apply strip_unit (small_unit (n:=40) (by decide) (by decide))
  have eq : (40:Form k) * (z^9 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) =
    ((-2100)*z^9) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    ((6300)*z^9) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))) +
    ((12)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))))) +
    ((-5)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))))))) + z^10 * ((-7)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) +
    (-75)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))))) +
    (-360)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))))) +
    (-1020)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-1890)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-2394)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (18)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))))) +
    (210)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))))) +
    (1080)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (3240)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))))) +
    (60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))))))) := by
    rw [expand000000000011 α β hi,expand000000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop3x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=48) (by decide) (by decide))
  have eq : (48:Form k) * (z^7 * T ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) =
    ((10)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
    ((10)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))))) +
    ((-54)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))) +
    ((63)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))) +
    ((-24)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))))) + z^9 * ((-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (-40)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (-126)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (-192)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-126)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (144)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem strongTwelveDrop3x2 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))=0) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=60) (by decide) (by decide))
  have eq : (60:Form k) * (z^8 * T ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) =
    ((-1470)*z^8) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    ((7140)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))) +
    ((240)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) +
    ((7)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))))) + z^9 * ((-7)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) +
    (-70)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))))) +
    (-315)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))))) +
    (-840)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-1470)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-1764)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (28)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))))) +
    (280)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))))) +
    (1260)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (3360)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (-28)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))))) +
    (-280)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))))))) := by
    rw [expand000000000011 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem strongTwelveDrop4x0 (hi : Raw.index H≤6) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
  have eq : (1008:Form k) * (z^8 * T ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) =
    ((1008)*z^8) * T (iter 0 0 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) +
    ((-176)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
    ((-97)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))))) +
    ((90)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))))) +
    ((576)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))) +
    ((-567)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))) +
    ((126)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))))) + z^10 * ((48)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (430)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (1431)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (2232)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (1470)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (72)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (-288)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (-1872)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-756)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi,expand0000000013 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop4x1 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))=0) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=18) (by decide) (by decide))
  have eq : (18:Form k) * (z^8 * T ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))) =
    ((336)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    ((-18)*z^8) * T (iter 0 1 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) +
    ((11)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))))) +
    ((-21)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))))) +
    ((24)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))))) +
    ((-9)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))))) + z^10 * ((-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))) +
    (-44)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
    (-162)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
    (-312)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (-294)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))))) +
    (54)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))))) := by
    rw [expand00000000003 α β hi,expand00000000001 α β hi,expand00000000011 α β hi,expand00000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop4x2 (hi : Raw.index H≤6) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))=0) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))=0) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=7) (by decide) (by decide))
  have eq : (7:Form k) * (z^8 * T ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))))) =
    ((28)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))) +
    ((-4)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) +
    ((1)*z^8) * T (iter 0 2 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop5x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=168) (by decide) (by decide))
  have eq : (168:Form k) * (z^7 * T ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) =
    ((54)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((85)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) +
    ((-72)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))))) +
    ((-450)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) +
    ((756)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
    ((-504)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
    ((126)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))))) + z^10 * ((5)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (9)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (-36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (-84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (-144)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop5x3 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))=0) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))=0) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T ((2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=9)
  apply strip_unit (small_unit (n:=7) (by decide) (by decide))
  have eq : (7:Form k) * (z^9 * T ((2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))))) =
    ((14)*z^9) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    ((-21)*z^9) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))) +
    ((-24)*z^9) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) +
    ((6)*z^9) * T (iter 0 2 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop6x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=112) (by decide) (by decide))
  have eq : (112:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) =
    ((40)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((41)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
    ((-56)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
    ((-240)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((420)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
    ((-280)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((70)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) + z^9 * ((5)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (8)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (-28)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (-56)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-32)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-112)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem strongTwelveDrop6x2 (hi : Raw.index H≤6) (hz4 : ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0) (hz5 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1134) (by decide) (by decide))
  have eq : (1134:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) =
    ((-630)*z^7) * T (iter 0 0 ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    ((1050)*z^7) * T (iter 0 1 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((46)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
    ((-23)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))))) + z^9 * ((-23)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (-184)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (-621)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (-1104)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-966)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem strongTwelveDrop6x3 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))=0) (hz4 : ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0) (hz5 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=27) (by decide) (by decide))
  have eq : (27:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))) =
    ((-23)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    ((-15)*z^7) * T (iter 0 1 ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    ((25)*z^7) * T (iter 0 2 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem strongTwelveDrop6x4 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))=0) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))=0) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=7) (by decide) (by decide))
  have eq : (7:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))))) =
    ((7)*z^7) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    ((-35)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))) +
    ((-20)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) +
    ((5)*z^7) * T (iter 0 2 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem strongTwelveDrop7x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^6 * T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) =
    ((63)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((20)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
    ((-168)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    ((-175)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((105)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    ((-21)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((420)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
    ((140)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((-385)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) + z^10 * ((1)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (14)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (21)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop7x3 (hi : Raw.index H≤6) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0) (hz4 : ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0) (hz5 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=46) (by decide) (by decide))
  have eq : (46:Form k) * (z^8 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) =
    ((115)*z^8) * T (iter 0 0 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) +
    ((-255)*z^8) * T (iter 0 0 ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    ((80)*z^8) * T (iter 0 1 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((-114)*z^8) * T (iter 0 2 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop7x4 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))=0) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0) (hz4 : ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0) (hz5 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=18) (by decide) (by decide))
  have eq : (18:Form k) * (z^8 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) =
    ((38)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    ((45)*z^8) * T (iter 0 1 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) +
    ((-75)*z^8) * T (iter 0 1 ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    ((-10)*z^8) * T (iter 0 2 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop7x5 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))=0) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))=0) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=7) (by decide) (by decide))
  have eq : (7:Form k) * (z^8 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) =
    ((7)*z^8) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    ((-105)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))) +
    ((30)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) +
    ((10)*z^8) * T (iter 0 2 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop8x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (30) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=16) (by decide) (by decide))
  have eq : (16:Form k) * (z^6 * T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (30) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) =
    ((-15)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) +
    ((60)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((7)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((16)*z^6) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))) +
    ((-150)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    ((-20)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((-60)*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((120)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((-156)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((225)*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((405)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    ((-440)*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^10 * ((8)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (34)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000033 α β hi,expand000003 α β hi,expand111111 α β hi,expand000000 α β hi,expand000013 α β hi,expand001113 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000011 α β hi,expand000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop8x1 (hi : Raw.index H≤6) (hz7 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) =
    ((1)*z^6) * T (iter 0 0 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop8x2 (hi : Raw.index H≤6) (hz7 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) =
    ((1)*z^6) * T (iter 0 1 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop8x3 (hi : Raw.index H≤6) (hz7 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
    ((1)*z^6) * T (iter 0 2 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop8x4 (hi : Raw.index H≤6) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0) (hz4 : ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0) (hz5 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=46) (by decide) (by decide))
  have eq : (46:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) =
    ((115)*z^6) * T (iter 0 0 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) +
    ((-255)*z^6) * T (iter 0 0 ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    ((80)*z^6) * T (iter 0 1 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((-114)*z^6) * T (iter 0 2 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop8x5 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))=0) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0) (hz4 : ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0) (hz5 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=18) (by decide) (by decide))
  have eq : (18:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) =
    ((38)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    ((45)*z^6) * T (iter 0 1 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) +
    ((-75)*z^6) * T (iter 0 1 ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    ((-10)*z^6) * T (iter 0 2 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop8x6 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))=0) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))=0) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=7) (by decide) (by decide))
  have eq : (7:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) =
    ((7)*z^6) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    ((-105)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))) +
    ((30)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) +
    ((10)*z^6) * T (iter 0 2 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop9x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (3) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=80) (by decide) (by decide))
  have eq : (80:Form k) * (z^5 * T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (3) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) =
    ((30)*z^0) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))) +
    ((30)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
    ((-16)*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((-60)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) +
    ((-180)*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
    ((180)*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
    ((10)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    ((85)*z^2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((10)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    ((-40)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))) +
    ((20)*z^0) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H)))))) +
    ((-30)*z^2) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
    ((-200)*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((160)*z^4) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
    ((20)*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    ((20)*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
    ((-30)*z^0) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 (T H)))))) + z^10 * ((-9)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (-15)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) := by
    rw [expand00033 α β hi,expand00003 α β hi,expand11111 α β hi,expand01113 α β hi,expand00013 α β hi,expand00113 α β hi,expand11112 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00222 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi,expand01122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop9x3 (hi : Raw.index H≤6) (hz6 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0) (hz7 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=5) (by decide) (by decide))
  have eq : (5:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) =
    ((-1)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) +
    ((1)*z^7) * T (iter 0 1 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop9x4 (hi : Raw.index H≤6) (hz6 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0) (hz7 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=5) (by decide) (by decide))
  have eq : (5:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
    ((-1)*z^7) * T (iter 0 1 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) +
    ((1)*z^7) * T (iter 0 2 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop9x5 (hi : Raw.index H≤6) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0) (hz4 : ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0) (hz5 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=46) (by decide) (by decide))
  have eq : (46:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) =
    ((23)*z^7) * T (iter 0 0 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) +
    ((-51)*z^7) * T (iter 0 0 ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    ((16)*z^7) * T (iter 0 1 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((-32)*z^7) * T (iter 0 2 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop9x6 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))=0) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0) (hz4 : ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0) (hz5 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + (2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=54) (by decide) (by decide))
  have eq : (54:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + (2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) =
    ((32)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    ((27)*z^7) * T (iter 0 1 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) +
    ((-39)*z^7) * T (iter 0 1 ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    ((-16)*z^7) * T (iter 0 2 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop9x7 (hi : Raw.index H≤6) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))=0) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))=0) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + (2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=7) (by decide) (by decide))
  have eq : (7:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + (2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) =
    ((-14)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))) +
    ((10)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) +
    ((1)*z^7) * T (iter 0 2 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop10x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-3) ∣ T ((pd 2 (pd 2 (pd 2 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=3)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^3 * T ((pd 2 (pd 2 (pd 2 H))))) =
    ((1)*z^0) * (pd 2 (pd 2 (pd 2 (T H)))) +
    ((-1)*z^3) * (pd 1 (pd 1 (pd 1 (T H)))) +
    ((-3)*z^1) * (pd 1 (pd 2 (pd 2 (T H)))) +
    ((3)*z^2) * (pd 1 (pd 1 (pd 2 (T H)))) + z^10 * (0) := by
    rw [expand222 α β hi,expand111 α β hi,expand122 α β hi,expand112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop10x6 (hi : Raw.index H≤6) (hz5 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0) (hz7 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=2520) (by decide) (by decide))
  have eq : (2520:Form k) * (z^8 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
    ((420)*z^8) * T (iter 0 0 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((-1008)*z^8) * T (iter 0 1 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) +
    ((252)*z^8) * T (iter 0 2 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) +
    ((9)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((-4)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) + z^10 * ((-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (-36)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (-108)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (-168)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-126)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000000 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop10x7 (hi : Raw.index H≤6) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0) (hz4 : ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0) (hz5 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=92) (by decide) (by decide))
  have eq : (92:Form k) * (z^8 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) =
    ((23)*z^8) * T (iter 0 0 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) +
    ((-49)*z^8) * T (iter 0 0 ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    ((28)*z^8) * T (iter 0 1 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((-56)*z^8) * T (iter 0 2 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop10x8 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))=0) (hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0) (hz4 : ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0) (hz5 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=108) (by decide) (by decide))
  have eq : (108:Form k) * (z^8 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) =
    ((56)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    ((27)*z^8) * T (iter 0 1 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) +
    ((-21)*z^8) * T (iter 0 1 ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    ((-28)*z^8) * T (iter 0 2 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop10x9 (hi : Raw.index H≤6) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) =
    ((1)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem strongTwelveDrop11x0 (hi : Raw.index H≤6) (hz8 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (30) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))=0) (hz9 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (3) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))=0) (hz10 : ((pd 2 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=720) (by decide) (by decide))
  have eq : (720:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) =
    ((-16)*z^5) * T (iter 0 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (30) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
    ((-200)*z^5) * T (iter 0 1 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (3) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) +
    ((80)*z^5) * T (iter 0 3 ((pd 2 (pd 2 (pd 2 H))))) +
    ((106)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((16)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))) +
    ((-40)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
    ((-270)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    ((-26)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((180)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((-202)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((175)*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((20)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
    ((530)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    ((-500)*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^9 * ((11)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (60)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (65)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000003 α β hi,expand000000 α β hi,expand000023 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000022 α β hi,expand000011 α β hi,expand000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem strongTwelveDrop12x0 (hi : Raw.index H≤6) (hz5 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0) (hz7 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0) (hz10 : ((pd 2 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=288) (by decide) (by decide))
  have eq : (288:Form k) * (z^8 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) =
    ((-140)*z^8) * T (iter 0 0 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((336)*z^8) * T (iter 0 1 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) +
    ((-84)*z^8) * T (iter 0 2 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) +
    ((840)*z^8) * T (iter 0 6 ((pd 2 (pd 2 (pd 2 H))))) +
    ((3)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((-16)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))))) +
    ((8)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))))) + z^10 * ((5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (32)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (84)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (112)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000023 α β hi,expand000000022 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
end QuadCut
end Triple
end Aster71.Contact
end
end SlopeRows
end

section
set_option linter.all false
set_option Elab.async false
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


theorem Trace.strongTwelve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree≤12) (hs : topSlope H≤16)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hq9 : (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) < 1755000)
    (hq10 : (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) < 1793000)
    : (∀ i, lineX (grid ρ i)^(min (μ i) 9 - 5) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 4 (pd 3 (pd 3 H)))) ∧
    (∀ i, lineX (grid ρ i)^(min (μ i) 10 - 8) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 7 (pd 3 (pd 3 H)))) := by
  have hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 H)))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 H))
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 H)
    have ht10 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 2 H)))
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 2 H))
    have ht10 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 2 H)
    have ht11 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) 12 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=10) (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 10 9 0 (by decide) (μ:=μ)
      (fun i => strongTwelveDrop2x0 _ _ hu.le hz0 hz1 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (strongTwelveDrop2x0 _ _ hu.le hz0 hz1 (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        omega)
    have ht := τ.tight
    omega
  have hz3 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=8) (((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).times 21).plus ((HugeStep.base (n:=8) (((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)).times 21)).plus ((HugeStep.base (n:=8) (((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0)).times 4))
    have hv := τ.collectWide g hh hu hx hn 9 7 1 (by decide) (μ:=μ)
      (fun i => strongTwelveDrop3x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (strongTwelveDrop3x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop3x2 _ _ hu.le hz0 hz1 hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz4 : ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=8) (((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).times 7).plus ((HugeStep.base (n:=8) (((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)).times 3))
    have hv := τ.collectWide g hh hu hx hn 10 8 0 (by decide) (μ:=μ)
      (fun i => strongTwelveDrop4x0 _ _ hu.le hz3 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (strongTwelveDrop4x0 _ _ hu.le hz3 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop4x1 _ _ hu.le hz0 hz3 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop4x2 _ _ hu.le hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz5 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=7) ((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0)).times 2).plus ((HugeStep.base (n:=7) ((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0)).times 15)).plus ((HugeStep.base (n:=7) ((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).times 18))
    have hv := τ.collectWide g hh hu hx hn 10 7 2 (by decide) (μ:=μ)
      (fun i => strongTwelveDrop5x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (strongTwelveDrop5x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop5x3 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz6 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=6) (((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0)).plus ((HugeStep.base (n:=6) (((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0)).times 10)).plus ((HugeStep.base (n:=6) (((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0)).times 15))
    have hv := τ.collectWide g hh hu hx hn 9 6 1 (by decide) (μ:=μ)
      (fun i => strongTwelveDrop6x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (strongTwelveDrop6x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop6x2 _ _ hu.le hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop6x3 _ _ hu.le hz0 hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop6x4 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz7 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 15)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0)).times 30)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0)).times 10))
    have hv := τ.collectWide g hh hu hx hn 10 6 2 (by decide) (μ:=μ)
      (fun i => strongTwelveDrop7x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (strongTwelveDrop7x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 6≤t
        · have he : iter 0 6 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤5 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop7x3 _ _ hu.le hz3 hz4 hz5 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop7x4 _ _ hu.le hz0 hz3 hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop7x5 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz8 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (30) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (30) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) 6 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0)).times 15)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0)).times 30)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0)).times 10))
    have hv := τ.collectWide g hh hu hx hn 10 6 0 (by decide) (μ:=μ)
      (fun i => strongTwelveDrop8x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (strongTwelveDrop8x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (30) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop8x1 _ _ hu.le hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop8x2 _ _ hu.le hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop8x3 _ _ hu.le hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop8x4 _ _ hu.le hz3 hz4 hz5 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop8x5 _ _ hu.le hz0 hz3 hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop8x6 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz9 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (3) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (3) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=3) ((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0)).times 3)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0)).times 2))
    have hv := τ.collectWide g hh hu hx hn 10 5 2 (by decide) (μ:=μ)
      (fun i => strongTwelveDrop9x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (strongTwelveDrop9x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 8≤t
        · have he : iter 0 8 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (3) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (2) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤7 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop9x3 _ _ hu.le hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop9x4 _ _ hu.le hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop9x5 _ _ hu.le hz3 hz4 hz5 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop9x6 _ _ hu.le hz0 hz3 hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop9x7 _ _ hu.le hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz10 : ((pd 2 (pd 2 (pd 2 H))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 2 (pd 2 (pd 2 H)))) 3 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=1) ((((HugeStep.start hu hb).step 2).step 2).step 2))
    have hv := τ.collectWide g hh hu hx hn 10 3 5 (by decide) (μ:=μ)
      (fun i => strongTwelveDrop10x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤5
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (strongTwelveDrop10x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 10≤t
        · have he : iter 0 10 ((pd 2 (pd 2 (pd 2 H)))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 6≤t := by omega
        have hhi : t≤9 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop10x6 _ _ hu.le hz5 hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop10x7 _ _ hu.le hz3 hz4 hz5 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop10x8 _ _ hu.le hz0 hz3 hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using strongTwelveDrop10x9 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  exact ⟨fun i => strongTwelveDrop11x0 _ _ hu.le hz8 hz9 hz10 (hp i).divides, fun i => strongTwelveDrop12x0 _ _ hu.le hz5 hz6 hz7 hz10 (hp i).divides⟩

end Aster71.Swell
end
end SpotBalance
end
