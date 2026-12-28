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


theorem wideFifteenRaiseDrop2x0 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^8 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) =
    ((-504)*z^8) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    ((2268)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) +
    ((7)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))))) +
    ((-3)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))))) + z^9 * ((-4)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))) +
    (-39)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
    (-168)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
    (-420)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (-672)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (-714)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (10)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))))) +
    (108)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))))) +
    (504)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (1344)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (8)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) +
    (36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
    rw [expand00000000011 α β hi,expand00000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop3x0 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=252) (by decide) (by decide))
  have eq : (252:Form k) * (z^8 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) =
    ((84)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    ((2)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
    ((9)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))))) +
    ((-6)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))) + z^10 * ((-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (-36)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (-108)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (-168)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-126)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (72)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) := by
    rw [expand0000000003 α β hi,expand0000000013 α β hi,expand0000000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop3x1 (hi : Raw.index H≤6) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) =
    ((1)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop4x0 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0) (hz3 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=3024) (by decide) (by decide))
  have eq : (3024:Form k) * (z^8 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) =
    ((-3066)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    ((16380)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    ((74)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
    ((-747)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))))) +
    ((756)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))) +
    ((-504)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))))) +
    ((126)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))))) + z^10 * ((295)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (2034)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (5778)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (8400)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (5796)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-486)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (-2880)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (-5544)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) := by
    rw [expand0000000003 α β hi,expand0000000013 α β hi,expand0000000011 α β hi,expand0000000111 α β hi,expand0000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop4x1 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))=0) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=432) (by decide) (by decide))
  have eq : (432:Form k) * (z^8 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))) =
    ((336)*z^8) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    ((-504)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) +
    ((-72)*z^8) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) +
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
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop5x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=84) (by decide) (by decide))
  have eq : (84:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) =
    ((-9)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((4)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) + z^9 * ((5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (36)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (108)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (168)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (126)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000000 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop5x1 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) =
    ((1)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop5x2 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) =
    ((1)*z^7) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop6x0 (hi : Raw.index H≤6) (hz5 : ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1344) (by decide) (by decide))
  have eq : (1344:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) =
    ((420)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    ((93)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((-96)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))))) +
    ((-160)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) +
    ((336)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
    ((-224)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
    ((56)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))))) + z^9 * ((-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (-80)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (-364)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (-728)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-630)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-64)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (-320)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (-448)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop6x1 (hi : Raw.index H≤6) (hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) =
    ((1)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop6x2 (hi : Raw.index H≤6) (hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))) =
    ((1)*z^7) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop7x0 (hi : Raw.index H≤6) (hz5 : ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=112) (by decide) (by decide))
  have eq : (112:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
    ((14)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    ((-504)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((12)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((-24)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))))) +
    ((-15)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) +
    ((36)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
    ((-14)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) + z^9 * ((5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (24)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (42)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (28)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-18)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (-72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (-84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
    (24)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop7x1 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0) (hz3 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))=0) (hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=64) (by decide) (by decide))
  have eq : (64:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) =
    ((140)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    ((-336)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    ((-336)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    ((10)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
    ((-18)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))) +
    ((21)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))) +
    ((-8)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))))) + z^9 * ((-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (-40)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (-132)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (-224)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-182)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (48)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) := by
    rw [expand0000000003 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop7x2 (hi : Raw.index H≤6) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) =
    ((1)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop8x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) =
    ((2)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((13)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
    ((-70)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((140)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
    ((-14)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((-140)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((70)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) + z^10 * ((-1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (-14)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (-14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000001 α β hi,expand00000011 α β hi,expand00011111 α β hi,expand00000111 α β hi,expand00001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop8x1 (hi : Raw.index H≤6) (hz5 : ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=504) (by decide) (by decide))
  have eq : (504:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) =
    ((168)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    ((-3024)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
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
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop8x2 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0) (hz3 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) =
    ((1)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    ((5)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop8x3 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) =
    ((1)*z^7) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    ((5)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop9x0 (hi : Raw.index H≤6) (hz8 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=56) (by decide) (by decide))
  have eq : (56:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) =
    ((14)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    ((8)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((-4)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
    ((-28)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
    ((10)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((21)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
    ((-7)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) + z^10 * ((4)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (14)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (6)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000113 α β hi,expand00000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop9x1 (hi : Raw.index H≤6) (hz7 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
    ((1)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop9x2 (hi : Raw.index H≤6) (hz7 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) =
    ((1)*z^7) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop9x3 (hi : Raw.index H≤6) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) =
    ((1)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop10x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^6 * T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) =
    ((28)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((16)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
    ((-42)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    ((-112)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((210)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
    ((35)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((-140)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) + z^9 * ((5)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (7)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (-21)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (-35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (-28)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop10x1 (hi : Raw.index H≤6) (hz8 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=56) (by decide) (by decide))
  have eq : (56:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) =
    ((-56)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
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
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop10x2 (hi : Raw.index H≤6) (hz5 : ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0) (hz8 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) =
    ((-2)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    ((30)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((3)*z^6) * T (iter 0 1 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (dvd_add (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop10x3 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0) (hz3 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))=0) (hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) =
    ((1)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    ((15)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    ((30)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop10x4 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))=0) (hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))) =
    ((1)*z^6) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    ((15)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) +
    ((30)*z^6) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop11x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^5 * T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) =
    ((30)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((4)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))) +
    ((-90)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    ((-6)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((60)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((-54)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((45)*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((150)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    ((-140)*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^9 * ((1)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (15)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000003 α β hi,expand000000 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000011 α β hi,expand000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop11x3 (hi : Raw.index H≤6) (hz5 : ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0) (hz7 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))=0) (hz8 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (90) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (90) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
    ((-5)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    ((90)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((40)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) +
    ((6)*z^7) * T (iter 0 1 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop11x4 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0) (hz3 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))=0) (hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0) (hz7 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (90) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (90) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) =
    ((1)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    ((30)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    ((90)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    ((40)*z^7) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop11x5 (hi : Raw.index H≤6) (hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))=0) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))=0) (hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (90) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (90) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) =
    ((1)*z^7) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    ((30)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) +
    ((40)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) +
    ((90)*z^7) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop12x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  have eq : (36:Form k) * (z^5 * T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) =
    ((18)*z^0) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))) +
    ((15)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
    ((-6)*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((-28)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) +
    ((-12)*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
    ((-84)*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
    ((78)*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
    ((3)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    ((42)*z^2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((3)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    ((-18)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))) +
    ((2)*z^0) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H)))))) +
    ((12)*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H)))))) +
    ((-92)*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((78)*z^4) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
    ((-6)*z^0) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 (T H)))))) + z^10 * ((-5)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (-8)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) := by
    rw [expand00033 α β hi,expand00003 α β hi,expand11111 α β hi,expand01113 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand11112 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00222 α β hi,expand00123 α β hi,expand00111 α β hi,expand00011 α β hi,expand01122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop12x2 (hi : Raw.index H≤6) (hz10 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))=0) (hz11 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=105) (by decide) (by decide))
  have eq : (105:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) =
    ((21)*z^6) * T (iter 0 0 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) +
    ((7)*z^6) * T (iter 0 1 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
    ((-63)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((-20)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
    ((168)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    ((175)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((-105)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    ((21)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((-420)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
    ((-140)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((385)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) + z^10 * ((-1)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (-14)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (-21)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (-14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop12x3 (hi : Raw.index H≤6) (hz9 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0) (hz10 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))=0) (hz11 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=15) (by decide) (by decide))
  have eq : (15:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) =
    ((-40)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) +
    ((-1)*z^6) * T (iter 0 1 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) +
    ((1)*z^6) * T (iter 0 2 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop12x4 (hi : Raw.index H≤6) (hz5 : ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))=0) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0) (hz8 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=5) (by decide) (by decide))
  have eq : (5:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) =
    ((-1)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    ((20)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    ((1)*z^6) * T (iter 0 1 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop12x5 (hi : Raw.index H≤6) (hz3 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))=0) (hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) =
    ((1)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    ((4)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop12x6 (hi : Raw.index H≤6) (hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))=0) (hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))) =
    ((1)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) +
    ((4)*z^6) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop13x0 (hi : Raw.index H≤6) (hz12 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=32) (by decide) (by decide))
  have eq : (32:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) =
    ((12)*z^5) * T (iter 0 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
    ((-8)*z^0) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))) +
    ((-5)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
    ((2)*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((8)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) +
    ((12)*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
    ((24)*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
    ((-18)*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
    ((-1)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    ((-15)*z^2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((-1)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    ((6)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))) +
    ((2)*z^0) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H)))))) +
    ((-12)*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H)))))) +
    ((-6)*z^2) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
    ((28)*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((-26)*z^4) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
    ((4)*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    ((4)*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) + z^10 * ((2)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (3)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) := by
    rw [expand00033 α β hi,expand00003 α β hi,expand11111 α β hi,expand01113 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand11112 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00222 α β hi,expand00123 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop13x2 (hi : Raw.index H≤6) (hz10 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))=0) (hz11 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))=0) (hz12 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=40) (by decide) (by decide))
  have eq : (40:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) =
    ((-1)*z^6) * T (iter 0 0 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) +
    ((1)*z^6) * T (iter 0 1 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
    ((-15)*z^6) * T (iter 0 2 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop13x3 (hi : Raw.index H≤6) (hz9 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) =
    ((1)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop13x4 (hi : Raw.index H≤6) (hz7 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
    ((1)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop13x5 (hi : Raw.index H≤6) (hz7 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) =
    ((1)*z^6) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop13x6 (hi : Raw.index H≤6) (hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) =
    ((1)*z^6) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop14x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T ((pd 1 (pd 1 (pd 2 (pd 2 H))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^4 * T ((pd 1 (pd 1 (pd 2 (pd 2 H)))))) =
    ((-6)*z^0) * (pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
    ((-4)*z^0) * (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((3)*z^2) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((24)*z^1) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((24)*z^1) * (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
    ((-12)*z^2) * (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
    ((-4)*z^0) * (pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
    ((-24)*z^0) * (pd 0 (pd 1 (pd 2 (pd 3 (T H))))) +
    ((-8)*z^3) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((-12)*z^2) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    ((6)*z^4) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    ((24)*z^1) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    ((-12)*z^2) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) + z^10 * ((1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [expand0033 α β hi,expand1113 α β hi,expand1111 α β hi,expand0113 α β hi,expand0023 α β hi,expand0013 α β hi,expand0222 α β hi,expand0123 α β hi,expand0111 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi,expand0112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop14x4 (hi : Raw.index H≤6) (hz8 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))=0) (hz9 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0) (hz10 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))=0) (hz11 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=30) (by decide) (by decide))
  have eq : (30:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) =
    ((3)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    ((-80)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) +
    ((-5)*z^7) * T (iter 0 1 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) +
    ((2)*z^7) * T (iter 0 2 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop14x5 (hi : Raw.index H≤6) (hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) =
    ((1)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop14x6 (hi : Raw.index H≤6) (hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) =
    ((1)*z^7) * T (iter 0 0 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop14x7 (hi : Raw.index H≤6) (hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))) =
    ((1)*z^7) * T (iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
theorem wideFifteenRaiseDrop15x0 (hi : Raw.index H≤6) (hz11 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))=0) (hz12 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0) (hz13 : ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))=0) (hz14 : ((pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=1260) (by decide) (by decide))
  have eq : (1260:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) =
    ((-3)*z^5) * T (iter 0 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
    ((70)*z^5) * T (iter 0 1 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
    ((280)*z^5) * T (iter 0 1 ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) +
    ((350)*z^5) * T (iter 0 2 ((pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
    ((-2)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((3)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))) +
    ((-70)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
    ((90)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    ((-8)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-60)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((-16)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((25)*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((35)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
    ((-10)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) + z^9 * ((13)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (30)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (20)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (-12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000003 α β hi,expand000000 α β hi,expand000023 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000022 α β hi,expand000011 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
theorem wideFifteenRaiseDrop16x0 (hi : Raw.index H≤6) (hz10 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))=0) (hz11 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))=0) (hz12 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0) (hz14 : ((pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=2772) (by decide) (by decide))
  have eq : (2772:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) =
    ((-35)*z^6) * T (iter 0 0 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) +
    ((14)*z^6) * T (iter 0 1 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
    ((175)*z^6) * T (iter 0 2 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
    ((770)*z^6) * T (iter 0 3 ((pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
    ((-49)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((15)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
    ((-154)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
    ((336)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    ((-35)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((-210)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    ((-35)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((77)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    ((-70)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
    ((105)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) + z^10 * ((20)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (49)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (-28)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000023 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000022 α β hi,expand0000011 α β hi,expand0001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)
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
def ratesFifteenRaise : List Rate := [
  ⟨1664381, 9, 1831930, 10⟩]

def tableFifteenRaise : List Dual := [
  ⟨0, 1, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 7, 8, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 7, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0⟩⟩,
  ⟨0, 2, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 1, 0, 0⟩⟩,
  ⟨0, 1, 4, 5, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 3, 5, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 2, 10, 10, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 8, 10, ⟨0, 0, 2, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 2, 0, 1, 0, 0⟩⟩,
  ⟨1, 1, 7, 7, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 3, 0, 0⟩⟩,
  ⟨0, 4, 17, 18, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 4, 15, 15, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 5, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 2, 0, 0⟩⟩,
  ⟨1, 0, 2, 4, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0⟩⟩,
  ⟨1, 5, 27, 27, ⟨0, 0, 0, 0⟩, ⟨0, 5, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 7, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 2, 4, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 7, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 7, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 7, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 6, ⟨0, 6, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 8, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨5, 3, 37, 37, ⟨0, 0, 0, 0⟩, ⟨1, 4, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 2, 10, 12, ⟨0, 0, 2, 0⟩, ⟨1, 1, 0, 0⟩, ⟨0, 0, 0, 3, 0, 0⟩⟩,
  ⟨2, 4, 24, 24, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 1, 7, 7, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 5, 0, 0⟩⟩,
  ⟨0, 2, 8, 10, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 6, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 5, 31, 31, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 12, 70, 70, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨8, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 4, 18, 18, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 3, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0⟩⟩,
  ⟨6, 6, 50, 50, ⟨0, 0, 0, 0⟩, ⟨2, 7, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 4, 18, 18, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 4, 18, 30, ⟨0, 12, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 5, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 6, 40, 40, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 12, 64, 64, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨6, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 3, 12, 12, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0, 0, 0⟩⟩,
  ⟨13, 12, 92, 92, ⟨0, 0, 0, 0⟩, ⟨3, 14, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 6, 22, 40, ⟨0, 18, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 8, 48, 48, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 14, 68, 68, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨6, 0, 0, 0, 0, 0⟩⟩,
  ⟨5, 4, 28, 28, ⟨0, 0, 0, 0⟩, ⟨1, 6, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 11, 39, 60, ⟨0, 21, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨33, 4, 128, 128, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨28, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 10, 54, 54, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 31, 134, 134, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨11, 0, 0, 0, 0, 0⟩⟩,
  ⟨3, 13, 49, 67, ⟨0, 18, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 12, 58, 58, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨15, 76, 326, 326, ⟨0, 0, 0, 0⟩, ⟨5, 0, 0, 0⟩, ⟨26, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 14, 60, 60, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨3, 14, 60, 60, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 8, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 2, 12, 12, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 4, 0, 7, 0, 0⟩⟩,
  ⟨0, 2, 8, 10, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 1, 5, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 0, 10, 10, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 8, 10, ⟨0, 2, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 2, 4, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 2, 14, 14, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 7, 23, 32, ⟨0, 9, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨4, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 5, 28, 28, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 8, ⟨3, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 2, 4, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 4, 18, 18, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 4, 7, ⟨3, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 3, 4, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 5, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 8, ⟨4, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 8, ⟨5, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 8, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 1, 8, ⟨7, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 7, ⟨7, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩]

theorem checkFifteenRaise : checkList 7 8 3 4 ratesFifteenRaise (shapes 9) tableFifteenRaise = true := by decide +kernel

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

theorem Trace.wideFifteenRaise (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree≤11) (hs : topSlope H≤15)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hq9 : (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) < 1673444)
    (hq10 : (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) < 1842000)
    : (∀ i, lineX (grid ρ i)^(min (μ i) 9 - 5) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 4 (pd 3 (pd 3 H)))) ∧
      (∀ i, lineX (grid ρ i)^(min (μ i) 10 - 6) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 5 (pd 3 (pd 3 H)))) := by
  have hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 H)))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 H))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 H)
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 2 H)))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 2 H))
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 2 H)
    have ht10 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) 11 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=9) ((((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 8 0 (by decide) (μ:=μ)
      (fun i => wideFifteenRaiseDrop2x0 _ _ hu.le hz0 hz1 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFifteenRaiseDrop2x0 _ _ hu.le hz0 hz1 (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        omega)
    have ht := τ.tight
    omega
  have hz3 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 10 8 0 (by decide) (μ:=μ)
      (fun i => wideFifteenRaiseDrop3x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFifteenRaiseDrop3x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop3x1 _ _ hu.le hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 10 8 0 (by decide) (μ:=μ)
      (fun i => wideFifteenRaiseDrop4x0 _ _ hu.le hz0 hz3 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFifteenRaiseDrop4x0 _ _ hu.le hz0 hz3 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop4x1 _ _ hu.le hz0 hz1 hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz5 : ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideFifteenRaiseDrop5x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFifteenRaiseDrop5x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop5x1 _ _ hu.le hz0 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop5x2 _ _ hu.le hz0 (hp i).divides)
    have ht := τ.tight
    omega
  have hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideFifteenRaiseDrop6x0 _ _ hu.le hz5 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFifteenRaiseDrop6x0 _ _ hu.le hz5 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop6x1 _ _ hu.le hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop6x2 _ _ hu.le hz4 (hp i).divides)
    have ht := τ.tight
    omega
  have hz7 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideFifteenRaiseDrop7x0 _ _ hu.le hz5 hz6 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFifteenRaiseDrop7x0 _ _ hu.le hz5 hz6 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop7x1 _ _ hu.le hz0 hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop7x2 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz8 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0)).plus ((HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0)).times 5))
    have hv := τ.collectWide g hh hu hx hn 10 7 0 (by decide) (μ:=μ)
      (fun i => wideFifteenRaiseDrop8x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFifteenRaiseDrop8x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop8x1 _ _ hu.le hz5 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop8x2 _ _ hu.le hz0 hz3 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop8x3 _ _ hu.le hz0 hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz9 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 10 7 0 (by decide) (μ:=μ)
      (fun i => wideFifteenRaiseDrop9x0 _ _ hu.le hz8 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFifteenRaiseDrop9x0 _ _ hu.le hz8 (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop9x1 _ _ hu.le hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop9x2 _ _ hu.le hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop9x3 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz10 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 15)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0)).times 30))
    have hv := τ.collectWide g hh hu hx hn 9 6 0 (by decide) (μ:=μ)
      (fun i => wideFifteenRaiseDrop10x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFifteenRaiseDrop10x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop10x1 _ _ hu.le hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop10x2 _ _ hu.le hz5 hz6 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop10x3 _ _ hu.le hz0 hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop10x4 _ _ hu.le hz0 hz1 hz4 (hp i).divides)
    have ht := τ.tight
    omega
  have hz11 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) 6 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=4) (((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0)).times 30)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0)).times 90)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0)).times 40))
    have hv := τ.collectWide g hh hu hx hn 9 5 2 (by decide) (μ:=μ)
      (fun i => wideFifteenRaiseDrop11x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFifteenRaiseDrop11x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 6≤t
        · have he : iter 0 6 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤5 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop11x3 _ _ hu.le hz5 hz6 hz7 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop11x4 _ _ hu.le hz0 hz3 hz4 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop11x5 _ _ hu.le hz0 hz1 hz2 hz4 (hp i).divides)
    have ht := τ.tight
    omega
  have hz12 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0)).times 4))
    have hv := τ.collectWide g hh hu hx hn 10 5 1 (by decide) (μ:=μ)
      (fun i => wideFifteenRaiseDrop12x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFifteenRaiseDrop12x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop12x2 _ _ hu.le hz10 hz11 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop12x3 _ _ hu.le hz9 hz10 hz11 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop12x4 _ _ hu.le hz5 hz6 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop12x5 _ _ hu.le hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop12x6 _ _ hu.le hz1 hz4 (hp i).divides)
    have ht := τ.tight
    omega
  have hz13 : ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 10 5 1 (by decide) (μ:=μ)
      (fun i => wideFifteenRaiseDrop13x0 _ _ hu.le hz12 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFifteenRaiseDrop13x0 _ _ hu.le hz12 (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop13x2 _ _ hu.le hz10 hz11 hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop13x3 _ _ hu.le hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop13x4 _ _ hu.le hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop13x5 _ _ hu.le hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop13x6 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz14 : ((pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 2 (pd 2 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1))
    have hv := τ.collectWide g hh hu hx hn 10 4 3 (by decide) (μ:=μ)
      (fun i => wideFifteenRaiseDrop14x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFifteenRaiseDrop14x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 8≤t
        · have he : iter 0 8 ((pd 1 (pd 1 (pd 2 (pd 2 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤7 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop14x4 _ _ hu.le hz8 hz9 hz10 hz11 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop14x5 _ _ hu.le hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop14x6 _ _ hu.le hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFifteenRaiseDrop14x7 _ _ hu.le hz4 (hp i).divides)
    have ht := τ.tight
    omega
  exact ⟨fun i => wideFifteenRaiseDrop15x0 _ _ hu.le hz11 hz12 hz13 hz14 (hp i).divides, fun i => wideFifteenRaiseDrop16x0 _ _ hu.le hz10 hz11 hz12 hz14 (hp i).divides⟩

open Aster71.Fibre Aster71.Fibre.Ledger

theorem Trace.fibreFifteenRaise (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 11) (hs : topSlope H ≤ 15)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1673444 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1842000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hx,hy⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 9) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb'⟩ := τ.wideFifteenRaise g hh hu (by omega) hs hp (by omega) (by omega)
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 3) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 8) (p := 4) hu (by omega) hp hb')
  have hr := M.totals.claim h0 ca cb checkFifteenRaise M.key
    (s := ⟨1664381,9,1831930,10⟩) (by simp [ratesFifteenRaise])
  change 1664381+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
    1831930+10*D.natDegree ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H at hr
  omega


end Aster71.Swell
end
end SpotBalance
end
