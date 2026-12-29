import ProximityPrize.SubmissionLower.Linear789
import ProximityPrize.SubmissionLower.LBudget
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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
/- Independent order-six derivative estimates -/
namespace LineEight
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α

theorem plus1_123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 1-0) ∣ T (pd 1 (pd 2 (pd 3 H))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 1)) h
  apply cancel_line (m:=min m 1) (w:=0)
  apply strip_unit (small_unit (n:=12) (by decide) (by decide))
  have eq : (12:Form k) * (z^0 * T (pd 1 (pd 2 (pd 3 H)))) =
    ((-1)*z^0) * (pd 0 (pd 1 (pd 2 (T H)))) +
    z^1 * ((-12)*z^0*T (pd 0 (pd 2 (pd 3 H))) +
    (6)*z^1*T (pd 0 (pd 1 (pd 3 H))) +
    (-2)*z^2*T (pd 0 (pd 1 (pd 2 H))) +
    (6)*z^2*T (pd 0 (pd 0 (pd 3 H))) +
    (-2)*z^3*T (pd 0 (pd 0 (pd 2 H))) +
    (1)*z^4*T (pd 0 (pd 0 (pd 1 H))) +
    (1)*z^5*T (pd 0 (pd 0 (pd 0 H)))) := by
    rw [sharedJet012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 1)) _))

theorem plus3_123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 3-1) ∣ T (pd 1 (pd 2 (pd 3 H))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
  apply cancel_line (m:=min m 3) (w:=1)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^1 * T (pd 1 (pd 2 (pd 3 H)))) =
    ((1)*z^0) * (pd 1 (pd 1 (pd 2 (T H)))) +
    ((-2)*z^1) * (pd 0 (pd 1 (pd 2 (T H)))) +
    z^3 * ((-4)*z^0*T (pd 0 (pd 2 (pd 2 H))) +
    (12)*z^0*T (pd 0 (pd 1 (pd 3 H))) +
    (-4)*z^1*T (pd 0 (pd 1 (pd 2 H))) +
    (6)*z^1*T (pd 0 (pd 0 (pd 3 H))) +
    (2)*z^3*T (pd 0 (pd 0 (pd 1 H))) +
    (1)*z^4*T (pd 0 (pd 0 (pd 0 H)))) := by
    rw [sharedJet112 α β hi ht,sharedJet012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))

theorem plus5_123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 5-2) ∣ T (pd 1 (pd 2 (pd 3 H))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
  apply cancel_line (m:=min m 5) (w:=2)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^2 * T (pd 1 (pd 2 (pd 3 H)))) =
    ((2)*z^0) * (pd 0 (pd 2 (pd 3 (T H)))) +
    ((1)*z^0) * (pd 1 (pd 2 (pd 2 (T H)))) +
    ((-2)*z^2) * (pd 0 (pd 1 (pd 2 (T H)))) +
    z^5 * ((-4)*z^0*T (pd 0 (pd 1 (pd 2 H))) +
    (-12)*z^0*T (pd 0 (pd 0 (pd 3 H))) +
    (-2)*z^1*T (pd 0 (pd 0 (pd 2 H))) +
    (-1)*z^3*T (pd 0 (pd 0 (pd 0 H)))) := by
    rw [sharedJet023 α β hi ht,sharedJet122 α β hi ht,sharedJet012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 3 h₀))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))

theorem plus10_123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 10-3) ∣ T (pd 1 (pd 2 (pd 3 H))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=3)
  apply strip_unit (small_unit (n:=12) (by decide) (by decide))
  have eq : (12:Form k) * (z^3 * T (pd 1 (pd 2 (pd 3 H)))) =
    ((-1)*z^0) * (pd 0 (pd 3 (pd 3 (T H)))) +
    ((-1)*z^1) * (pd 1 (pd 1 (pd 3 (T H)))) +
    ((1)*z^0) * (pd 1 (pd 2 (pd 3 (T H)))) +
    ((1)*z^1) * (pd 0 (pd 2 (pd 3 (T H)))) +
    ((-1)*z^1) * (pd 1 (pd 2 (pd 2 (T H)))) +
    ((1)*z^2) * (pd 0 (pd 1 (pd 3 (T H)))) +
    ((1)*z^2) * (pd 1 (pd 1 (pd 2 (T H)))) +
    ((-1)*z^3) * (pd 0 (pd 1 (pd 2 (T H)))) := by
    rw [sharedJet033 α β hi,sharedJet113 α β hi,sharedJet123 α β hi ht,sharedJet023 α β hi ht,sharedJet122 α β hi ht,sharedJet013 α β hi,sharedJet112 α β hi ht,sharedJet012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 3 (partial_local 3 h₀))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 3 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 h₀))) _))

theorem plus2_0123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 2-1) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 2)) h
  apply cancel_line (m:=min m 2) (w:=1)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^1 * T (pd 0 (pd 1 (pd 2 (pd 3 H))))) =
    ((-1)*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) +
    z^2 * ((6)*z^0*T (pd 0 (pd 1 (pd 1 (pd 3 H)))) +
    (-2)*z^1*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
    (-12)*z^0*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
    (12)*z^1*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
    (-4)*z^2*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (1)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (-2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (2)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet0012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 2)) _))

theorem plus4_0123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
  apply cancel_line (m:=min m 4) (w:=2)
  apply strip_unit (small_unit (n:=288) (by decide) (by decide))
  have eq : (288:Form k) * (z^2 * T (pd 0 (pd 1 (pd 2 (pd 3 H))))) =
    ((1)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((12)*z^0) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    ((-4)*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((12)*z^0) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
    ((-24)*z^1) * (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) +
    z^4 * ((-48)*z^0*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
    (-24)*z^0*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (-72)*z^0*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
    (-72)*z^1*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (12)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (-72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (-16)*z^2*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (16)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (3)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet1111 α β hi,sharedJet0022 α β hi ht,sharedJet0111 α β hi,sharedJet0112 α β hi ht,sharedJet0012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))

theorem plus6_0123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 6-3) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
  apply cancel_line (m:=min m 6) (w:=3)
  apply strip_unit (small_unit (n:=72) (by decide) (by decide))
  have eq : (72:Form k) * (z^3 * T (pd 0 (pd 1 (pd 2 (pd 3 H))))) =
    ((-1)*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((2)*z^0) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    ((2)*z^2) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((3)*z^0) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    ((-6)*z^1) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
    z^6 * ((-6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (-12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (-2)*z^1*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (1)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 H))))) := by
    rw [sharedJet1111 α β hi,sharedJet1112 α β hi ht,sharedJet0111 α β hi,sharedJet0122 α β hi ht,sharedJet0112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))

theorem plus3_00123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 3-2) ∣ T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
  apply cancel_line (m:=min m 3) (w:=2)
  apply strip_unit (small_unit (n:=144) (by decide) (by decide))
  have eq : (144:Form k) * (z^2 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) =
    ((1)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    ((-4)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
    z^3 * ((-8)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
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
    (3)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) := by
    rw [sharedJet00002 α β hi ht,sharedJet00012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))

theorem plus5_00123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
  apply cancel_line (m:=min m 5) (w:=3)
  apply strip_unit (small_unit (n:=144) (by decide) (by decide))
  have eq : (144:Form k) * (z^3 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) =
    ((1)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((8)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
    ((4)*z^0) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
    ((1)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    ((-4)*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((2)*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
    ((6)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) +
    ((-12)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
    z^5 * ((-1)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
    (-6)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (-8)*z^0*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (-24)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
    (8)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (-14)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (-18)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
    (8)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-15)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (-6)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) := by
    rw [sharedJet01111 α β hi,sharedJet00013 α β hi,sharedJet00022 α β hi ht,sharedJet00002 α β hi ht,sharedJet00111 α β hi,sharedJet00011 α β hi,sharedJet00112 α β hi ht,sharedJet00012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))

theorem plus4_000123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 4-3) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
  apply cancel_line (m:=min m 4) (w:=3)
  apply strip_unit (small_unit (n:=240) (by decide) (by decide))
  have eq : (240:Form k) * (z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) =
    ((2)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
    ((1)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((-5)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) +
    z^4 * ((-3)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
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
    (2)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) := by
    rw [sharedJet000002 α β hi ht,sharedJet000001 α β hi,sharedJet000012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))

theorem plus6_000123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
  apply cancel_line (m:=min m 6) (w:=4)
  apply strip_unit (small_unit (n:=480) (by decide) (by decide))
  have eq : (480:Form k) * (z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) =
    ((-4)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((10)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
    ((20)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    ((5)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((6)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
    ((-2)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((-20)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((15)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    ((-40)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) +
    ((20)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))) +
    z^6 * ((-5)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (-20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (-20)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (-60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
    (20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-35)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (-36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
    (16)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-30)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (-10)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) := by
    rw [sharedJet000003 α β hi,sharedJet000022 α β hi ht,sharedJet000013 α β hi,sharedJet001111 α β hi,sharedJet000002 α β hi ht,sharedJet000001 α β hi,sharedJet000111 α β hi,sharedJet000011 α β hi,sharedJet000012 α β hi ht,sharedJet000112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))

theorem plus5_0000123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 5-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
  apply cancel_line (m:=min m 5) (w:=4)
  apply strip_unit (small_unit (n:=360) (by decide) (by decide))
  have eq : (360:Form k) * (z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) =
    ((-5)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((3)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) +
    ((2)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((-6)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))) +
    z^5 * ((6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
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
    (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) := by
    rw [sharedJet0000003 α β hi,sharedJet0000002 α β hi ht,sharedJet0000001 α β hi,sharedJet0000012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))

theorem plus6_00000123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 6-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
  apply cancel_line (m:=min m 6) (w:=5)
  apply strip_unit (small_unit (n:=504) (by decide) (by decide))
  have eq : (504:Form k) * (z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) =
    ((-6)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((4)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
    ((3)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((-7)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))) +
    z^6 * ((21)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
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
    (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) := by
    rw [sharedJet00000003 α β hi,sharedJet00000002 α β hi ht,sharedJet00000001 α β hi,sharedJet00000012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))

theorem plus1_222 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 1-0) ∣ T (pd 2 (pd 2 (pd 2 H))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 1)) h
  apply cancel_line (m:=min m 1) (w:=0)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^0 * T (pd 2 (pd 2 (pd 2 H)))) =
    ((-1)*z^0) * (pd 1 (pd 1 (pd 1 (T H)))) +
    z^1 * ((12)*z^1*T (pd 0 (pd 2 (pd 2 H))) +
    (-6)*z^3*T (pd 0 (pd 0 (pd 2 H))) +
    (1)*z^5*T (pd 0 (pd 0 (pd 0 H)))) := by
    rw [sharedJet111 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 1)) _))

theorem plus3_222 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 3-1) ∣ T (pd 2 (pd 2 (pd 2 H))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
  apply cancel_line (m:=min m 3) (w:=1)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^1 * T (pd 2 (pd 2 (pd 2 H)))) =
    ((-1)*z^1) * (pd 1 (pd 1 (pd 1 (T H)))) +
    z^3 * ((12)*z^0*T (pd 0 (pd 2 (pd 2 H))) +
    (-6)*z^2*T (pd 0 (pd 0 (pd 2 H))) +
    (1)*z^4*T (pd 0 (pd 0 (pd 0 H)))) := by
    rw [sharedJet111 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))

theorem plus5_222 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 5-2) ∣ T (pd 2 (pd 2 (pd 2 H))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
  apply cancel_line (m:=min m 5) (w:=2)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^2 * T (pd 2 (pd 2 (pd 2 H)))) =
    ((3)*z^0) * (pd 1 (pd 1 (pd 3 (T H)))) +
    ((-1)*z^2) * (pd 1 (pd 1 (pd 1 (T H)))) +
    z^5 * ((6)*z^1*T (pd 0 (pd 0 (pd 2 H))) +
    (-2)*z^3*T (pd 0 (pd 0 (pd 0 H)))) := by
    rw [sharedJet113 α β hi,sharedJet111 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 3 h₀))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))

theorem plus10_222 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 10-3) ∣ T (pd 2 (pd 2 (pd 2 H))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=3)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^3 * T (pd 2 (pd 2 (pd 2 H)))) =
    ((1)*z^0) * (pd 2 (pd 2 (pd 2 (T H)))) +
    ((-3)*z^1) * (pd 1 (pd 2 (pd 2 (T H)))) +
    ((-1)*z^3) * (pd 1 (pd 1 (pd 1 (T H)))) +
    ((3)*z^2) * (pd 1 (pd 1 (pd 2 (T H)))) := by
    rw [sharedJet222 α β hi ht,sharedJet122 α β hi ht,sharedJet111 α β hi,sharedJet112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 (partial_local 2 h₀))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h₀))) _))

theorem plus2_0222 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 2-1) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 2)) h
  apply cancel_line (m:=min m 2) (w:=1)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^1 * T (pd 0 (pd 2 (pd 2 (pd 2 H))))) =
    ((-1)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    z^2 * ((12)*z^0*T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
    (12)*z^1*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (-6)*z^2*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (-6)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet0111 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 2)) _))

theorem plus4_0222 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
  apply cancel_line (m:=min m 4) (w:=2)
  apply strip_unit (small_unit (n:=32) (by decide) (by decide))
  have eq : (32:Form k) * (z^2 * T (pd 0 (pd 2 (pd 2 (pd 2 H))))) =
    ((-1)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    z^4 * ((24)*z^0*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (-8)*z^2*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet1111 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))

theorem plus6_0222 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 6-3) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
  apply cancel_line (m:=min m 6) (w:=3)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^3 * T (pd 0 (pd 2 (pd 2 (pd 2 H))))) =
    ((3)*z^0) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((-1)*z^2) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    z^6 * ((6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (6)*z^1*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (-2)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (-2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet0113 α β hi,sharedJet0111 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))

theorem plus10_0222 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^4 * T (pd 0 (pd 2 (pd 2 (pd 2 H))))) =
    ((1)*z^0) * (pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
    ((-1)*z^3) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((-3)*z^1) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    ((3)*z^2) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) := by
    rw [sharedJet0222 α β hi ht,sharedJet0111 α β hi,sharedJet0122 α β hi ht,sharedJet0112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _))

theorem plus3_00222 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 3-2) ∣ T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
  apply cancel_line (m:=min m 3) (w:=2)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^2 * T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) =
    ((-1)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((1)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
    z^3 * ((4)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
    (12)*z^0*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
    (6)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    (-1)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (8)*z^1*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (-2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (-2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) := by
    rw [sharedJet00111 α β hi,sharedJet00011 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))

theorem plus5_00222 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
  apply cancel_line (m:=min m 5) (w:=3)
  apply strip_unit (small_unit (n:=16) (by decide) (by decide))
  have eq : (16:Form k) * (z^3 * T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) =
    ((-1)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((4)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
    ((2)*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((-2)*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
    z^5 * ((12)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    (-2)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (8)*z^0*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (16)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (-8)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (4)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-9)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (-3)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) := by
    rw [sharedJet01111 α β hi,sharedJet00013 α β hi,sharedJet00111 α β hi,sharedJet00011 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))

theorem plus4_000222 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 4-3) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
  apply cancel_line (m:=min m 4) (w:=3)
  apply strip_unit (small_unit (n:=80) (by decide) (by decide))
  have eq : (80:Form k) * (z^3 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) =
    ((-6)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((-10)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((15)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    z^4 * ((6)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (60)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
    (15)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (120)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
    (60)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (10)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (60)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (-12)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) := by
    rw [sharedJet000001 α β hi,sharedJet000111 α β hi,sharedJet000011 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))

theorem plus6_000222 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
  apply cancel_line (m:=min m 6) (w:=4)
  apply strip_unit (small_unit (n:=160) (by decide) (by decide))
  have eq : (160:Form k) * (z^4 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) =
    ((-12)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((30)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    ((-15)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((12)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((40)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-45)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    z^6 * ((15)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (120)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (120)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-15)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (24)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-30)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (-10)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) := by
    rw [sharedJet000003 α β hi,sharedJet000013 α β hi,sharedJet001111 α β hi,sharedJet000001 α β hi,sharedJet000111 α β hi,sharedJet000011 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))

theorem plus5_0000222 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 5-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
  apply cancel_line (m:=min m 5) (w:=4)
  apply strip_unit (small_unit (n:=40) (by decide) (by decide))
  have eq : (40:Form k) * (z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) =
    ((5)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((-5)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((-5)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((9)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
    z^5 * ((-9)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (40)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (-40)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
    (30)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
    (-70)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
    (-60)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (-4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-25)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (-4)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) := by
    rw [sharedJet0000003 α β hi,sharedJet0000001 α β hi,sharedJet0000111 α β hi,sharedJet0000011 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))

theorem plus6_00000222 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 6-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
  apply cancel_line (m:=min m 6) (w:=5)
  apply strip_unit (small_unit (n:=56) (by decide) (by decide))
  have eq : (56:Form k) * (z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) =
    ((7)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((-9)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((-7)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((14)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
    z^6 * ((-35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (70)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-105)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
    (42)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-140)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (28)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
    (-98)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (-4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-35)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (-5)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) := by
    rw [sharedJet00000003 α β hi,sharedJet00000001 α β hi,sharedJet00000111 α β hi,sharedJet00000011 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))

theorem plus2_1113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 2-1) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 2)) h
  apply cancel_line (m:=min m 2) (w:=1)
  apply strip_unit (small_unit (n:=6) (by decide) (by decide))
  have eq : (6:Form k) * (z^1 * T (pd 1 (pd 1 (pd 1 (pd 3 H))))) =
    ((1)*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
    z^2 * ((-18)*z^0*T (pd 0 (pd 1 (pd 1 (pd 3 H)))) +
    (-1)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
    (-18)*z^1*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
    (-3)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (-3)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet0002 α β hi ht]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 2)) _))

theorem plus4_1113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
  apply cancel_line (m:=min m 4) (w:=2)
  apply strip_unit (small_unit (n:=12) (by decide) (by decide))
  have eq : (12:Form k) * (z^2 * T (pd 1 (pd 1 (pd 1 (pd 3 H))))) =
    ((-3)*z^0) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    ((2)*z^2) * (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
    z^4 * ((-2)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
    (36)*z^0*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
    (-3)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet0022 α β hi ht,sharedJet0002 α β hi ht]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))

theorem plus6_1113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-3) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
  apply cancel_line (m:=min m 6) (w:=3)
  apply strip_unit (small_unit (n:=12) (by decide) (by decide))
  have eq : (12:Form k) * (z^3 * T (pd 1 (pd 1 (pd 1 (pd 3 H))))) =
    ((1)*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((-6)*z^0) * (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
    ((-2)*z^0) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    ((3)*z^0) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    ((2)*z^3) * (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
    z^6 * ((-2)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
    (6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (2)*z^1*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (3)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet1111 α β hi,sharedJet0023 α β hi ht,sharedJet1112 α β hi ht,sharedJet0122 α β hi ht,sharedJet0002 α β hi ht]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))

theorem plus3_01113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 3-2) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
  apply cancel_line (m:=min m 3) (w:=2)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^2 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) =
    ((1)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    z^3 * ((-1)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
    (-36)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
    (-4)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (-24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
    (-6)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
    (-4)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) := by
    rw [sharedJet00002 α β hi ht]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))

theorem plus5_01113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
  apply cancel_line (m:=min m 5) (w:=3)
  apply strip_unit (small_unit (n:=12) (by decide) (by decide))
  have eq : (12:Form k) * (z^3 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) =
    ((-1)*z^0) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
    ((1)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    z^5 * ((-1)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
    (-3)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
    (-3)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (6)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
    (-1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) := by
    rw [sharedJet00022 α β hi ht,sharedJet00002 α β hi ht]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))

theorem plus4_001113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 4-3) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
  apply cancel_line (m:=min m 4) (w:=3)
  apply strip_unit (small_unit (n:=60) (by decide) (by decide))
  have eq : (60:Form k) * (z^3 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) =
    ((1)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
    z^4 * ((-1)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (-5)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (-60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
    (-10)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (-30)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
    (-10)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
    (-5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) := by
    rw [sharedJet000002 α β hi ht]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))

theorem plus6_001113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
  apply cancel_line (m:=min m 6) (w:=4)
  apply strip_unit (small_unit (n:=120) (by decide) (by decide))
  have eq : (120:Form k) * (z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) =
    ((-6)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((-5)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
    ((6)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
    z^6 * ((5)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (60)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
    (30)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
    (20)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) := by
    rw [sharedJet000003 α β hi,sharedJet000022 α β hi ht,sharedJet000002 α β hi ht]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))

theorem plus5_0001113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 5-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
  apply cancel_line (m:=min m 5) (w:=4)
  apply strip_unit (small_unit (n:=120) (by decide) (by decide))
  have eq : (120:Form k) * (z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) =
    ((-1)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((1)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) +
    z^5 * ((-90)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
    (-36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
    (-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) := by
    rw [sharedJet0000003 α β hi,sharedJet0000002 α β hi ht]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))

theorem plus6_00001113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
  apply cancel_line (m:=min m 6) (w:=5)
  apply strip_unit (small_unit (n:=210) (by decide) (by decide))
  have eq : (210:Form k) * (z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) =
    ((-1)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((1)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
    z^6 * ((-126)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
    (-42)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
    (-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) := by
    rw [sharedJet00000003 α β hi,sharedJet00000002 α β hi ht]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))

theorem plus2_1122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 2-1) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 2)) h
  apply cancel_line (m:=min m 2) (w:=1)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^1 * T (pd 1 (pd 1 (pd 2 (pd 2 H))))) =
    ((1)*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    z^2 * ((-8)*z^0*T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
    (4)*z^1*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
    (-4)*z^1*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (8)*z^2*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (-1)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (-2)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet0011 α β hi]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 2)) _))

theorem plus4_1122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
  apply cancel_line (m:=min m 4) (w:=2)
  apply strip_unit (small_unit (n:=12) (by decide) (by decide))
  have eq : (12:Form k) * (z^2 * T (pd 1 (pd 1 (pd 2 (pd 2 H))))) =
    ((-2)*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((3)*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    z^4 * ((12)*z^0*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
    (12)*z^0*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (12)*z^1*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (-3)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (-4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (-1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet0111 α β hi,sharedJet0011 α β hi]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))

theorem plus6_1122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-3) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
  apply cancel_line (m:=min m 6) (w:=3)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^3 * T (pd 1 (pd 1 (pd 2 (pd 2 H))))) =
    ((1)*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((-12)*z^0) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((-12)*z^1) * (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
    ((6)*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    z^6 * ((-48)*z^0*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (6)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (-40)*z^1*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (24)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (17)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [sharedJet1111 α β hi,sharedJet0113 α β hi,sharedJet0013 α β hi,sharedJet0011 α β hi]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))

theorem plus3_01122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 3-2) ∣ T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
  apply cancel_line (m:=min m 3) (w:=2)
  apply strip_unit (small_unit (n:=12) (by decide) (by decide))
  have eq : (12:Form k) * (z^2 * T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) =
    ((1)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    z^3 * ((-24)*z^0*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
    (6)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    (-12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (12)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (-1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (6)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-2)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) := by
    rw [sharedJet00111 α β hi]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))

theorem plus5_01122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
  apply cancel_line (m:=min m 5) (w:=3)
  apply strip_unit (small_unit (n:=12) (by decide) (by decide))
  have eq : (12:Form k) * (z^3 * T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) =
    ((-1)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    ((1)*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    z^5 * ((6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (4)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (-1)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (-2)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) := by
    rw [sharedJet01111 α β hi,sharedJet00111 α β hi]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))

theorem plus4_001122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 4-3) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
  apply cancel_line (m:=min m 4) (w:=3)
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  have eq : (36:Form k) * (z^3 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) =
    ((1)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
    z^4 * ((6)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
    (-36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
    (18)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (-1)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (-12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (18)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-3)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (6)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-3)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) := by
    rw [sharedJet000111 α β hi]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))

theorem plus6_001122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
  apply cancel_line (m:=min m 6) (w:=4)
  apply strip_unit (small_unit (n:=360) (by decide) (by decide))
  have eq : (360:Form k) * (z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) =
    ((-6)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((-30)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    ((-15)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((6)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((20)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
    z^6 * ((30)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (100)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (120)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (-60)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (135)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (-48)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (90)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (25)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) := by
    rw [sharedJet000003 α β hi,sharedJet000013 α β hi,sharedJet001111 α β hi,sharedJet000001 α β hi,sharedJet000111 α β hi]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))

theorem plus5_0001122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 5-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
  apply cancel_line (m:=min m 5) (w:=4)
  apply strip_unit (small_unit (n:=360) (by decide) (by decide))
  have eq : (360:Form k) * (z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) =
    ((1)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((-1)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((5)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    z^5 * ((80)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (-5)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (-240)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
    (150)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
    (-20)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (-60)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
    (108)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
    (-30)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (28)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-20)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (-5)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) := by
    rw [sharedJet0000003 α β hi,sharedJet0000001 α β hi,sharedJet0000111 α β hi]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))

theorem plus10_0001122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=840) (by decide) (by decide))
  have eq : (840:Form k) * (z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) =
    ((-21)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((-2)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
    ((-168)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
    ((21)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((294)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    ((252)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    ((-70)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((35)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((-105)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    ((-35)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((-210)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))))) +
    ((-420)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))) +
    ((420)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))) +
    z^10 * ((21)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (28)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (9)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) := by
    rw [sharedJet0000003 α β hi,sharedJet0000000 α β hi,sharedJet0000023 α β hi ht,sharedJet0011111 α β hi,sharedJet0000022 α β hi ht,sharedJet0000013 α β hi,sharedJet0001111 α β hi,sharedJet0000001 α β hi,sharedJet0000113 α β hi,sharedJet0000111 α β hi,sharedJet0000122 α β hi ht,sharedJet0000012 α β hi ht,sharedJet0000112 α β hi ht]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))

theorem plus6_00001122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
  apply cancel_line (m:=min m 6) (w:=5)
  apply strip_unit (small_unit (n:=840) (by decide) (by decide))
  have eq : (840:Form k) * (z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) =
    ((3)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((-3)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((7)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    z^6 * ((-7)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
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
    (-7)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) := by
    rw [sharedJet00000003 α β hi,sharedJet00000001 α β hi,sharedJet00000111 α β hi]
    try simp only [h222,h123,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))

theorem plus10_0011112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=20) (by decide) (by decide))
  have eq : (20:Form k) * (z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) =
    ((5)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((8)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
    ((1)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((-4)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    ((-24)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    ((-5)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((15)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    ((-15)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((20)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
    z^10 * ((-1)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (2)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-2)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (-1)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) := by
    rw [sharedJet0000003 α β hi,sharedJet0000023 α β hi ht,sharedJet0011111 α β hi,sharedJet0000022 α β hi ht,sharedJet0000013 α β hi,sharedJet0000001 α β hi,sharedJet0000113 α β hi,sharedJet0000111 α β hi,sharedJet0000011 α β hi]
    try simp only [h222,h123,h1113,h1122,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))

theorem plus10_000011112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=2520) (by decide) (by decide))
  have eq : (2520:Form k) * (z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) =
    ((-270)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((55)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) +
    ((144)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))))) +
    ((756)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))))) +
    ((360)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))))) +
    ((-810)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) +
    ((378)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
    ((2268)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
    ((-1848)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
    ((-2016)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))))) +
    ((1008)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))))) +
    z^10 * ((84)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (144)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (-216)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
    (108)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (-45)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (-25)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) := by
    rw [sharedJet000000003 α β hi,sharedJet000000000 α β hi,sharedJet000000022 α β hi ht,sharedJet000000002 α β hi ht,sharedJet000000013 α β hi,sharedJet000000001 α β hi,sharedJet000001111 α β hi,sharedJet000000011 α β hi,sharedJet000000111 α β hi,sharedJet000000012 α β hi ht,sharedJet000000112 α β hi ht]
    try simp only [h222,h123,h1113,h1122,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))

theorem plus10_0111111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=14) (by decide) (by decide))
  have eq : (14:Form k) * (z^6 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) =
    ((-21)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    ((10)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
    ((-84)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
    ((-21)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((42)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    ((168)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    ((70)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    ((-35)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    ((-105)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    ((-35)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    z^10 * ((21)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (-14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (28)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (11)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) := by
    rw [sharedJet0000003 α β hi,sharedJet0000000 α β hi,sharedJet0000023 α β hi ht,sharedJet0011111 α β hi,sharedJet0000022 α β hi ht,sharedJet0000013 α β hi,sharedJet0001111 α β hi,sharedJet0000001 α β hi,sharedJet0000113 α β hi,sharedJet0000111 α β hi]
    try simp only [h222,h123,h1113,h1122,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))

theorem plus10_000111111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=56) (by decide) (by decide))
  have eq : (56:Form k) * (z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) =
    ((54)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) +
    ((5)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) +
    ((-24)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))))) +
    ((-126)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))))) +
    ((-72)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))))) +
    ((60)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) +
    ((-42)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
    ((-252)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
    ((224)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
    ((336)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))))) +
    ((-168)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))))) +
    z^10 * ((-28)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-48)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (-12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
    (-24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (9)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (5)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) := by
    rw [sharedJet000000003 α β hi,sharedJet000000000 α β hi,sharedJet000000022 α β hi ht,sharedJet000000002 α β hi ht,sharedJet000000013 α β hi,sharedJet000000001 α β hi,sharedJet000001111 α β hi,sharedJet000000011 α β hi,sharedJet000000111 α β hi,sharedJet000000012 α β hi ht,sharedJet000000112 α β hi ht]
    try simp only [h222,h123,h1113,h1122,map_zero,zero_mul,mul_zero,add_zero,zero_add]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _))

end LineEight

namespace LowRows
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
private theorem flip10 (F : Form k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
private theorem flip20 (F : Form k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
private theorem flip21 (F : Form k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
private theorem flip30 (F : Form k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
private theorem flip31 (F : Form k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
private theorem flip32 (F : Form k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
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
private theorem die223 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) (by decide))
-- Digits read from left to right, outermost derivative first.
local notation "D0" x:max => pd 0 x
local notation "D1" x:max => pd 1 x
local notation "D2" x:max => pd 2 x
local notation "D3" x:max => pd 3 x
local notation "D00" x:max => pd 0 (D0 x)
local notation "D01" x:max => pd 0 (D1 x)
local notation "D02" x:max => pd 0 (D2 x)
local notation "D03" x:max => pd 0 (D3 x)
local notation "D11" x:max => pd 1 (D1 x)
local notation "D12" x:max => pd 1 (D2 x)
local notation "D13" x:max => pd 1 (D3 x)
local notation "D22" x:max => pd 2 (D2 x)
local notation "D23" x:max => pd 2 (D3 x)
local notation "D33" x:max => pd 3 (D3 x)
local notation "D000" x:max => pd 0 (D00 x)
local notation "D001" x:max => pd 0 (D01 x)
local notation "D002" x:max => pd 0 (D02 x)
local notation "D003" x:max => pd 0 (D03 x)
local notation "D011" x:max => pd 0 (D11 x)
local notation "D012" x:max => pd 0 (D12 x)
local notation "D013" x:max => pd 0 (D13 x)
local notation "D022" x:max => pd 0 (D22 x)
local notation "D023" x:max => pd 0 (D23 x)
local notation "D033" x:max => pd 0 (D33 x)
local notation "D111" x:max => pd 1 (D11 x)
local notation "D112" x:max => pd 1 (D12 x)
local notation "D113" x:max => pd 1 (D13 x)
local notation "D122" x:max => pd 1 (D22 x)
local notation "D123" x:max => pd 1 (D23 x)
local notation "D133" x:max => pd 1 (D33 x)
local notation "D222" x:max => pd 2 (D22 x)
local notation "D223" x:max => pd 2 (D23 x)
local notation "D0000" x:max => pd 0 (D000 x)
local notation "D0001" x:max => pd 0 (D001 x)
local notation "D0002" x:max => pd 0 (D002 x)
local notation "D0003" x:max => pd 0 (D003 x)
local notation "D0011" x:max => pd 0 (D011 x)
local notation "D0012" x:max => pd 0 (D012 x)
local notation "D0013" x:max => pd 0 (D013 x)
local notation "D0022" x:max => pd 0 (D022 x)
local notation "D0023" x:max => pd 0 (D023 x)
local notation "D0033" x:max => pd 0 (D033 x)
local notation "D0111" x:max => pd 0 (D111 x)
local notation "D0112" x:max => pd 0 (D112 x)
local notation "D0113" x:max => pd 0 (D113 x)
local notation "D0122" x:max => pd 0 (D122 x)
local notation "D0123" x:max => pd 0 (D123 x)
local notation "D0133" x:max => pd 0 (D133 x)
local notation "D0222" x:max => pd 0 (D222 x)
local notation "D0223" x:max => pd 0 (D223 x)
local notation "D1111" x:max => pd 1 (D111 x)
local notation "D1112" x:max => pd 1 (D112 x)
local notation "D1113" x:max => pd 1 (D113 x)
local notation "D1122" x:max => pd 1 (D122 x)
local notation "D1123" x:max => pd 1 (D123 x)
local notation "D1222" x:max => pd 1 (D222 x)
local notation "D00000" x:max => pd 0 (D0000 x)
local notation "D00001" x:max => pd 0 (D0001 x)
local notation "D00002" x:max => pd 0 (D0002 x)
local notation "D00003" x:max => pd 0 (D0003 x)
local notation "D00011" x:max => pd 0 (D0011 x)
local notation "D00012" x:max => pd 0 (D0012 x)
local notation "D00013" x:max => pd 0 (D0013 x)
local notation "D00022" x:max => pd 0 (D0022 x)
local notation "D00023" x:max => pd 0 (D0023 x)
local notation "D00033" x:max => pd 0 (D0033 x)
local notation "D00111" x:max => pd 0 (D0111 x)
local notation "D00112" x:max => pd 0 (D0112 x)
local notation "D00113" x:max => pd 0 (D0113 x)
local notation "D00122" x:max => pd 0 (D0122 x)
local notation "D00123" x:max => pd 0 (D0123 x)
local notation "D00222" x:max => pd 0 (D0222 x)
local notation "D01111" x:max => pd 0 (D1111 x)
local notation "D01112" x:max => pd 0 (D1112 x)
local notation "D01113" x:max => pd 0 (D1113 x)
local notation "D01122" x:max => pd 0 (D1122 x)
local notation "D11111" x:max => pd 1 (D1111 x)
local notation "D11112" x:max => pd 1 (D1112 x)
local notation "P0" x:max => partial_local 0 x
local notation "P1" x:max => partial_local 1 x
local notation "P2" x:max => partial_local 2 x
local notation "P3" x:max => partial_local 3 x
local notation "P00" x:max => partial_local 0 (P0 x)
local notation "P01" x:max => partial_local 0 (P1 x)
local notation "P02" x:max => partial_local 0 (P2 x)
local notation "P03" x:max => partial_local 0 (P3 x)
local notation "P11" x:max => partial_local 1 (P1 x)
local notation "P12" x:max => partial_local 1 (P2 x)
local notation "P13" x:max => partial_local 1 (P3 x)
local notation "P22" x:max => partial_local 2 (P2 x)
local notation "P23" x:max => partial_local 2 (P3 x)
local notation "P33" x:max => partial_local 3 (P3 x)
local notation "P000" x:max => partial_local 0 (P00 x)
local notation "P001" x:max => partial_local 0 (P01 x)
local notation "P002" x:max => partial_local 0 (P02 x)
local notation "P003" x:max => partial_local 0 (P03 x)
local notation "P011" x:max => partial_local 0 (P11 x)
local notation "P012" x:max => partial_local 0 (P12 x)
local notation "P013" x:max => partial_local 0 (P13 x)
local notation "P022" x:max => partial_local 0 (P22 x)
local notation "P023" x:max => partial_local 0 (P23 x)
local notation "P033" x:max => partial_local 0 (P33 x)
local notation "P111" x:max => partial_local 1 (P11 x)
local notation "P112" x:max => partial_local 1 (P12 x)
local notation "P113" x:max => partial_local 1 (P13 x)
local notation "P122" x:max => partial_local 1 (P22 x)
local notation "P123" x:max => partial_local 1 (P23 x)
local notation "P133" x:max => partial_local 1 (P33 x)
local notation "P222" x:max => partial_local 2 (P22 x)
local notation "P223" x:max => partial_local 2 (P23 x)
local notation "P0000" x:max => partial_local 0 (P000 x)
local notation "P0001" x:max => partial_local 0 (P001 x)
local notation "P0002" x:max => partial_local 0 (P002 x)
local notation "P0003" x:max => partial_local 0 (P003 x)
local notation "P0011" x:max => partial_local 0 (P011 x)
local notation "P0012" x:max => partial_local 0 (P012 x)
local notation "P0013" x:max => partial_local 0 (P013 x)
local notation "P0022" x:max => partial_local 0 (P022 x)
local notation "P0023" x:max => partial_local 0 (P023 x)
local notation "P0033" x:max => partial_local 0 (P033 x)
local notation "P0111" x:max => partial_local 0 (P111 x)
local notation "P0112" x:max => partial_local 0 (P112 x)
local notation "P0113" x:max => partial_local 0 (P113 x)
local notation "P0122" x:max => partial_local 0 (P122 x)
local notation "P0123" x:max => partial_local 0 (P123 x)
local notation "P0133" x:max => partial_local 0 (P133 x)
local notation "P0222" x:max => partial_local 0 (P222 x)
local notation "P0223" x:max => partial_local 0 (P223 x)
local notation "P1111" x:max => partial_local 1 (P111 x)
local notation "P1112" x:max => partial_local 1 (P112 x)
local notation "P1113" x:max => partial_local 1 (P113 x)
local notation "P1122" x:max => partial_local 1 (P122 x)
local notation "P1123" x:max => partial_local 1 (P123 x)
local notation "P1222" x:max => partial_local 1 (P222 x)
local notation "P00000" x:max => partial_local 0 (P0000 x)
local notation "P00001" x:max => partial_local 0 (P0001 x)
local notation "P00002" x:max => partial_local 0 (P0002 x)
local notation "P00003" x:max => partial_local 0 (P0003 x)
local notation "P00011" x:max => partial_local 0 (P0011 x)
local notation "P00012" x:max => partial_local 0 (P0012 x)
local notation "P00013" x:max => partial_local 0 (P0013 x)
local notation "P00022" x:max => partial_local 0 (P0022 x)
local notation "P00023" x:max => partial_local 0 (P0023 x)
local notation "P00033" x:max => partial_local 0 (P0033 x)
local notation "P00111" x:max => partial_local 0 (P0111 x)
local notation "P00112" x:max => partial_local 0 (P0112 x)
local notation "P00113" x:max => partial_local 0 (P0113 x)
local notation "P00122" x:max => partial_local 0 (P0122 x)
local notation "P00123" x:max => partial_local 0 (P0123 x)
local notation "P00222" x:max => partial_local 0 (P0222 x)
local notation "P01111" x:max => partial_local 0 (P1111 x)
local notation "P01112" x:max => partial_local 0 (P1112 x)
local notation "P01113" x:max => partial_local 0 (P1113 x)
local notation "P11111" x:max => partial_local 1 (P1111 x)
local notation "P11112" x:max => partial_local 1 (P1112 x)
local infixl:55 " <+|> " => dvd_add
local notation "Rr" h:max => dvd_mul_of_dvd_right h _
local notation "Ll" n:max => dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m n)) _

theorem low10_222 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (D222 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k)*(z^4*T (D222 H)) =
    ((-1)*z^4)*(D111 (T H)) + ((3)*z^2)*(D113 (T H)) + ((-3)*z^0)*(D133 (T H)) + z^10*((1)*z^0*T (D000 H)) := by
    rw [LineEight.sharedJet111 α β hi,LineEight.sharedJet113 α β hi,LineEight.sharedJet133 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P111 h₀) <+|> Rr (P113 h₀) <+|> Rr (P133 h₀) <+|> Ll 10

theorem low10_123 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (D123 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k)*(z^4*T (D123 H)) =
    ((-2)*z^4)*(D012 (T H)) + ((2)*z^3)*(D013 (T H)) + ((2)*z^2)*(D023 (T H)) + ((-2)*z^1)*(D033 (T H)) + ((2)*z^1)*(D123 (T H)) + ((-2)*z^0)*(D133 (T H)) + ((-1)*z^0)*(D223 (T H)) + z^10*((1)*z^0*T (D000 H)) := by
    rw [LineEight.sharedJet012 α β hi ht,LineEight.sharedJet013 α β hi,LineEight.sharedJet023 α β hi ht,LineEight.sharedJet033 α β hi,LineEight.sharedJet123 α β hi ht,LineEight.sharedJet133 α β hi,LineEight.sharedJet223 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P012 h₀) <+|> Rr (P013 h₀) <+|> Rr (P023 h₀) <+|> Rr (P033 h₀) <+|> Rr (P123 h₀) <+|> Rr (P133 h₀) <+|> Rr (P223 h₀) <+|> Ll 10

theorem low10_11112 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D11112 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k)*(z^5*T (D11112 H)) =
    ((-5)*z^5)*(D00001 (T H)) + ((5)*z^3)*(D00003 (T H)) + ((10)*z^4)*(D00011 (T H)) + ((-10)*z^0)*(D00033 (T H)) + ((-10)*z^3)*(D00111 (T H)) + ((30)*z^2)*(D00112 (T H)) + ((-30)*z^1)*(D00113 (T H)) + ((-60)*z^1)*(D00122 (T H)) + ((60)*z^0)*(D00123 (T H)) + ((10)*z^0)*(D00222 (T H)) + ((5)*z^2)*(D01111 (T H)) + ((-1)*z^1)*(D11111 (T H)) + z^10*((-4)*z^1*T (D00000 H) + (-5)*z^0*T (D00001 H)) := by
    rw [LineEight.sharedJet00001 α β hi,LineEight.sharedJet00003 α β hi,LineEight.sharedJet00011 α β hi,LineEight.sharedJet00033 α β hi,LineEight.sharedJet00111 α β hi,LineEight.sharedJet00112 α β hi ht,LineEight.sharedJet00113 α β hi,LineEight.sharedJet00122 α β hi ht,LineEight.sharedJet00123 α β hi ht,LineEight.sharedJet00222 α β hi ht,LineEight.sharedJet01111 α β hi,LineEight.sharedJet11111 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P00001 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P11111 h₀) <+|> Ll 10

theorem low10_01122 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D01122 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k)*(z^5*T (D01122 H)) =
    ((6)*z^4)*(D00011 (T H)) + ((-12)*z^2)*(D00013 (T H)) + ((6)*z^0)*(D00033 (T H)) + ((-8)*z^3)*(D00111 (T H)) + ((-12)*z^2)*(D00112 (T H)) + ((24)*z^1)*(D00113 (T H)) + ((24)*z^1)*(D00122 (T H)) + ((-24)*z^0)*(D00123 (T H)) + ((-4)*z^0)*(D00222 (T H)) + ((3)*z^2)*(D01111 (T H)) + ((-4)*z^0)*(D01113 (T H)) + z^10*((1)*z^1*T (D00000 H) + (1)*z^0*T (D00001 H)) := by
    rw [LineEight.sharedJet00011 α β hi,LineEight.sharedJet00013 α β hi,LineEight.sharedJet00033 α β hi,LineEight.sharedJet00111 α β hi,LineEight.sharedJet00112 α β hi ht,LineEight.sharedJet00113 α β hi,LineEight.sharedJet00122 α β hi ht,LineEight.sharedJet00123 α β hi ht,LineEight.sharedJet00222 α β hi ht,LineEight.sharedJet01111 α β hi,LineEight.sharedJet01113 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P00011 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P01113 h₀) <+|> Ll 10

theorem low10_00222 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D00222 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k)*(z^5*T (D00222 H)) =
    ((-1)*z^3)*(D00111 (T H)) + ((3)*z^2)*(D00112 (T H)) + ((-3)*z^1)*(D00122 (T H)) + ((1)*z^0)*(D00222 (T H)) := by
    rw [LineEight.sharedJet00111 α β hi,LineEight.sharedJet00112 α β hi ht,LineEight.sharedJet00122 α β hi ht,LineEight.sharedJet00222 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00222 h₀)

theorem low10_01113 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D01113 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=120) (by decide) (by decide))
  have eq : (120:Form k)*(z^5*T (D01113 H)) =
    ((5)*z^4)*(D00002 (T H)) + ((-5)*z^3)*(D00003 (T H)) + ((-30)*z^4)*(D00011 (T H)) + ((60)*z^2)*(D00013 (T H)) + ((-30)*z^0)*(D00033 (T H)) + ((60)*z^3)*(D00111 (T H)) + ((60)*z^2)*(D00112 (T H)) + ((-150)*z^1)*(D00113 (T H)) + ((-180)*z^1)*(D00122 (T H)) + ((180)*z^0)*(D00123 (T H)) + ((30)*z^0)*(D00222 (T H)) + ((-45)*z^2)*(D01111 (T H)) + ((40)*z^1)*(D01112 (T H)) + ((20)*z^0)*(D01113 (T H)) + ((12)*z^1)*(D11111 (T H)) + ((-15)*z^0)*(D11112 (T H)) + z^10*((-12)*z^1*T (D00000 H) + (-15)*z^0*T (D00001 H)) := by
    rw [LineEight.sharedJet00002 α β hi ht,LineEight.sharedJet00003 α β hi,LineEight.sharedJet00011 α β hi,LineEight.sharedJet00013 α β hi,LineEight.sharedJet00033 α β hi,LineEight.sharedJet00111 α β hi,LineEight.sharedJet00112 α β hi ht,LineEight.sharedJet00113 α β hi,LineEight.sharedJet00122 α β hi ht,LineEight.sharedJet00123 α β hi ht,LineEight.sharedJet00222 α β hi ht,LineEight.sharedJet01111 α β hi,LineEight.sharedJet01112 α β hi ht,LineEight.sharedJet01113 α β hi,LineEight.sharedJet11111 α β hi,LineEight.sharedJet11112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P00002 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P01112 h₀) <+|> Rr (P01113 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P11112 h₀) <+|> Ll 10

theorem low10_00123 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D00123 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=240) (by decide) (by decide))
  have eq : (240:Form k)*(z^5*T (D00123 H)) =
    ((-5)*z^4)*(D00002 (T H)) + ((5)*z^3)*(D00003 (T H)) + ((-10)*z^4)*(D00011 (T H)) + ((20)*z^2)*(D00013 (T H)) + ((20)*z^1)*(D00023 (T H)) + ((-30)*z^0)*(D00033 (T H)) + ((20)*z^3)*(D00111 (T H)) + ((20)*z^2)*(D00112 (T H)) + ((-50)*z^1)*(D00113 (T H)) + ((-80)*z^1)*(D00122 (T H)) + ((80)*z^0)*(D00123 (T H)) + ((10)*z^0)*(D00222 (T H)) + ((-15)*z^2)*(D01111 (T H)) + ((20)*z^1)*(D01112 (T H)) + ((4)*z^1)*(D11111 (T H)) + ((-5)*z^0)*(D11112 (T H)) + z^10*((-4)*z^1*T (D00000 H) + (-5)*z^0*T (D00001 H)) := by
    rw [LineEight.sharedJet00002 α β hi ht,LineEight.sharedJet00003 α β hi,LineEight.sharedJet00011 α β hi,LineEight.sharedJet00013 α β hi,LineEight.sharedJet00023 α β hi ht,LineEight.sharedJet00033 α β hi,LineEight.sharedJet00111 α β hi,LineEight.sharedJet00112 α β hi ht,LineEight.sharedJet00113 α β hi,LineEight.sharedJet00122 α β hi ht,LineEight.sharedJet00123 α β hi ht,LineEight.sharedJet00222 α β hi ht,LineEight.sharedJet01111 α β hi,LineEight.sharedJet01112 α β hi ht,LineEight.sharedJet11111 α β hi,LineEight.sharedJet11112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P00002 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00023 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P01112 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P11112 h₀) <+|> Ll 10

end LowRows
end Triple
end Aster71.Contact
end
end SlopeRows
