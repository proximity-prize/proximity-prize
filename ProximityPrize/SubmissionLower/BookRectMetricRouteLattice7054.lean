import ProximityPrize.SubmissionLower.BookRectMetricLineFit7054

set_option autoImplicit false
set_option Elab.async false

section RectMetricRouteLattice7054

set_option maxHeartbeats 1450000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

lemma sum_line (a b : ℤ) (m : ℕ) : 2*(∑ i ∈ range m, (a-b*i)) =
    m*(2*a-b*((m:ℤ)-1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

def points (d w : ℕ) := (w/2+1)*(w+1-w/2)*(2*d+2-w)

lemma layer (hw : w ≤ d) (hi : i ≤ w/2) :
    2*(∑ j ∈ range (min (w-i) (w-2*i)+1), ((d-j-i+1:ℕ):ℤ)) =
    ((w:ℤ)+1-2*i)*(2*d+2-w) := by
  have ht : w-2*i ≤ w-i := by omega
  rw [min_eq_right ht]
  have he (j) (hj : j ∈ range (w-2*i+1)) :
      ((d-j-i+1:ℕ):ℤ) = ((d:ℤ)+1-i)-1*j := by
    have h₁ := mem_range.mp hj
    omega
  rw [sum_congr rfl he,sum_line,Nat.cast_add,Nat.cast_sub (by omega : 2*i ≤ w)]
  push_cast
  ring

lemma twice_count (hw : w ≤ d) : 2*Slim.count (Slim.box d w) = points d w := by
  apply Nat.cast_injective (R:=ℤ)
  unfold Slim.count Slim.box count4 points
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : w/2 ≤ w+1),
    Nat.cast_sub (by omega : w ≤ 2*d+2)]
  rw [mul_sum]
  have hh (i) (hi : i ∈ range (w/2+1)) := layer hw (show i ≤ w/2 by
    exact Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_congr rfl hh,←sum_mul]
  have ha := sum_line ((w:ℤ)+1) 2 (w/2+1)
  push_cast at ha ⊢
  congr 1
  linarith only [ha]

def roomy (d w a n : ℕ) :=
  2*n+max (points (d-a-1) w) (points d (w-1)) < points d w

lemma roomy.eq (h : roomy d w a n) (hd : w+a+1 ≤ d) :
    n + max (Slim.count (Slim.box (d-a-1) w)) (Slim.count (Slim.box d (w-1))) <
      Slim.count (Slim.box d w) := by
  unfold roomy at h
  rw [←twice_count (by omega : w ≤ d-a-1),←twice_count (by omega : w-1 ≤ d),
    ←twice_count (by omega : w ≤ d)] at h
  omega

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteLattice7054
