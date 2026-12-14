import ProximityPrize.SubmissionLower.R6960QuadraticProjection
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.GroupTheory.GroupAction.Basic

set_option Elab.async false

-- merged module R6960CubicOdd
section Merged_R6960CubicOdd
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Lower6960.CubicOdd
open Polynomial Finset CurvatureSquares ProximityPrize.SubmissionLower.MatrixRootMultiplicity
open scoped BigOperators Polynomial
def disc {R : Type*} [CommRing R] (a b c d : R) : R :=
  b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d





variable {L : Type} [Field L]












variable [DecidableEq L]




























































private abbrev sp (z : L) := Polynomial.mapRingHom (evalRingHom z)
open CurvatureSquares (root_count)
























































end Lower6960.CubicOdd

end
end Merged_R6960CubicOdd

-- merged module R6960CubicJump
section Merged_R6960CubicJump
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
namespace Lower6960.CubicJump
open Polynomial Finset CurvatureSquares ProximityPrize.SubmissionLower.MatrixRootMultiplicity
open scoped BigOperators Polynomial














































theorem partition (r q : ℕ) :
    8*(r+q)+5 ≤ 6500 ∨ (0<q ∧ 4*r ≤ 6477*q) ∨ (812≤r ∧ 1600*q≤r) := by omega



end Lower6960.CubicJump

end
end Merged_R6960CubicJump

-- merged module R6960CoverBudget
section Merged_R6960CoverBudget

/-! Whole-family arithmetic for the normalized-cover paper proof. -/
namespace Lower6960.CoverBudget

def triangular (f : ℕ) := f*(f-1)/2

def rate (e : ℕ) :=
  triangular e + 2*e-1 + (8*triangular e+e+1)*(e-1)

def constantCurveRate (e f : ℕ) :=
  2*e-1 + triangular f + (9*triangular f-f+4)*(e-1)


















end Lower6960.CoverBudget

end Merged_R6960CoverBudget

-- merged module R6960MarkedSheet
section Merged_R6960MarkedSheet
open scoped BigOperators
open Finset
namespace Lower6960.MarkedSheet
theorem omission {G I : Type*} [Group G] [Fintype G] [Fintype I] [MulAction G I]
    [MulAction.IsPretransitive G I] [DecidableEq I] (S : Finset I) (point : I) :
    Fintype.card I * (∑ g : G, if g • point ∉ S then 1 else 0 : ℕ) =
      Fintype.card G * (Fintype.card I - S.card) := by
  classical
  let misses (x : I) : ℕ := ∑ g : G, if g • x ∉ S then 1 else 0
  have const (x : I) : misses x = misses point := by
    obtain ⟨h,ho⟩ := MulAction.exists_smul_eq G point x
    rw [←ho]
    dsimp only [misses]
    simp_rw [←mul_smul]
    exact Equiv.sum_comp (Equiv.mulRight h) (fun g : G => if g • point ∉ S then (1:ℕ) else 0)
  have row (g : G) : (∑ x : I, if g • x ∉ S then 1 else 0 : ℕ) = Fintype.card I-S.card := by
    calc _ = ∑ x : I, if x ∉ S then (1:ℕ) else 0 :=
                Equiv.sum_comp (MulAction.toPerm g) (fun x : I => if x ∉ S then (1:ℕ) else 0)
         _ = (univ \ S).card := by
                simp only [Finset.sum_boole, Finset.sdiff_eq_filter, Nat.cast_id]
         _ = _ := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
  calc _ = ∑ _x : I, misses point := by simp only [sum_const,card_univ,nsmul_eq_mul]; rfl
       _ = ∑ x : I, misses x := Finset.sum_congr rfl (fun x _ => (const x).symm)
       _ = ∑ g : G, ∑ x : I, if g • x ∉ S then 1 else 0 := Finset.sum_comm
       _ = _ := by simp_rw [row]; simp
def rate (e : ℕ) := (9*e-6)*(e-1)+2*e-1
















theorem endpoint :
    rate 47 = 19275 ∧
    (∀ e : Fin 48, 3≤e.val → 12*e.val≤rate e.val ∧ rate e.val≤rate 47) ∧
    143313454876987920 + 143456202788540 + (rate 47)*(2400*2130706433) +
      47*46 + 48 < 266695718139456639 := by decide +kernel



private def paidOrder : Array ℕ := #[0,1167,1162,1157,1152,1147,1142,1137,1132,1126,1121,1115,1110,1104,1099,1093,1087,1081,1075,1069,1063,1056,1050,1043,1037,1030,1023,1015,1008,1000,993,984,976,967,958,949,939,928,917,905,891,874,835,757,649,516,362,189,0]








end Lower6960.MarkedSheet

end Merged_R6960MarkedSheet
