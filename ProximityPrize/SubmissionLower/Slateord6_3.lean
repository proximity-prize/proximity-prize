-- SlopeShape
import ProximityPrize.SubmissionLower.Slateord6_20
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel

theorem iter_source (i : Coord) (hn : iter i n F ≠ 0) : F ≠ 0 := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    apply ih
    intro he
    rw [iter_more,he,map_zero] at hn
    exact hn rfl

theorem iter_cost (i : Coord) (hn : iter i n F ≠ 0) (d : ℕ) :
    altitude d (iter i n F)+n*d ≤ altitude d F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iter_more] at hn ⊢
    have h := ih (fun he => hn (by rw [he,map_zero]))
    rw [Nat.succ_mul]
    have := partial_height i hn d
    omega

theorem iter_slope (i : Coord) (n : ℕ) (H : Form k) :
    topSlope (iter i n H) ≤ topSlope H-n*Bevel.slope i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iter_more,Nat.succ_mul,←Nat.sub_sub]
    exact (weightedTotalDegree_pderiv_le_sub Bevel.slope i _).trans (Nat.sub_le_sub_right ih _)

theorem linear_shape (hs : topSlope F ≤ 1) : Raw.index F ≤ 0 ∧ F.totalDegree ≤ 1 := by
  refine ⟨?_, (slope_range F).1.trans hs⟩
  apply Finset.sup_le
  intro x hx
  have h : Finsupp.weight Bevel.slope x ≤ 1 := (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx).trans hs
  change ord x ≤ 0
  rw [ord_eq]
  rw [slope_eq,deg_eq] at h
  omega

theorem nonzero_after (i : Coord) (hh : y i + n < 2130706433)
    (h : H.coeff (y + Finsupp.single i n) ≠ 0) :
    (iter i n H).coeff y ≠ 0 := by
  induction n generalizing H with
  | zero => simpa only [iter_zero,Finsupp.single_zero,add_zero] using h
  | succ n ih =>
    rw [iter_next]
    apply ih (by omega)
    rw [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,←Finsupp.single_add]
    apply mul_ne_zero h
    have hv : ((y i+n+1:ℕ):k)≠0 := (CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    simpa only [map_natCast,Nat.cast_add_one,map_add,map_one,Polynomial.C_ne_zero] using
      (Polynomial.C_ne_zero.mpr hv)

theorem six_left (hx : x∈H.support) (h₀ : x 0=3) (h₁ : x 1=6) (h₂ : x 2=0) (h₃ : x 3=0) :
    iter 0 3 (iter 1 6 H) ≠ 0 := by
  have he : x = (0:Shape) + Finsupp.single 0 3 + Finsupp.single 1 6 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) hn)
  intro hz
  exact hh (by simp [hz])

theorem five_left (hx : x∈H.support) (h₀ : x 0=5) (h₁ : x 1=5) (h₂ : x 2=0) (h₃ : x 3=0) :
    iter 0 4 (iter 1 5 H) ≠ 0 := by
  have he : x = Finsupp.single 0 1 + Finsupp.single 0 4 + Finsupp.single 1 5 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) hn)
  intro hz
  exact hh (by simp [hz])

theorem mixed_left (hx : x∈H.support) (h₀ : x 0=5) (h₁ : x 1=4) (h₂ : x 2=1) (h₃ : x 3=0) :
    iter 0 4 (iter 1 4 (pd 2 H)) ≠ 0 := by
  have he : x = Finsupp.single 0 1 + Finsupp.single 0 4 +
      Finsupp.single 1 4 + Finsupp.single 2 1 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) (nonzero_after 2 (by simp) hn))
  rw [iter_one] at hh
  intro hz
  exact hh (by simp [hz])

end Triple
end Aster71.Contact
end
