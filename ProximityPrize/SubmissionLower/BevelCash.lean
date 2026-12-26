-- ElevenRows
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

namespace Triple.Eleven
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
theorem five_double (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m) (hz : iter 0 2 (iter 1 6 H)=0) :
    lineX α^2 ∣ tube α β (iter 0 3 (iter 1 5 H)) := by
  obtain ⟨B,hB⟩ := widebase (n:=8) ho h (by omega)
  obtain ⟨G,hG⟩ := wide3 (n:=7) ho h (by omega)
  simp only [triad,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 4=70 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 4=35 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG
  apply strip_unit (small_unit (n:=14) (by decide) (by decide))
  refine ⟨B-2*G,?_⟩
  apply mul_left_cancel₀ (lineX_ne α)
  linear_combination hB-2*hG

theorem mixed_double (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m) (hz : iter 0 2 (iter 1 6 H)=0) :
    lineX α^2 ∣ tube α β (iter 0 3 (iter 1 4 (pd 2 H))) := by
  obtain ⟨B,hB⟩ := rowbase (n:=8) ho h (by omega)
  obtain ⟨G,hG⟩ := row1 (n:=7) ho h (by omega)
  obtain ⟨U,hU⟩ := row13 (n:=6) ho h (by omega)
  simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 4=35 by decide,
    show Nat.choose 7 3=35 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 4=15 by decide,
    show Nat.choose 6 3=20 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG hU
  apply strip_unit (small_unit (n:=280) (by decide) (by decide))
  refine ⟨3*B-16*G+28*U,?_⟩
  linear_combination 3*hB-16*hG+28*hU

theorem five_single (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 7 ≤ m) (hz₀ : iter 0 2 (iter 1 6 H)=0) (hj : j≤1) :
    lineX α ∣ tube α β (iter 0 j (iter 0 3 (iter 1 5 H))) := by
  have hz' : iter 0 3 (iter 1 6 H)=0 := by rw [iter_more,hz₀,map_zero]
  interval_cases j
  · rw [iter_zero]
    have hz := hz₀
    obtain ⟨B,hB⟩ := rowbase (n:=8) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 8 6=28 by decide,
      show Nat.choose 8 5=56 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=56) (by decide) (by decide))
    refine ⟨B,?_⟩
    apply mul_left_cancel₀ (lineX_ne α)
    linear_combination hB
  · rw [iter_one,←iter_more]
    have hz := hz'
    obtain ⟨B,hB⟩ := rowbase (n:=9) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 9 6=84 by decide,
      show Nat.choose 9 5=126 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=126) (by decide) (by decide))
    refine ⟨B,?_⟩
    apply mul_left_cancel₀ (lineX_ne α)
    linear_combination hB

theorem mixed_single (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 7 ≤ m) (hz₀ : iter 0 2 (iter 1 6 H)=0) (hj : j≤1) :
    lineX α ∣ tube α β (iter 0 j (iter 0 3 (iter 1 4 (pd 2 H)))) := by
  have hz' : iter 0 3 (iter 1 6 H)=0 := by rw [iter_more,hz₀,map_zero]
  interval_cases j
  · rw [iter_zero]
    have hz := hz₀
    obtain ⟨B,hB⟩ := row1 (n:=7) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 7 6=7 by decide,
      show Nat.choose 7 5=21 by decide,
      show Nat.choose 7 4=35 by decide,
      show Nat.choose 7 3=35 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=70) (by decide) (by decide))
    refine ⟨21*tube α β (iter 0 3 (iter 1 5 H)) -
      70*tube α β (iter 0 4 (iter 1 3 (pd 2 H))) - lineX α*B,?_⟩
    linear_combination -hB
  · rw [iter_one,←iter_more]
    have hz := hz'
    obtain ⟨B,hB⟩ := row1 (n:=8) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 8 6=28 by decide,
      show Nat.choose 8 5=56 by decide,
      show Nat.choose 8 4=70 by decide,
      show Nat.choose 8 3=56 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=140) (by decide) (by decide))
    refine ⟨56*tube α β (iter 0 4 (iter 1 5 H)) -
      112*tube α β (iter 0 5 (iter 1 3 (pd 2 H))) - lineX α*B,?_⟩
    linear_combination -hB


end Triple.Eleven
end Aster71.Contact
end
