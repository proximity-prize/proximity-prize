-- QuadToll
import ProximityPrize.SubmissionLower.PlaneCap
import ProximityPrize.SubmissionLower.Slateord9_25
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

theorem row11 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 4+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + (-4) * pair α β (pd 0 (pd 2 (H))) n 4 + 4 * pair α β (pd 2 (pd 2 (H))) n 2 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^4 * iter 0 n (pd 1 (pd 1 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b02,e02⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b22,e22⟩ := twice (α:=α) (β:=β) n 2 (pd 2 (pd 2 (H))) ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))
  apply clean_row (H:=1 * b00 + (-4) * b02 + 4 * b22) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero4 2 2 2 2 ho (by decide) (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + (-4) * lineX α^2 * e02 + 4 * lineX α^2 * e22

theorem row1111 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+4+2 ≤ 2+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (pd 0 (pd 0 (H))))) n 6 + (-8) * pair α β (pd 0 (pd 0 (pd 0 (pd 2 (H))))) n 4 + 24 * pair α β (pd 0 (pd 0 (pd 2 (pd 2 (H))))) n 2 + (-32) * pair α β (pd 0 (pd 2 (pd 2 (pd 2 (H))))) n 0 := by
  have hd : lineX α^(n+4+2) ∣ lineX α^2 * iter 0 n (pd 1 (pd 1 (pd 1 (pd 1 (tube α β H))))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h)))))
  obtain ⟨b0000,e0000⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (pd 0 (H))))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b0002,e0002⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 0 (pd 2 (H))))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b0022,e0022⟩ := twice (α:=α) (β:=β) n 2 (pd 0 (pd 0 (pd 2 (pd 2 (H))))) ((index_lo 0 ((index_lo 0 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (0:Coord).val ≤ 2))).trans (by decide : 2 - (0:Coord).val ≤ 2))
  obtain ⟨b0222,e0222⟩ := twice (α:=α) (β:=β) n 0 (pd 0 (pd 2 (pd 2 (pd 2 (H))))) ((index_lo 0 ((index_lo 2 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (2:Coord).val ≤ 0))).trans (by decide : 0 - (0:Coord).val ≤ 0))
  apply clean_row (H:=1 * b0000 + (-8) * b0002 + 24 * b0022 + (-32) * b0222) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero4 2 2 2 2 ho (by decide) (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 4]
  linear_combination 1 * lineX α^4 * e0000 + (-8) * lineX α^4 * e0002 + 24 * lineX α^4 * e0022 + (-32) * lineX α^4 * e0222

theorem fourth_row9 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 9 ≤ m) (hz : fourth H = 0) :
    lineX α^2 ∣ tube α β (iter 0 7 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=9) ho h (by omega)
  obtain ⟨b1,e1⟩ := row1 (n:=8) ho h (by omega)
  obtain ⟨b11,e11⟩ := row11 (n:=7) ho h (by omega)
  obtain ⟨b1111,e1111⟩ := row1111 (n:=5) ho h (by omega)
  obtain ⟨b2,e2⟩ := row2 (n:=8) ho h (by omega)
  obtain ⟨b111,e111⟩ := row111 (n:=6) ho h (by omega)
  obtain ⟨b12,e12⟩ := row12 (n:=7) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=8) ho h (by omega)
  obtain ⟨b112,e112⟩ := row112 (n:=6) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=7) ho h (by omega)
  obtain ⟨b13,e13⟩ := row13 (n:=7) ho h (by omega)

  rw [fourth] at hz
  have ecrest := congrArg (fun P : Form k => tube α β (iter 0 5 P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
    Nat.reduceAdd] at ecrest
  rw [show pd 1 (pd 1 (pd 2 (pd 2 H))) = iter 1 2 (pd 2 (pd 2 H)) by rfl,
    show pd 1 (pd 1 (pd 1 (pd 3 H))) = iter 1 3 (pd 3 H) by rfl] at ecrest
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one,show Nat.choose 5 1=5 by decide,
    show Nat.choose 5 2=10 by decide,
    show Nat.choose 5 3=10 by decide,
    show Nat.choose 5 4=5 by decide,
    show Nat.choose 5 5=1 by decide,
    show Nat.choose 5 6=0 by decide,
    show Nat.choose 6 1=6 by decide,
    show Nat.choose 6 2=15 by decide,
    show Nat.choose 6 3=20 by decide,
    show Nat.choose 6 4=15 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 1=7 by decide,
    show Nat.choose 7 2=21 by decide,
    show Nat.choose 7 3=35 by decide,
    show Nat.choose 7 4=35 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 8 2=28 by decide,
    show Nat.choose 8 3=56 by decide,
    show Nat.choose 8 4=70 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 9 6=84 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e11 e1111 e2 e111 e12 e3 e112 e22 e13
  apply strip_unit (small_unit (n:=1440) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨9 * b + (-20) * b1 + (-84) * b11 + (-14) * b1111 + (-96) * b2 + 112 * b111 + 336 * b12 + 69 * b3 + (-168) * b112 + (-44) * b22 + (-120) * b13,?_⟩
  linear_combination 9 * e + (-20) * e1 + (-84) * e11 + (-14) * e1111 + (-96) * e2 + 112 * e111 + 336 * e12 + 69 * e3 + (-168) * e112 + (-44) * e22 + (-120) * e13 + 14 * ecrest

theorem twice_fourth (h : lineX α^m ∣ tube α β H) (hm : 9 ≤ m)
    (ho : Raw.index H ≤ 6) (hz : fourth H = 0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ 7) :
    lineX α^2 ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  refine lift_dvd (β:=β) hr hd (by decide) ?_
  intro j hj
  by_cases hj₁ : j=7
  · rw [hj₁]
    exact fourth_row9 ho h hm hz
  by_cases hj₂ : j=6
  · rw [hj₂]
    exact twice8 ho h hm
  exact twice_low hr (partial_drop (partial_drop h)) (by omega)


end Triple
end Aster71.Contact
end
