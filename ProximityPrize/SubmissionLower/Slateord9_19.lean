-- TripleFloor
import ProximityPrize.SubmissionLower.Slateord9_25
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

theorem floor6w (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 7 ≤ m)  :
    lineX α^2 ∣ tube α β (iter 0 4 (pd 3 (pd 3 H))) := by
  obtain ⟨b22,e22⟩ := row22 (n:=4) ho h (by omega)
  obtain ⟨b23,e23⟩ := row23 (n:=4) ho h (by omega)
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 4 0=1 by decide,
    show Nat.choose 4 2=6 by decide,
    show Nat.choose 4 3=4 by decide,
    show Nat.choose 4 5=0 by decide,
    show Nat.choose 4 6=0 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e22 e23
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨1 * b22 + (-2) * b23,?_⟩
  linear_combination 1 * e22 + (-2) * e23

theorem floor7t (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 7 ≤ m) (hz : crest H = 0) :
    lineX α^2 ∣ tube α β (iter 0 5 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=7) ho h (by omega)
  obtain ⟨b1,e1⟩ := row1 (n:=6) ho h (by omega)
  obtain ⟨b2,e2⟩ := row2 (n:=6) ho h (by omega)
  obtain ⟨b111,e111⟩ := row111 (n:=4) ho h (by omega)
  obtain ⟨b12,e12⟩ := row12 (n:=5) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=6) ho h (by omega)
  obtain ⟨b112,e112⟩ := row112 (n:=4) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=5) ho h (by omega)
  obtain ⟨b13,e13⟩ := row13 (n:=5) ho h (by omega)

  rw [crest,neg_eq_zero] at hz
  have ecrest := congrArg (fun P : Form k => tube α β (iter 0 4 P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
    Nat.reduceAdd] at ecrest
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 4 1=4 by decide,
    show Nat.choose 4 2=6 by decide,
    show Nat.choose 4 3=4 by decide,
    show Nat.choose 4 4=1 by decide,
    show Nat.choose 4 5=0 by decide,
    show Nat.choose 4 6=0 by decide,
    show Nat.choose 5 1=5 by decide,
    show Nat.choose 5 2=10 by decide,
    show Nat.choose 5 3=10 by decide,
    show Nat.choose 5 4=5 by decide,
    show Nat.choose 5 5=1 by decide,
    show Nat.choose 5 6=0 by decide,
    show Nat.choose 6 2=15 by decide,
    show Nat.choose 6 3=20 by decide,
    show Nat.choose 6 4=15 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
  apply strip_unit (small_unit (n:=2268) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨2 * b + (-21) * b1 + (-42) * b2 + 35 * b111 + 210 * b12 + 49 * b3 + (-105) * b112 + (-42) * b22 + (-126) * b13,?_⟩
  linear_combination 2 * e + (-21) * e1 + (-42) * e2 + 35 * e111 + 210 * e12 + 49 * e3 + (-105) * e112 + (-42) * e22 + (-126) * e13 + 35 * ecrest

theorem floor7w (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m)  :
    lineX α^2 ∣ tube α β (iter 0 5 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=7) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=6) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=5) ho h (by omega)
  obtain ⟨b23,e23⟩ := row23 (n:=5) ho h (by omega)
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 5 0=1 by decide,
    show Nat.choose 5 2=10 by decide,
    show Nat.choose 5 3=10 by decide,
    show Nat.choose 5 5=1 by decide,
    show Nat.choose 5 6=0 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e3 e22 e23
  apply strip_unit (small_unit (n:=756) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨(-1) * b + 7 * b3 + 21 * b22 + (-42) * b23,?_⟩
  linear_combination (-1) * e + 7 * e3 + 21 * e22 + (-42) * e23

theorem floor8t (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m) (hz : crest H = 0) :
    lineX α^2 ∣ tube α β (iter 0 6 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=8) ho h (by omega)
  obtain ⟨b1,e1⟩ := row1 (n:=7) ho h (by omega)
  obtain ⟨b2,e2⟩ := row2 (n:=7) ho h (by omega)
  obtain ⟨b111,e111⟩ := row111 (n:=5) ho h (by omega)
  obtain ⟨b12,e12⟩ := row12 (n:=6) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=7) ho h (by omega)
  obtain ⟨b112,e112⟩ := row112 (n:=5) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=6) ho h (by omega)
  obtain ⟨b13,e13⟩ := row13 (n:=6) ho h (by omega)

  rw [crest,neg_eq_zero] at hz
  have ecrest := congrArg (fun P : Form k => tube α β (iter 0 5 P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
    Nat.reduceAdd] at ecrest
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 5 1=5 by decide,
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
    show Nat.choose 7 2=21 by decide,
    show Nat.choose 7 3=35 by decide,
    show Nat.choose 7 4=35 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 6=28 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
  apply strip_unit (small_unit (n:=504) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨1 * b + (-6) * b1 + (-10) * b2 + 7 * b111 + 42 * b12 + 10 * b3 + (-21) * b112 + (-7) * b22 + (-21) * b13,?_⟩
  linear_combination 1 * e + (-6) * e1 + (-10) * e2 + 7 * e111 + 42 * e12 + 10 * e3 + (-21) * e112 + (-7) * e22 + (-21) * e13 + 7 * ecrest

theorem crest_twice7 (h : lineX α^m ∣ tube α β H) (hm : 7 ≤ m)
    (ho : Raw.index H ≤ 6) (hz : crest H = 0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ 5) :
    lineX α^2 ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  refine lift_dvd (β:=β) hr hd (by decide) ?_
  intro j hj
  by_cases hj₁ : j=5
  · rw [hj₁]
    exact floor7t ho h hm hz
  by_cases hj₂ : j=4
  · rw [hj₂]
    exact floor6w ho h hm
  exact twice_low hr (partial_drop (partial_drop h)) (by omega)


theorem crest_twice8 (h : lineX α^m ∣ tube α β H) (hm : 8 ≤ m)
    (ho : Raw.index H ≤ 6) (hz : crest H = 0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ 6) :
    lineX α^2 ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  refine lift_dvd (β:=β) hr hd (by decide) ?_
  intro j hj
  by_cases hj₁ : j=6
  · rw [hj₁]
    exact floor8t ho h hm hz
  by_cases hj₂ : j=5
  · rw [hj₂]
    exact floor7w ho h hm
  exact twice_low hr (partial_drop (partial_drop h)) (by omega)


end Triple
end Aster71.Contact
end
