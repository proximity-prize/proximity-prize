-- SlopeJet
import ProximityPrize.SubmissionLower.Slateord9_16
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section SlopeJet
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
def triad (α β : k) (H : Form k) (n : ℕ) : ℕ → Form k
  | 0 => term α β H n 0
  | 1 => term α β H n 1 + lineX α * term α β H n 0
  | r+2 => term α β H n (r+2) + lineX α * term α β H n (r+1) + lineX α^2 * term α β H n r

theorem triad_step :
    triad α β (pd 0 H) n (r+1) + triad α β (pd 1 H) n r =
      triad α β H (n+1) (r+1) := by
  cases r with
  | zero => rw [triad,triad,triad,←term_step,term_base];ring
  | succ r =>
    cases r with
    | zero => rw [triad,triad,triad,←term_step,←term_step,term_base];ring
    | succ r =>
      rw [triad,triad,triad,←term_step,←term_step,←term_step]
      ring

theorem thrice (n r : ℕ) (H : Form k) (ho : Raw.index H ≤ r) :
    ∃ B : Form k, lineX α^r * iter 0 n (tube α β H) =
      lineX α^n * (triad α β H n r + lineX α^3 * B) := by
  induction n generalizing r H with
  | zero =>
    cases r with
    | zero => exact ⟨0,by simp [triad,term]⟩
    | succ r =>
      cases r with
      | zero => exact ⟨0,by simp [triad,term]⟩
      | succ r =>
        cases r with
        | zero => exact ⟨0,by simp [triad,term]⟩
        | succ r =>
          refine ⟨lineX α^r * tube α β H,?_⟩
          simp [triad,term,Nat.choose_eq_zero_of_lt,pow_succ]
          ring
  | succ n ih =>
    have h0 : Raw.index (pd 0 H) ≤ r := index_lo 0 ho
    rw [iter_jet]
    cases r with
    | zero =>
      have h1 : pd 1 H = 0 := gone (show Raw.index H < (1:Coord).val by exact lt_of_le_of_lt ho (by decide))
      obtain ⟨B,hB⟩ := ih 0 _ h0
      refine ⟨B,?_⟩
      simp only [h1,map_zero,iter_null,pow_zero,one_mul,add_zero,triad,term_base] at hB ⊢
      rw [hB,pow_succ' (lineX α) n,mul_assoc]
    | succ r =>
      have h1 : Raw.index (pd 1 H) ≤ r := (index_lo 1 ho).trans (by simp)
      obtain ⟨B,hB⟩ := ih (r+1) _ h0
      obtain ⟨C',hC⟩ := ih r _ h1
      refine ⟨B+C',?_⟩
      rw [mul_add,show lineX α^(r+1)*(lineX α * iter 0 n (tube α β (pd 0 H))) =
        lineX α * (lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
        hB,pow_succ' (lineX α) r,mul_assoc,hC,←triad_step,pow_succ' (lineX α) n]
      ring

theorem wide_clean (h : lineX α^(n+3) ∣ F)
    (e : F = lineX α^n * (G + lineX α^3 * H)) : lineX α^3 ∣ G := by
  rw [e,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))] at h
  exact (dvd_add_left (dvd_mul_right _ _)).mp h

theorem widebase (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+0+3 ≤ 6+m) : lineX α^3 ∣
      1 * triad α β (H) n 6 := by
  have hd : lineX α^(n+0+3) ∣ lineX α^6 * iter 0 n (tube α β H) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)
  obtain ⟨b,e⟩ := thrice (α:=α) (β:=β) n 6 (H) ho
  apply wide_clean (H:=1 * b) hd
  linear_combination 1 * lineX α^0 * e
theorem wide3 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+1+3 ≤ 3+m) : lineX α^3 ∣
      1 * triad α β (pd 0 (H)) n 6 := by
  have hd : lineX α^(n+1+3) ∣ lineX α^3 * iter 0 n (pd 3 (tube α β H)) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 3 h))
  obtain ⟨b0,e0⟩ := thrice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))
  apply wide_clean (H:=1 * b0) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 1]
  linear_combination 1 * lineX α^1 * e0

end Triple
end Aster71.Contact
end
end SlopeJet

section SlopeRows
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
theorem five_double (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 9 ≤ m) (hz : iter 0 3 (iter 1 6 H)=0) :
    lineX α^2 ∣ tube α β (iter 0 4 (iter 1 5 H)) := by
  obtain ⟨B,hB⟩ := widebase (n:=9) ho h (by omega)
  obtain ⟨G,hG⟩ := wide3 (n:=8) ho h (by omega)
  simp only [triad,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 9 4=126 by decide,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 4=70 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG
  apply strip_unit (small_unit (n:=126) (by decide) (by decide))
  refine ⟨5*B-9*G,?_⟩
  apply mul_left_cancel₀ (lineX_ne α)
  linear_combination 5*hB-9*hG

theorem mixed_double (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 9 ≤ m) (hz : iter 0 3 (iter 1 6 H)=0) :
    lineX α^2 ∣ tube α β (iter 0 4 (iter 1 4 (pd 2 H))) := by
  obtain ⟨B,hB⟩ := rowbase (n:=9) ho h (by omega)
  obtain ⟨G,hG⟩ := row1 (n:=8) ho h (by omega)
  obtain ⟨U,hU⟩ := row13 (n:=7) ho h (by omega)
  simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 4=70 by decide,
    show Nat.choose 8 3=56 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 4=35 by decide,
    show Nat.choose 7 3=35 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG hU
  apply strip_unit (small_unit (n:=1260) (by decide) (by decide))
  refine ⟨8*B-45*G+72*U,?_⟩
  linear_combination 8*hB-45*hG+72*hU

theorem five_single (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m) (hz₀ : iter 0 3 (iter 1 6 H)=0) (hj : j≤1) :
    lineX α ∣ tube α β (iter 0 j (iter 0 4 (iter 1 5 H))) := by
  have hz' : iter 0 4 (iter 1 6 H)=0 := by rw [iter_more,hz₀,map_zero]
  interval_cases j
  · rw [iter_zero]
    have hz := hz₀
    obtain ⟨B,hB⟩ := rowbase (n:=9) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 9 6=84 by decide,
      show Nat.choose 9 5=126 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=126) (by decide) (by decide))
    refine ⟨B,?_⟩
    apply mul_left_cancel₀ (lineX_ne α)
    linear_combination hB
  · rw [iter_one,←iter_more]
    have hz := hz'
    obtain ⟨B,hB⟩ := rowbase (n:=10) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 10 6=210 by decide,
      show Nat.choose 10 5=252 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=252) (by decide) (by decide))
    refine ⟨B,?_⟩
    apply mul_left_cancel₀ (lineX_ne α)
    linear_combination hB

theorem mixed_single (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m) (hz₀ : iter 0 3 (iter 1 6 H)=0) (hj : j≤1) :
    lineX α ∣ tube α β (iter 0 j (iter 0 4 (iter 1 4 (pd 2 H)))) := by
  have hz' : iter 0 4 (iter 1 6 H)=0 := by rw [iter_more,hz₀,map_zero]
  interval_cases j
  · rw [iter_zero]
    have hz := hz₀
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
  · rw [iter_one,←iter_more]
    have hz := hz'
    obtain ⟨B,hB⟩ := row1 (n:=9) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 9 6=84 by decide,
      show Nat.choose 9 5=126 by decide,
      show Nat.choose 9 4=126 by decide,
      show Nat.choose 9 3=84 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=252) (by decide) (by decide))
    refine ⟨126*tube α β (iter 0 5 (iter 1 5 H)) -
      168*tube α β (iter 0 6 (iter 1 3 (pd 2 H))) - lineX α*B,?_⟩
    linear_combination -hB


end Triple
end Aster71.Contact
end
end SlopeRows
