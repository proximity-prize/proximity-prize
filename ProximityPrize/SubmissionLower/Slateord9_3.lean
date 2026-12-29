import ProximityPrize.SubmissionLower.Slateord9_21
set_option Elab.async false
set_option linter.all false
-- TripleTwice
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section TripleTwice
set_option autoImplicit false
set_option maxHeartbeats 600000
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


def term (α β : k) (H : Form k) (n r : ℕ) :=
  (n.choose r : Form k) * tube α β (iter 0 (n-r) (iter 1 r H))

def pair (α β : k) (H : Form k) (n : ℕ) : ℕ → Form k
  | 0 => term α β H n 0
  | r+1 => term α β H n (r+1) + lineX α * term α β H n r

theorem term_base :
    term α β (pd 0 H) n 0 = term α β H (n+1) 0 := by
  simp only [term,Nat.sub_zero,iter_zero,Nat.choose_zero_right,iter_next 0 n H]

theorem term_step :
    term α β (pd 0 H) n (r+1) + term α β (pd 1 H) n r =
      term α β H (n+1) (r+1) := by
  rw [term,term,term,iter_pd 1 0,←iter_next 0,←iter_next 1 r H,
    Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub]
  by_cases hl : r<n
  · rw [show n-(r+1)+1 = n-r by omega]
    ring
  rw [Nat.choose_eq_zero_of_lt (show n<r+1 by omega),Nat.cast_zero]
  ring

theorem pair_step :
    pair α β (pd 0 H) n (r+1) + pair α β (pd 1 H) n r =
      pair α β H (n+1) (r+1) := by
  cases r with
  | zero => rw [pair,pair,pair,←term_step,term_base];ring
  | succ r =>
    rw [pair,pair,pair,←term_step,←term_step]
    ring

theorem iter_null (n : ℕ) : iter 0 n (0:Form k)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_more,ih,map_zero]

theorem twice (n r : ℕ) (H : Form k) (ho : Raw.index H ≤ r) :
    ∃ B : Form k, lineX α^r * iter 0 n (tube α β H) =
      lineX α^n * (pair α β H n r + lineX α^2 * B) := by
  induction n generalizing r H with
  | zero =>
    cases r with
    | zero => exact ⟨0,by simp [pair,term]⟩
    | succ r =>
      cases r with
      | zero => exact ⟨0,by simp [pair,term]⟩
      | succ r =>
        refine ⟨lineX α^r * tube α β H,?_⟩
        simp [pair,term,Nat.choose_eq_zero_of_lt,pow_succ]
        ring
  | succ n ih =>
    have h0 : Raw.index (pd 0 H) ≤ r := index_lo 0 ho
    rw [iter_jet]
    cases r with
    | zero =>
      have h1 : pd 1 H = 0 := gone (show Raw.index H < (1:Coord).val by exact lt_of_le_of_lt ho (by decide))
      obtain ⟨B,hB⟩ := ih 0 _ h0
      refine ⟨B,?_⟩
      simp only [h1,map_zero,iter_null,pow_zero,one_mul,add_zero,pair,term_base] at hB ⊢
      rw [hB,pow_succ' (lineX α) n,mul_assoc]
    | succ r =>
      have h1 : Raw.index (pd 1 H) ≤ r := (index_lo 1 ho).trans (by simp)
      obtain ⟨B,hB⟩ := ih (r+1) _ h0
      obtain ⟨C',hC⟩ := ih r _ h1
      refine ⟨B+C',?_⟩
      rw [mul_add,show lineX α^(r+1)*(lineX α * iter 0 n (tube α β (pd 0 H))) =
        lineX α * (lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
        hB,pow_succ' (lineX α) r,mul_assoc,hC,←pair_step,pow_succ' (lineX α) n]
      ring

end Triple
end Aster71.Contact
end
end TripleTwice

section TripleMatrix
set_option autoImplicit false
set_option maxHeartbeats 600000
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


theorem iter_scalar (i : Coord) (j s : ℕ) [s.AtLeastTwo] (P : Form k) :
    iter i j (ofNat(s) * P) = ofNat(s) * iter i j P := by
  rw [←map_ofNat cc,iter_factor]
theorem iter_minus (i : Coord) (j : ℕ) (P : Form k) :
    iter i j (-P) = -iter i j P := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iter_more,ih,map_neg,iter_more]
theorem iter_power (i : Coord) (j s : ℕ) (P : Form k) :
    iter i j (lineX α^s * P) = lineX α^s * iter i j P := by
  rw [lineX,←map_pow,iter_factor]

theorem iter_mtwo (i : Coord) (j : ℕ) (P : Form k) :
    iter i j ((-2) * P) = (-2) * iter i j P := by
  simpa only [map_neg,map_ofNat] using iter_factor i j (-2:Polynomial k) P
theorem shift20 : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm ..
theorem shift30 : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm ..
theorem shift32 : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm ..

theorem clean_row (h : lineX α^(n+2) ∣ F)
    (e : F = lineX α^n * (G + lineX α^2 * H)) : lineX α^2 ∣ G := by
  rw [e,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))] at h
  exact (dvd_add_left (dvd_mul_right _ _)).mp h

theorem rowbase (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+0+2 ≤ 6+m) : lineX α^2 ∣
      1 * pair α β (H) n 6 := by
  have hd : lineX α^(n+0+2) ∣ lineX α^6 * iter 0 n (tube α β H) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)
  obtain ⟨b,e⟩ := twice (α:=α) (β:=β) n 6 (H) ho
  apply clean_row (H:=1 * b) hd
  linear_combination 1 * lineX α^0 * e

theorem row1 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+1+2 ≤ 5+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (H)) n 6 + (-2) * pair α β (pd 2 (H)) n 4 := by
  have hd : lineX α^(n+1+2) ∣ lineX α^5 * iter 0 n (pd 1 (tube α β H)) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 h))
  obtain ⟨b0,e0⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b2,e2⟩ := twice (α:=α) (β:=β) n 4 (pd 2 (H)) ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))
  apply clean_row (H:=1 * b0 + (-2) * b2) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 1]
  linear_combination 1 * lineX α^1 * e0 + (-2) * lineX α^1 * e2

theorem row2 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+1+2 ≤ 4+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (H)) n 6 + 6 * pair α β (pd 3 (H)) n 3 := by
  have hd : lineX α^(n+1+2) ∣ lineX α^4 * iter 0 n (pd 2 (tube α β H)) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 2 h))
  obtain ⟨b0,e0⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b3,e3⟩ := twice (α:=α) (β:=β) n 3 (pd 3 (H)) ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))
  apply clean_row (H:=1 * b0 + 6 * b3) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 1]
  linear_combination 1 * lineX α^1 * e0 + 6 * lineX α^1 * e3

theorem row111 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+3+2 ≤ 3+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (pd 0 (H)))) n 6 + (-6) * pair α β (pd 0 (pd 0 (pd 2 (H)))) n 4 + 12 * pair α β (pd 0 (pd 2 (pd 2 (H)))) n 2 + (-8) * pair α β (pd 2 (pd 2 (pd 2 (H)))) n 0 := by
  have hd : lineX α^(n+3+2) ∣ lineX α^3 * iter 0 n (pd 1 (pd 1 (pd 1 (tube α β H)))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 (partial_local 1 h))))
  obtain ⟨b000,e000⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b002,e002⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 2 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b022,e022⟩ := twice (α:=α) (β:=β) n 2 (pd 0 (pd 2 (pd 2 (H)))) ((index_lo 0 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (0:Coord).val ≤ 2))
  obtain ⟨b222,e222⟩ := twice (α:=α) (β:=β) n 0 (pd 2 (pd 2 (pd 2 (H)))) ((index_lo 2 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (2:Coord).val ≤ 0))
  apply clean_row (H:=1 * b000 + (-6) * b002 + 12 * b022 + (-8) * b222) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 3]
  linear_combination 1 * lineX α^3 * e000 + (-6) * lineX α^3 * e002 + 12 * lineX α^3 * e022 + (-8) * lineX α^3 * e222

theorem row12 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 3+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + 6 * pair α β (pd 0 (pd 3 (H))) n 3 + (-2) * pair α β (pd 0 (pd 2 (H))) n 4 + (-12) * pair α β (pd 2 (pd 3 (H))) n 1 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^3 * iter 0 n (pd 1 (pd 2 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 2 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b03,e03⟩ := twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((index_lo 0 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))
  obtain ⟨b02,e02⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b23,e23⟩ := twice (α:=α) (β:=β) n 1 (pd 2 (pd 3 (H))) ((index_lo 2 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (2:Coord).val ≤ 1))
  apply clean_row (H:=1 * b00 + 6 * b03 + (-2) * b02 + (-12) * b23) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + 6 * lineX α^2 * e03 + (-2) * lineX α^2 * e02 + (-12) * lineX α^2 * e23

theorem row3 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+1+2 ≤ 3+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (H)) n 6 := by
  have hd : lineX α^(n+1+2) ∣ lineX α^3 * iter 0 n (pd 3 (tube α β H)) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 3 h))
  obtain ⟨b0,e0⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))
  apply clean_row (H:=1 * b0) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 1]
  linear_combination 1 * lineX α^1 * e0

theorem row112 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+3+2 ≤ 2+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (pd 0 (H)))) n 6 + 6 * pair α β (pd 0 (pd 0 (pd 3 (H)))) n 3 + (-4) * pair α β (pd 0 (pd 0 (pd 2 (H)))) n 4 + (-24) * pair α β (pd 0 (pd 2 (pd 3 (H)))) n 1 + 4 * pair α β (pd 0 (pd 2 (pd 2 (H)))) n 2 := by
  have hd : lineX α^(n+3+2) ∣ lineX α^2 * iter 0 n (pd 1 (pd 1 (pd 2 (tube α β H)))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 (partial_local 2 h))))
  obtain ⟨b000,e000⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b003,e003⟩ := twice (α:=α) (β:=β) n 3 (pd 0 (pd 0 (pd 3 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))
  obtain ⟨b002,e002⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 2 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b023,e023⟩ := twice (α:=α) (β:=β) n 1 (pd 0 (pd 2 (pd 3 (H)))) ((index_lo 0 ((index_lo 2 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (2:Coord).val ≤ 1))).trans (by decide : 1 - (0:Coord).val ≤ 1))
  obtain ⟨b022,e022⟩ := twice (α:=α) (β:=β) n 2 (pd 0 (pd 2 (pd 2 (H)))) ((index_lo 0 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (0:Coord).val ≤ 2))
  apply clean_row (H:=1 * b000 + 6 * b003 + (-4) * b002 + (-24) * b023 + 4 * b022) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 3]
  linear_combination 1 * lineX α^3 * e000 + 6 * lineX α^3 * e003 + (-4) * lineX α^3 * e002 + (-24) * lineX α^3 * e023 + 4 * lineX α^3 * e022

theorem row22 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 2+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + 12 * pair α β (pd 0 (pd 3 (H))) n 3 + 36 * pair α β (pd 3 (pd 3 (H))) n 0 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^2 * iter 0 n (pd 2 (pd 2 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 2 (partial_local 2 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b03,e03⟩ := twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((index_lo 0 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))
  obtain ⟨b33,e33⟩ := twice (α:=α) (β:=β) n 0 (pd 3 (pd 3 (H))) ((index_lo 3 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (3:Coord).val ≤ 0))
  apply clean_row (H:=1 * b00 + 12 * b03 + 36 * b33) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + 12 * lineX α^2 * e03 + 36 * lineX α^2 * e33

theorem row13 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 2+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + (-2) * pair α β (pd 0 (pd 2 (H))) n 4 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^2 * iter 0 n (pd 1 (pd 3 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 3 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b02,e02⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  apply clean_row (H:=1 * b00 + (-2) * b02) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + (-2) * lineX α^2 * e02

theorem row23 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 1+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + 6 * pair α β (pd 0 (pd 3 (H))) n 3 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^1 * iter 0 n (pd 2 (pd 3 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 2 (partial_local 3 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b03,e03⟩ := twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((index_lo 0 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))
  apply clean_row (H:=1 * b00 + 6 * b03) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + 6 * lineX α^2 * e03


end Triple
end Aster71.Contact
end
end TripleMatrix
