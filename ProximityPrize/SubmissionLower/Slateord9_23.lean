import ProximityPrize.SubmissionLower.Slateord9_24
set_option Elab.async false
set_option linter.all false
-- TriplePeak
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section TriplePeak
set_option autoImplicit false
set_option maxHeartbeats 4000000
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


/-- Leading coefficients of the repeated horizontal derivatives vanish. -/
def Sharp (α β : k) (F : Form k) (r N : ℕ) :=
  ∀ n ≤ N, lineX α^(n+1) ∣ lineX α^r * iter 0 n (tube α β F)

theorem from_order (h : lineX α^m ∣ F) (hl : n < m+r) :
    lineX α^(n+1) ∣ lineX α^r * iter 0 n F := by
  apply dvd_trans (pow_dvd_pow (lineX α) (show n+1 ≤ r+m by omega))
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)

theorem ready (h : lineX α^m ∣ tube α β H) (hl : n < m+r) : Sharp α β H r n :=
  fun _ hi => from_order h (lt_of_le_of_lt hi hl)

variable [CharP k 2130706433]

theorem small_unit (hp : 0 < n) (hc : n < 2130706433) : IsUnit (n : Form k) := by
  have hh : (n:k) ≠ 0 := (CharP.cast_eq_zero_iff k 2130706433 n).not.mpr
    (Nat.not_dvd_of_pos_of_lt hp hc)
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hh).map ((cc).comp Polynomial.C)

theorem strip_unit (hu : IsUnit F) (h : H ∣ F * G) : H ∣ G := by
  obtain ⟨q,hq⟩ := hu.exists_left_inv
  have ht := dvd_mul_of_dvd_right h q
  rwa [←mul_assoc,hq,one_mul] at ht

theorem at_top (hr : Raw.index H ≤ r) (hn : n≤14) (hi : r≤n) :
    lineX α^(n+1) ∣ lineX α^r * iter 0 n (tube α β H) ↔
    lineX α ∣ tube α β (iter 0 (n-r) (iter 1 r H)) := by
  obtain ⟨B,hB⟩ := rise (α:=α) (β:=β) n r H hr
  rw [hB,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))]
  have hh : IsUnit (n.choose r : Form k) :=
    small_unit (Nat.choose_pos hi) ((Nat.choose_le_two_pow n r).trans_lt
      ((Nat.pow_le_pow_right (by decide) hn).trans_lt (by decide)))
  constructor
  · intro h
    exact strip_unit hh ((dvd_add_left (dvd_mul_right _ B)).mp h)
  · intro h
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right ..)

theorem Sharp.down (hh : Sharp α β H r (n+1)) (hr : Raw.index H ≤ r) (hn : n+1≤14) :
    Sharp α β (pd 0 H) r n := by
  intro a ha
  by_cases h : r≤a
  · have hx : Raw.index (pd 0 H) ≤ r := index_lo 0 hr
    apply (at_top hx (by omega) h).mpr
    have h₀ := (at_top hr (show a+1≤14 by omega) (show r≤a+1 by omega)).mp
      (hh (a+1) (by omega))
    rw [show a+1-r=a-r+1 by omega,iter_next] at h₀
    rwa [iter_pd]
  exact dvd_trans (pow_dvd_pow _ (show a+1 ≤ r by omega)) (dvd_mul_right ..)

theorem Sharp.smaller (hh : Sharp α β H r n) (hl : m≤n) : Sharp α β H r m :=
  fun a ha => hh a (ha.trans hl)

end Triple
end Aster71.Contact
end
end TriplePeak

section TripleBack
set_option autoImplicit false
set_option maxHeartbeats 4000000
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


def Back (α : k) (F : Form k) (r n : ℕ) :=
  ∀ a ≤ n, lineX α^(a+1) ∣ lineX α^r * iter 0 a F

variable [CharP k 2130706433]
theorem Back.trim {u : Polynomial k} (hu : IsUnit (cc u))
    (h : Back α (lineX α^q * F + cc u * G) r n)
    (hf : Back α F (r+q) n) : Back α G r n := by
  intro a ha
  have h₀ := h a ha
  rw [iter_plus,iter_factor,show lineX α^q=cc ((localX α)^q) by rw [lineX,map_pow],
    iter_factor,map_pow,←lineX,mul_add,←mul_assoc,←pow_add,mul_left_comm _ (cc u)] at h₀
  exact strip_unit hu ((dvd_add_right (hf a ha)).mp h₀)


theorem back2_ (h : Back α (pd 1 (tube α β (H))) r n)
    (h₀ : Back α (tube α β (pd 0 (H))) (r+2) n) :
    Back α (tube α β (pd 2 (H))) r n := by
  have hu : IsUnit (cc (-2)) := by
    rw [map_neg,map_ofNat]
    exact (show IsUnit (2:Form k) from by simpa using small_unit (k:=k) (n:=2) (by decide) (by decide)).neg
  refine Back.trim hu ?_ h₀
  rw [show lineX α^2 * (tube α β (pd 0 (H))) + cc (-2) * (tube α β (pd 2 (H))) =
        pd 1 (tube α β (H)) by
    simp only [jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

theorem back2_1 (h : Back α (pd 1 (pd 1 (tube α β (H)))) r n)
    (h₀ : Back α (pd 1 (tube α β (pd 0 (H)))) (r+2) n) :
    Back α (pd 1 (tube α β (pd 2 (H)))) r n := by
  have hu : IsUnit (cc (-2)) := by
    rw [map_neg,map_ofNat]
    exact (show IsUnit (2:Form k) from by simpa using small_unit (k:=k) (n:=2) (by decide) (by decide)).neg
  refine Back.trim hu ?_ h₀
  rw [show lineX α^2 * (pd 1 (tube α β (pd 0 (H)))) + cc (-2) * (pd 1 (tube α β (pd 2 (H)))) =
        pd 1 (pd 1 (tube α β (H))) by
    simp only [jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

theorem back2_11 (h : Back α (pd 1 (pd 1 (pd 1 (tube α β (H))))) r n)
    (h₀ : Back α (pd 1 (pd 1 (tube α β (pd 0 (H))))) (r+2) n) :
    Back α (pd 1 (pd 1 (tube α β (pd 2 (H))))) r n := by
  have hu : IsUnit (cc (-2)) := by
    rw [map_neg,map_ofNat]
    exact (show IsUnit (2:Form k) from by simpa using small_unit (k:=k) (n:=2) (by decide) (by decide)).neg
  refine Back.trim hu ?_ h₀
  rw [show lineX α^2 * (pd 1 (pd 1 (tube α β (pd 0 (H))))) + cc (-2) * (pd 1 (pd 1 (tube α β (pd 2 (H))))) =
        pd 1 (pd 1 (pd 1 (tube α β (H)))) by
    simp only [jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

theorem back3_ (h : Back α (pd 2 (tube α β (H))) r n)
    (h₀ : Back α (tube α β (pd 0 (H))) (r+3) n) :
    Back α (tube α β (pd 3 (H))) r n := by
  have hu : IsUnit (cc (6)) := by
    rw [map_ofNat]
    exact six_unit (cc)
  refine Back.trim hu ?_ h₀
  rw [show lineX α^3 * (tube α β (pd 0 (H))) + cc (6) * (tube α β (pd 3 (H))) =
        pd 2 (tube α β (H)) by
    simp only [jet2,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

theorem back3_1 (h : Back α (pd 1 (pd 2 (tube α β (H)))) r n)
    (h₀ : Back α (pd 1 (tube α β (pd 0 (H)))) (r+3) n) :
    Back α (pd 1 (tube α β (pd 3 (H)))) r n := by
  have hu : IsUnit (cc (6)) := by
    rw [map_ofNat]
    exact six_unit (cc)
  refine Back.trim hu ?_ h₀
  rw [show lineX α^3 * (pd 1 (tube α β (pd 0 (H)))) + cc (6) * (pd 1 (tube α β (pd 3 (H)))) =
        pd 1 (pd 2 (tube α β (H))) by
    simp only [jet2,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

end Triple
end Aster71.Contact
end
end TripleBack

section TripleEdge
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency true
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

theorem front (h : lineX α^m ∣ F) (hl : n < m+r) : Back α F r n :=
  fun _ hi => from_order h (lt_of_le_of_lt hi hl)

theorem Back.join {v : Polynomial k}
    (hf : Back α F (r+q) n) (hg : Back α G r n) :
    Back α (lineX α^q * F + cc v * G) r n := by
  intro a ha
  rw [iter_plus,iter_factor,show lineX α^q=cc ((localX α)^q) by rw [lineX,map_pow],
    iter_factor,map_pow,←lineX,mul_add,←mul_assoc,←pow_add,mul_left_comm _ (cc v)]
  exact dvd_add (hf a ha) (dvd_mul_of_dvd_right (hg a ha) (cc v))

theorem merge2 (h₀ : Back α (tube α β (pd 0 H)) (r+2) n)
    (h₂ : Back α (tube α β (pd 2 H)) r n) :
    Back α (pd 1 (tube α β H)) r n := by
  simpa only [jet1,map_neg,map_ofNat] using Back.join (v:= -2) h₀ h₂

theorem merge2_1 (h₀ : Back α (pd 1 (tube α β (pd 0 H))) (r+2) n)
    (h₂ : Back α (pd 1 (tube α β (pd 2 H))) r n) :
    Back α (pd 1 (pd 1 (tube α β H))) r n := by
  simpa only [jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,lp,neg_zero,zero_mul,zero_add]
    using Back.join (v:= -2) h₀ h₂

theorem edge (h : lineX α^m ∣ tube α β H) (hm : n+1 ≤ m) (hn : n+3≤14)
    (ho : Raw.index H ≤ 6) :
    Sharp α β (pd 2 (pd 2 (pd 2 H))) 0 n ∧
    Sharp α β (pd 2 (pd 3 H)) 1 (n+1) := by
  have s111_ : Back α (pd 1 (pd 1 (pd 1 (tube α β (H))))) 0 n := front (r:=0) (n:=n) (partial_local 1 (partial_local 1 (partial_local 1 h))) (by omega)
  have s_ : Sharp α β (H) 6 (n+3) := front (r:=6) (n:=(n+3)) h (by omega)
  have s_0 : Sharp α β (pd 0 (H)) 6 (n+2) := Sharp.down (n:=(n+2)) (r:=6) s_ ho (by omega)
  have s_00 : Sharp α β (pd 0 (pd 0 (H))) 6 (n+1) := Sharp.down (n:=(n+1)) (r:=6) s_0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6)) (by omega)
  have s_000 : Sharp α β (pd 0 (pd 0 (pd 0 (H)))) 6 n := Sharp.down (n:=n) (r:=6) s_00 ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6)) (by omega)
  have s1_ : Back α (pd 1 (tube α β (H))) 4 (n+2) := front (r:=4) (n:=(n+2)) (partial_local 1 h) (by omega)
  have s_2 : Sharp α β (pd 2 (H)) 4 (n+2) := back2_ (r:=4) (n:=(n+2)) s1_ s_0
  have s_02 : Sharp α β (pd 0 (pd 2 (H))) 4 (n+1) := Sharp.down (n:=(n+1)) (r:=4) s_2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4)) (by omega)
  have s_20 : Sharp α β (pd 2 (pd 0 (H))) 4 (n+1) := by rw [pderiv_comm 2 0 (H)];exact s_02
  have s_020 : Sharp α β (pd 0 (pd 2 (pd 0 (H)))) 4 n := Sharp.down (n:=n) (r:=4) s_20 ((index_lo 2 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (2:Coord).val ≤ 4)) (by omega)
  have s_200 : Sharp α β (pd 2 (pd 0 (pd 0 (H)))) 4 n := by rw [pderiv_comm 2 0 (pd 0 (H))];exact s_020
  have s1_00 : Back α (pd 1 (tube α β (pd 0 (pd 0 (H))))) 4 n := merge2 (r:=4) (n:=n) s_000 s_200
  have s_002 : Sharp α β (pd 0 (pd 0 (pd 2 (H)))) 4 n := Sharp.down (n:=n) (r:=4) s_02 ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4)) (by omega)
  have s11_ : Back α (pd 1 (pd 1 (tube α β (H)))) 2 (n+1) := front (r:=2) (n:=(n+1)) (partial_local 1 (partial_local 1 h)) (by omega)
  have s1_0 : Back α (pd 1 (tube α β (pd 0 (H)))) 4 (n+1) := merge2 (r:=4) (n:=(n+1)) s_00 s_20
  have s1_2 : Back α (pd 1 (tube α β (pd 2 (H)))) 2 (n+1) := back2_1 (r:=2) (n:=(n+1)) s11_ s1_0
  have s_22 : Sharp α β (pd 2 (pd 2 (H))) 2 (n+1) := back2_ (r:=2) (n:=(n+1)) s1_2 s_02
  have s_022 : Sharp α β (pd 0 (pd 2 (pd 2 (H)))) 2 n := Sharp.down (n:=n) (r:=2) s_22 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2)) (by omega)
  have s_202 : Sharp α β (pd 2 (pd 0 (pd 2 (H)))) 2 n := by rw [pderiv_comm 2 0 (pd 2 (H))];exact s_022
  have s1_02 : Back α (pd 1 (tube α β (pd 0 (pd 2 (H))))) 2 n := merge2 (r:=2) (n:=n) s_002 s_202
  have s1_20 : Back α (pd 1 (tube α β (pd 2 (pd 0 (H))))) 2 n := by rw [pderiv_comm 2 0 (H)];exact s1_02
  have s11_0 : Back α (pd 1 (pd 1 (tube α β (pd 0 (H))))) 2 n := merge2_1 (r:=2) (n:=n) s1_00 s1_20
  have s11_2 : Back α (pd 1 (pd 1 (tube α β (pd 2 (H))))) 0 n := back2_11 (r:=0) (n:=n) s111_ s11_0
  have s1_22 : Back α (pd 1 (tube α β (pd 2 (pd 2 (H))))) 0 n := back2_1 (r:=0) (n:=n) s11_2 s1_02
  have s_222 : Sharp α β (pd 2 (pd 2 (pd 2 (H)))) 0 n := back2_ (r:=0) (n:=n) s1_22 s_022
  have s12_ : Back α (pd 1 (pd 2 (tube α β (H)))) 1 (n+1) := front (r:=1) (n:=(n+1)) (partial_local 1 (partial_local 2 h)) (by omega)
  have s1_3 : Back α (pd 1 (tube α β (pd 3 (H)))) 1 (n+1) := back3_1 (r:=1) (n:=(n+1)) s12_ s1_0
  have s2_ : Back α (pd 2 (tube α β (H))) 3 (n+2) := front (r:=3) (n:=(n+2)) (partial_local 2 h) (by omega)
  have s_3 : Sharp α β (pd 3 (H)) 3 (n+2) := back3_ (r:=3) (n:=(n+2)) s2_ s_0
  have s_03 : Sharp α β (pd 0 (pd 3 (H))) 3 (n+1) := Sharp.down (n:=(n+1)) (r:=3) s_3 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3)) (by omega)
  have s_23 : Sharp α β (pd 2 (pd 3 (H))) 1 (n+1) := back2_ (r:=1) (n:=(n+1)) s1_3 s_03
  exact ⟨s_222,s_23⟩

end Triple
end Aster71.Contact
end
end TripleEdge
