-- B5U13
import ProximityPrize.SubmissionLower.Test963ScaledMarch
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Tests
open Aster71.Layers
def ridgeB5U13Part0 : List (ℕ × List RidgeBand) := [
  (100,[⟨100,19996704,0,3284434352,9900,10000,1⟩])]
theorem acceptedB5U13Part0 : ridgeCover 100131402744901817823848301 97658065481395529455274909
  50583582 19996704 1854701619276 25225200000000000000 7650000000 288001 0 100 ridgeB5U13Part0 := by decide +kernel

end Aster71.Tests
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 42000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}
variable {l a₀ w₀ : ℕ} {f τ Y₀ ε κ : ℚ} {v : J → ℕ}
open Aster71.Tests
def B5U13Error (S : Finset J) (e : J → ℕ) : ℚ :=
  61660294572

theorem B5U13_charge :
    costM 5 13 (originRate 5 13) 1440003 630003 = 1793041324704 ∧
    costM 5 13 (originRate 5 13) 5 13 = 19996704 ∧
    costH 5 13 (originRate 5 13) = 50583582 := by
  norm_num [costM,costH,originRate,vRate]

theorem B5U13_margin (ht : Tested B H 5 13 l S y e 7650000000 19996704)
    (hg : Gauge B 5 13 l (originRate 5 13))
    (hs : S.Nonempty) (hn : S.card = 35035000000000000) :
    ExactMargin B 5 13 l 1440000 630000 S e 7650000000 (B5U13Error S e) := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨by unfold B5U13Error;norm_num,28800060/693,by norm_num,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have he := hg.hor
    norm_num [originRate,vRate] at he ⊢
    linarith only [he,hl]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    norm_num [vRate]
  rw [hg.mixed_eq,B5U13_charge.1]
  unfold B5U13Error
  have hx := ht.total_min
  rw [hn] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  linarith only [hy]

theorem B5U13_occ : occupancy 1440000 630000 5 13 0 0 0 1440000 = 97658065481395529455274909 := by
  rw [←occI_eq (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem B5U13_bill {w : J → ℕ}
    (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ 5)
    (hb : ((25225200000000000000:ℚ)/7650000000)*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*19996704) :
    (97658065481395529455274909:ℚ) +
      largeBill 50583582 19996704 0 (1793041324704+B5U13Error S w)
        (25225200000000000000/7650000000) 288001 S w < 100131402744901817823848301 := by
  have hm := mean_bounds hs hw (by positivity) hb
  unfold B5U13Error
  have hq : meanExtra S w ≤ (100:ℚ)/10000 := by
    have hn : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
    have bound (n : ℕ) : 2*((n:ℚ)-1) ≤ ((n:ℚ)-1)*n := by
      by_cases h : n ≤ 1
      · interval_cases n <;> norm_num
      have hh : (2:ℚ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      nlinarith
    have hi := sum_le_sum (s:=S) (fun x _ => bound (w x))
    rw [←mul_sum] at hi
    unfold meanExtra
    rw [div_le_iff₀ hn]
    linarith only [hi,hb,hn]
  have he := ridgeCover.sound acceptedB5U13Part0 (by decide +kernel) (by decide) (by decide) (by decide)
    hs hw (by push_cast;exact hb) (by simpa using hm.1) (by simpa using hq)
    (Or.inl (by decide +kernel)) 0
  norm_num at he ⊢
  exact he

end Aster71.Layers
end

end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 42000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}
variable {l a₀ w₀ : ℕ} {f τ Y₀ ε κ : ℚ} {v : J → ℕ}

variable {σ : ℚ} {P : ℕ → MvPolynomial Coord E → Prop} [Infinite E]

theorem B5U13_deny (hσ : (100131402744901817823848301:ℚ) ≤ σ)
    (hh : Supply T y 1440000 630000 1440000 P σ) (hp : Prior D T y 1440000 630000 0 0 0)
    (hH : TypeCap H 5 13) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H}))
    (hS : S ⊆ T) (hn : S.card = 35035000000000000) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ}, Band B H 5 13 (sRate 5 13) (vRate 13) l →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (7650000000/(l:ℚ)^2) (117200/(l:ℚ))) : False := by
  obtain ⟨B,l,hg⟩ := origin_gauge (u:=13) (b:=5) (by decide) (by decide)
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H 5 13 l S y e 7650000000 19996704 :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,by norm_num,
      hc (hg.band hH hi) e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans B5U13_charge.2.1.le⟩
  have hw (x) (hx : x ∈ S) : 1 ≤ e x ∧ e x ≤ 5 := by
    have hd := ht.model.degree
    rw [hg.first,one_weight] at hd
    exact ⟨hv x hx,(ht.orders x hx).upper.trans hd.le⟩
  have h₀ : 0 < strength B l 5 13 := by
    rw [hg.volume_eq,B5U13_charge.2.2];norm_num
  have hx := hh.exact_account (L:=5) (by decide) le_rfl (by decide) ht hp hS hD
    (B5U13_margin ht hg hS' hn) hS' h₀
  have heq : density 7650000000 S.card = 25225200000000000000/7650000000 := by
    rw [density,hn];norm_num
  have hbud := ht.budget
  rw [heq] at hbud
  have hfinal := B5U13_bill hS' hw hbud
  have hz : costM 5 13 (originRate 5 13) 0 0 = 0 := by simp [costM]
  rw [B5U13_occ,center,hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq,B5U13_charge.1,
    B5U13_charge.2.1,B5U13_charge.2.2,hz,heq] at hx
  rw [show depthBound 1440000 0 0 5 = 288001 by decide] at hx
  norm_num at hx hfinal
  exact hfinal.not_ge (hσ.trans hx)

end Aster71.Layers
end

end
