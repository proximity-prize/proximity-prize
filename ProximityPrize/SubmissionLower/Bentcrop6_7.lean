-- B216U93
import ProximityPrize.SubmissionLower.ScaledMarch
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Tests
open Aster71.Layers
def ridgeSmallB216U93 : List (ℕ × List RidgeBand) := [
  (1745,[⟨73,257164137540,246247537392,1747627261868,9927,10000,48⟩,
    ⟨124,257164137540,246247537392,813216336689,9876,10073,18⟩,
    ⟨200,257164137540,246247537392,594358835508,9800,10124,11⟩,
    ⟨415,257164137540,246247537392,437053442551,9585,10200,6⟩,
    ⟨1745,257164137540,246247537392,308806850559,8255,10415,2⟩]),
  (2000,[⟨2000,250908206223,0,1689772409051,10000,11745,46⟩])]
theorem acceptedSmallB216U93 : ridgeCover 100608352902476340553763291 10775285623815440057529463
  504016846260 257164137540 1735739873808450 180457200000000000000 5769155410 6667 0 2000 ridgeSmallB216U93 := by decide +kernel

def ridgeLargeB216U93 : List (ℕ × List RidgeBand) := [
  (2450,[⟨2450,249500621677,0,1500686885006,10000,12000,40⟩]),
  (3293,[⟨3293,246863746627,0,1279092413874,10000,12450,33⟩]),
  (5120,[⟨5120,241148953369,0,991860711367,10000,13293,24⟩]),
  (9273,[⟨9273,228158511990,0,697353360739,10000,15120,15⟩]),
  (18984,[⟨18984,197782837482,0,416740433565,10000,19273,7⟩]),
  (24000,[⟨24000,182092961740,0,307211588073,10000,28984,4⟩])]
theorem acceptedLargeB216U93 : ridgeCover 100608352902476340553763291 10775285623815440057529463
  504016846260 257164137540 1737189637551522 180457200000000000000 5769155410 6667 2000 24000 ridgeLargeB216U93 := by decide +kernel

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
def B216U93Error (S : Finset J) (e : J → ℕ) : ℚ :=
  if meanExtra S e ≤ 2000/10000 then 2145038648190 else 3594802391262

theorem B216U93_charge :
    costM 216 93 (originRate 216 93) 1440003 630003 = 1733594835160260 ∧
    costM 216 93 (originRate 216 93) 216 93 = 257164137540 ∧
    costH 216 93 (originRate 216 93) = 504016846260 := by
  norm_num [costM,costH,originRate,vRate]

theorem B216U93_mass (hs : S.Nonempty) (hn : S.card = 250635000000000000)
    (hu : meanExtra S e ≤ 2000/10000) :
    ((∑ x ∈ S,e x:ℕ):ℚ) ≤ 300762000000000000 := by
  unfold meanExtra at hu
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hn] at hu
  rw [Nat.cast_sum]
  norm_num at hu
  linarith

theorem B216U93_margin (ht : Tested B H 216 93 l S y e 5769155410 257164137540)
    (hg : Gauge B 216 93 l (originRate 216 93))
    (hs : S.Nonempty) (hn : S.card = 250635000000000000) :
    ExactMargin B 216 93 l 1440000 630000 S e 5769155410 (B216U93Error S e) := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨by unfold B216U93Error;split <;> norm_num,630003/181,by norm_num,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have he := hg.hor
    norm_num [originRate,vRate] at he ⊢
    linarith only [he,hl]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    norm_num [vRate]
  rw [hg.mixed_eq,B216U93_charge.1]
  unfold B216U93Error
  split
  · rename_i hu
    have hm := B216U93_mass hs hn hu
    linarith only [hm]
  have hx := ht.total_min
  rw [hn] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  linarith only [hy]

theorem B216U93_occ : occupancy 1440000 630000 216 93 0 0 0 1440000 = 10775285623815440057529463 := by
  rw [←occI_eq (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem B216U93_bill {w : J → ℕ}
    (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ 216)
    (hb : ((180457200000000000000:ℚ)/5769155410)*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*257164137540) :
    (10775285623815440057529463:ℚ) +
      largeBill 504016846260 257164137540 0 (1733594835160260+B216U93Error S w)
        (180457200000000000000/5769155410) 6667 S w < 100608352902476340553763291 := by
  have hm := mean_bounds hs hw (by positivity) hb
  unfold B216U93Error
  split
  · rename_i small
    have he := ridgeCover.sound acceptedSmallB216U93 (by decide +kernel) (by decide) (by decide) (by decide)
      hs hw (by push_cast;exact hb) (by simpa using hm.1) (by simpa using small)
      (Or.inl (by decide +kernel)) 0
    norm_num at he ⊢
    exact he
  rename_i large
  have hq : meanExtra S w ≤ (24000:ℚ)/10000 := by linarith only [hm.2]
  have he := ridgeCover.sound acceptedLargeB216U93 (by decide +kernel) (by decide) (by decide) (by decide)
    hs hw (by push_cast;exact hb) (by push_cast;linarith only [large]) (by simpa using hq)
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

theorem B216U93_deny (hσ : (100608352902476340553763291:ℚ) ≤ σ)
    (hh : Supply T y 1440000 630000 1440000 P σ) (hp : Prior D T y 1440000 630000 0 0 0)
    (hH : TypeCap H 216 93) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H}))
    (hS : S ⊆ T) (hn : S.card = 250635000000000000) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ}, Band B H 216 93 (sRate 216 93) (vRate 93) l →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (5769155410/(l:ℚ)^2) (117200/(l:ℚ))) : False := by
  obtain ⟨B,l,hg⟩ := origin_gauge (u:=93) (b:=216) (by decide) (by decide)
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H 216 93 l S y e 5769155410 257164137540 :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,by norm_num,
      hc (hg.band hH hi) e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans B216U93_charge.2.1.le⟩
  have hw (x) (hx : x ∈ S) : 1 ≤ e x ∧ e x ≤ 216 := by
    have hd := ht.model.degree
    rw [hg.first,one_weight] at hd
    exact ⟨hv x hx,(ht.orders x hx).upper.trans hd.le⟩
  have h₀ : 0 < strength B l 216 93 := by
    rw [hg.volume_eq,B216U93_charge.2.2];norm_num
  have hx := hh.exact_account (L:=216) (by decide) le_rfl (by decide) ht hp hS hD
    (B216U93_margin ht hg hS' hn) hS' h₀
  have heq : density 5769155410 S.card = 180457200000000000000/5769155410 := by
    rw [density,hn];norm_num
  have hbud := ht.budget
  rw [heq] at hbud
  have hfinal := B216U93_bill hS' hw hbud
  have hz : costM 216 93 (originRate 216 93) 0 0 = 0 := by simp [costM]
  rw [B216U93_occ,center,hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq,B216U93_charge.1,
    B216U93_charge.2.1,B216U93_charge.2.2,hz,heq] at hx
  rw [show depthBound 1440000 0 0 216 = 6667 by decide] at hx
  norm_num at hx hfinal
  exact hfinal.not_ge (hσ.trans hx)

end Aster71.Layers
end

end
