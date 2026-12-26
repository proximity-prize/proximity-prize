-- B215U93
import ProximityPrize.SubmissionLower.ScaledMarch
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Tests
open Aster71.Layers
def ridgeSmallB215U93 : List (ℕ × List RidgeBand) := [
  (2000,[⟨134,255681486900,243169624266,1181496762451,9866,10000,30⟩,
    ⟨298,255681486900,243169624266,559156715071,9702,10134,10⟩,
    ⟨1173,255681486900,243169624266,338513145499,8827,10298,3⟩,
    ⟨2000,255681486900,243169624266,305728937434,8000,11173,2⟩])]
theorem acceptedSmallB215U93 : ridgeCover 100608352902476340553763291 10791222977092038588192015
  501111600780 255681486900 1728168120354469 180457200000000000000 5769155410 6698 0 2000 ridgeSmallB215U93 := by decide +kernel

def ridgeLargeB215U93 : List (ℕ × List RidgeBand) := [
  (2761,[⟨2761,247045173717,0,1498231437046,10000,12000,40⟩]),
  (4236,[⟨4236,242431424371,0,1149541465285,10000,12761,29⟩]),
  (7584,[⟨7584,231958995347,0,794992813845,10000,14236,18⟩]),
  (15420,[⟨15420,207448256448,0,488965165697,10000,17584,9⟩]),
  (24000,[⟨24000,180610311100,0,305728937433,10000,25420,4⟩])]
theorem acceptedLargeB215U93 : ridgeCover 100608352902476340553763291 10791222977092038588192015
  501111600780 255681486900 1729610510122006 180457200000000000000 5769155410 6698 2000 24000 ridgeLargeB215U93 := by decide +kernel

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
def B215U93Error (S : Finset J) (e : J → ℕ) : ℚ :=
  if meanExtra S e ≤ 2000/10000 then 2140352027689 else 3582741795226

theorem B215U93_charge :
    costM 215 93 (originRate 215 93) 1440003 630003 = 1726027768326780 ∧
    costM 215 93 (originRate 215 93) 215 93 = 255681486900 ∧
    costH 215 93 (originRate 215 93) = 501111600780 := by
  norm_num [costM,costH,originRate,vRate]

theorem B215U93_mass (hs : S.Nonempty) (hn : S.card = 250635000000000000)
    (hu : meanExtra S e ≤ 2000/10000) :
    ((∑ x ∈ S,e x:ℕ):ℚ) ≤ 300762000000000000 := by
  unfold meanExtra at hu
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hn] at hu
  rw [Nat.cast_sum]
  norm_num at hu
  linarith

theorem B215U93_margin (ht : Tested B H 215 93 l S y e 5769155410 255681486900)
    (hg : Gauge B 215 93 l (originRate 215 93))
    (hs : S.Nonempty) (hn : S.card = 250635000000000000) :
    ExactMargin B 215 93 l 1440000 630000 S e 5769155410 (B215U93Error S e) := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨by unfold B215U93Error;split <;> norm_num,630003/181,by norm_num,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have he := hg.hor
    norm_num [originRate,vRate] at he ⊢
    linarith only [he,hl]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    norm_num [vRate]
  rw [hg.mixed_eq,B215U93_charge.1]
  unfold B215U93Error
  split
  · rename_i hu
    have hm := B215U93_mass hs hn hu
    linarith only [hm]
  have hx := ht.total_min
  rw [hn] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  linarith only [hy]

theorem B215U93_occ : occupancy 1440000 630000 215 93 0 0 0 1440000 = 10791222977092038588192015 := by
  rw [←occI_eq (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem B215U93_bill {w : J → ℕ}
    (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ 215)
    (hb : ((180457200000000000000:ℚ)/5769155410)*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*255681486900) :
    (10791222977092038588192015:ℚ) +
      largeBill 501111600780 255681486900 0 (1726027768326780+B215U93Error S w)
        (180457200000000000000/5769155410) 6698 S w < 100608352902476340553763291 := by
  have hm := mean_bounds hs hw (by positivity) hb
  unfold B215U93Error
  split
  · rename_i small
    have he := ridgeCover.sound acceptedSmallB215U93 (by decide +kernel) (by decide) (by decide) (by decide)
      hs hw (by push_cast;exact hb) (by simpa using hm.1) (by simpa using small)
      (Or.inl (by decide +kernel)) 0
    norm_num at he ⊢
    exact he
  rename_i large
  have hq : meanExtra S w ≤ (24000:ℚ)/10000 := by linarith only [hm.2]
  have he := ridgeCover.sound acceptedLargeB215U93 (by decide +kernel) (by decide) (by decide) (by decide)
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

theorem B215U93_deny (hσ : (100608352902476340553763291:ℚ) ≤ σ)
    (hh : Supply T y 1440000 630000 1440000 P σ) (hp : Prior D T y 1440000 630000 0 0 0)
    (hH : TypeCap H 215 93) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H}))
    (hS : S ⊆ T) (hn : S.card = 250635000000000000) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ}, Band B H 215 93 (sRate 215 93) (vRate 93) l →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (5769155410/(l:ℚ)^2) (117200/(l:ℚ))) : False := by
  obtain ⟨B,l,hg⟩ := origin_gauge (u:=93) (b:=215) (by decide) (by decide)
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H 215 93 l S y e 5769155410 255681486900 :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,by norm_num,
      hc (hg.band hH hi) e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans B215U93_charge.2.1.le⟩
  have hw (x) (hx : x ∈ S) : 1 ≤ e x ∧ e x ≤ 215 := by
    have hd := ht.model.degree
    rw [hg.first,one_weight] at hd
    exact ⟨hv x hx,(ht.orders x hx).upper.trans hd.le⟩
  have h₀ : 0 < strength B l 215 93 := by
    rw [hg.volume_eq,B215U93_charge.2.2];norm_num
  have hx := hh.exact_account (L:=215) (by decide) le_rfl (by decide) ht hp hS hD
    (B215U93_margin ht hg hS' hn) hS' h₀
  have heq : density 5769155410 S.card = 180457200000000000000/5769155410 := by
    rw [density,hn];norm_num
  have hbud := ht.budget
  rw [heq] at hbud
  have hfinal := B215U93_bill hS' hw hbud
  have hz : costM 215 93 (originRate 215 93) 0 0 = 0 := by simp [costM]
  rw [B215U93_occ,center,hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq,B215U93_charge.1,
    B215U93_charge.2.1,B215U93_charge.2.2,hz,heq] at hx
  rw [show depthBound 1440000 0 0 215 = 6698 by decide] at hx
  norm_num at hx hfinal
  exact hfinal.not_ge (hσ.trans hx)

end Aster71.Layers
end

end
