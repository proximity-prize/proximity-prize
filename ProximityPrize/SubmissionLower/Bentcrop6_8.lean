-- B217U89
import ProximityPrize.SubmissionLower.ScaledMarch
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Tests
open Aster71.Layers
def ridgeSmallB217U89 : List (ℕ × List RidgeBand) := [
  (2000,[⟨172,228645757940,217031446252,913518489536,9828,10000,24⟩,
    ⟨519,228645757940,217031446252,393818691606,9481,10172,6⟩,
    ⟨2000,228645757940,217031446252,275103004691,8000,10519,2⟩])]
theorem acceptedSmallB217U89 : ridgeCover 100608352902476340553763291 11080683222153035546018452
  447703720940 228645757940 1589795333160280 172695600000000000000 5947682640 6636 0 2000 ridgeSmallB217U89 := by decide +kernel

def ridgeLargeB217U89 : List (ℕ × List RidgeBand) := [
  (2870,[⟨2870,220312489304,0,1323672099628,10000,12000,38⟩]),
  (4570,[⟨4570,215376406836,0,970306666532,10000,12870,26⟩]),
  (8204,[⟨8204,204824804668,0,669397272173,10000,14570,16⟩]),
  (16208,[⟨16208,181584566981,0,413870800734,10000,18204,8⟩]),
  (24000,[⟨24000,158959887814,0,275103004691,10000,26208,4⟩])]
theorem acceptedLargeB217U89 : ridgeCover 100608352902476340553763291 11080683222153035546018452
  447703720940 228645757940 1591113227390005 172695600000000000000 5947682640 6636 2000 24000 ridgeLargeB217U89 := by decide +kernel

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
def B217U89Error (S : Finset J) (e : J → ℕ) : ℚ :=
  if meanExtra S e ≤ 2000/10000 then 1992479328220 else 3310373557945

theorem B217U89_charge :
    costM 217 89 (originRate 217 89) 1440003 630003 = 1587802853832060 ∧
    costM 217 89 (originRate 217 89) 217 89 = 228645757940 ∧
    costH 217 89 (originRate 217 89) = 447703720940 := by
  norm_num [costM,costH,originRate,vRate]

theorem B217U89_mass (hs : S.Nonempty) (hn : S.card = 239855000000000000)
    (hu : meanExtra S e ≤ 2000/10000) :
    ((∑ x ∈ S,e x:ℕ):ℚ) ≤ 287826000000000000 := by
  unfold meanExtra at hu
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hn] at hu
  rw [Nat.cast_sum]
  norm_num at hu
  linarith

theorem B217U89_margin (ht : Tested B H 217 89 l S y e 5947682640 228645757940)
    (hg : Gauge B 217 89 l (originRate 217 89))
    (hs : S.Nonempty) (hn : S.card = 239855000000000000) :
    ExactMargin B 217 89 l 1440000 630000 S e 5947682640 (B217U89Error S e) := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨by unfold B217U89Error;split <;> norm_num,630003/173,by norm_num,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have he := hg.hor
    norm_num [originRate,vRate] at he ⊢
    linarith only [he,hl]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    norm_num [vRate]
  rw [hg.mixed_eq,B217U89_charge.1]
  unfold B217U89Error
  split
  · rename_i hu
    have hm := B217U89_mass hs hn hu
    linarith only [hm]
  have hx := ht.total_min
  rw [hn] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  linarith only [hy]

theorem B217U89_occ : occupancy 1440000 630000 217 89 0 0 0 1440000 = 11080683222153035546018452 := by
  rw [←occI_eq (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem B217U89_bill {w : J → ℕ}
    (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ 217)
    (hb : ((172695600000000000000:ℚ)/5947682640)*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*228645757940) :
    (11080683222153035546018452:ℚ) +
      largeBill 447703720940 228645757940 0 (1587802853832060+B217U89Error S w)
        (172695600000000000000/5947682640) 6636 S w < 100608352902476340553763291 := by
  have hm := mean_bounds hs hw (by positivity) hb
  unfold B217U89Error
  split
  · rename_i small
    have he := ridgeCover.sound acceptedSmallB217U89 (by decide +kernel) (by decide) (by decide) (by decide)
      hs hw (by push_cast;exact hb) (by simpa using hm.1) (by simpa using small)
      (Or.inl (by decide +kernel)) 0
    norm_num at he ⊢
    exact he
  rename_i large
  have hq : meanExtra S w ≤ (24000:ℚ)/10000 := by linarith only [hm.2]
  have he := ridgeCover.sound acceptedLargeB217U89 (by decide +kernel) (by decide) (by decide) (by decide)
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

theorem B217U89_deny (hσ : (100608352902476340553763291:ℚ) ≤ σ)
    (hh : Supply T y 1440000 630000 1440000 P σ) (hp : Prior D T y 1440000 630000 0 0 0)
    (hH : TypeCap H 217 89) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H}))
    (hS : S ⊆ T) (hn : S.card = 239855000000000000) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ}, Band B H 217 89 (sRate 217 89) (vRate 89) l →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (5947682640/(l:ℚ)^2) (117200/(l:ℚ))) : False := by
  obtain ⟨B,l,hg⟩ := origin_gauge (u:=89) (b:=217) (by decide) (by decide)
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H 217 89 l S y e 5947682640 228645757940 :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,by norm_num,
      hc (hg.band hH hi) e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans B217U89_charge.2.1.le⟩
  have hw (x) (hx : x ∈ S) : 1 ≤ e x ∧ e x ≤ 217 := by
    have hd := ht.model.degree
    rw [hg.first,one_weight] at hd
    exact ⟨hv x hx,(ht.orders x hx).upper.trans hd.le⟩
  have h₀ : 0 < strength B l 217 89 := by
    rw [hg.volume_eq,B217U89_charge.2.2];norm_num
  have hx := hh.exact_account (L:=217) (by decide) le_rfl (by decide) ht hp hS hD
    (B217U89_margin ht hg hS' hn) hS' h₀
  have heq : density 5947682640 S.card = 172695600000000000000/5947682640 := by
    rw [density,hn];norm_num
  have hbud := ht.budget
  rw [heq] at hbud
  have hfinal := B217U89_bill hS' hw hbud
  have hz : costM 217 89 (originRate 217 89) 0 0 = 0 := by simp [costM]
  rw [B217U89_occ,center,hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq,B217U89_charge.1,
    B217U89_charge.2.1,B217U89_charge.2.2,hz,heq] at hx
  rw [show depthBound 1440000 0 0 217 = 6636 by decide] at hx
  norm_num at hx hfinal
  exact hfinal.not_ge (hσ.trans hx)

end Aster71.Layers
end

end
