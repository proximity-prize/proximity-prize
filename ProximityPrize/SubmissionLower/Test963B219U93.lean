-- B219U93
import ProximityPrize.SubmissionLower.Test963ScaledMarch
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Tests
open Aster71.Layers
def ridgeB219U93Part0 : List (ℕ × List RidgeBand) := [
  (2000,[⟨235,261612089460,255199863529,543381327401,9765,10000,9⟩,
    ⟨838,261612089460,248787637599,379109717406,9162,10235,4⟩,
    ⟨2000,255199863529,248787637599,351383252483,10000,10838,3⟩])]
theorem acceptedB219U93Part0 : ridgeCover 100131402744901817823848301 10727473728324661576835969
  512732582700 261612089460 1758509013290384 180457200000000000000 5628535300 6576 0 2000 ridgeB219U93Part0 := by decide +kernel

def ridgeB219U93Part1 : List (ℕ × List RidgeBand) := [
  (5199,[⟨511,261612089460,0,1265564685021,9489,12000,33⟩,
    ⟨542,261612089460,228274926848,564846253702,9458,10511,10⟩,
    ⟨618,261612089460,228274926848,532329856010,9382,10542,9⟩,
    ⟨754,261612089460,228274926848,498761853265,9246,10618,8⟩,
    ⟨1139,261612089460,228274926848,432068291364,8861,10754,6⟩,
    ⟨5199,244943508154,228274926848,405249156411,10000,11139,5⟩]),
  (16613,[⟨2660,261612089460,0,520473650265,7340,15199,11⟩,
    ⟨3028,261612089460,155085780080,395730207018,6972,12660,6⟩,
    ⟨3979,261612089460,155085780080,358132120276,6021,13028,5⟩,
    ⟨7986,261612089460,155085780080,280983423996,2014,13979,3⟩,
    ⟨16613,208348934770,155085780080,304532323724,10000,17986,3⟩]),
  (23600,[⟨23600,185947823483,0,314192342089,10000,26613,4⟩])]
theorem acceptedB219U93Part1 : ridgeCover 100131402744901817823848301 10727473728324661576835969
  512732582700 261612089460 1759999055505442 180457200000000000000 5628535300 6576 2000 23600 ridgeB219U93Part1 := by decide +kernel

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
def B219U93Error (S : Finset J) (e : J → ℕ) : ℚ :=
  if meanExtra S e ≤ 2000/10000 then 2212977629684 else
  3703019844742

theorem B219U93_charge :
    costM 219 93 (originRate 219 93) 1440003 630003 = 1756296035660700 ∧
    costM 219 93 (originRate 219 93) 219 93 = 261612089460 ∧
    costH 219 93 (originRate 219 93) = 512732582700 := by
  norm_num [costM,costH,originRate,vRate]

theorem B219U93_margin (ht : Tested B H 219 93 l S y e 5628535300 261612089460)
    (hg : Gauge B 219 93 l (originRate 219 93))
    (hs : S.Nonempty) (hn : S.card = 250635000000000000) :
    ExactMargin B 219 93 l 1440000 630000 S e 5628535300 (B219U93Error S e) := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨by unfold B219U93Error;split_ifs <;> norm_num,630003/181,by norm_num,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have he := hg.hor
    norm_num [originRate,vRate] at he ⊢
    linarith only [he,hl]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    norm_num [vRate]
  rw [hg.mixed_eq,B219U93_charge.1]
  unfold B219U93Error
  split
  · rename_i hu
    unfold meanExtra at hu
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hn] at hu
    rw [Nat.cast_sum]
    norm_num at hu
    linarith only [hu]
  have hx := ht.total_min
  rw [hn] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  linarith only [hy]

theorem B219U93_occ : occupancy 1440000 630000 219 93 0 0 0 1440000 = 10727473728324661576835969 := by
  rw [←occI_eq (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem B219U93_bill {w : J → ℕ}
    (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ 219)
    (hb : ((180457200000000000000:ℚ)/5628535300)*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*261612089460) :
    (10727473728324661576835969:ℚ) +
      largeBill 512732582700 261612089460 0 (1756296035660700+B219U93Error S w)
        (180457200000000000000/5628535300) 6576 S w < 100131402744901817823848301 := by
  have hm := mean_bounds hs hw (by positivity) hb
  unfold B219U93Error
  split
  · rename_i hq
    have he := ridgeCover.sound acceptedB219U93Part0 (by decide +kernel) (by decide) (by decide) (by decide)
      hs hw (by push_cast;exact hb) (by simpa using hm.1) (by simpa using hq)
      (Or.inl (by decide +kernel)) 0
    norm_num at he ⊢
    exact he
  rename_i above1
  have hq : meanExtra S w ≤ (23600:ℚ)/10000 := by linarith only [hm.2]
  have he := ridgeCover.sound acceptedB219U93Part1 (by decide +kernel) (by decide) (by decide) (by decide)
    hs hw (by push_cast;exact hb) (by push_cast;linarith only [above1]) (by simpa using hq)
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

theorem B219U93_deny (hσ : (100131402744901817823848301:ℚ) ≤ σ)
    (hh : Supply T y 1440000 630000 1440000 P σ) (hp : Prior D T y 1440000 630000 0 0 0)
    (hH : TypeCap H 219 93) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H}))
    (hS : S ⊆ T) (hn : S.card = 250635000000000000) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ}, Band B H 219 93 (sRate 219 93) (vRate 93) l →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (5628535300/(l:ℚ)^2) (117200/(l:ℚ))) : False := by
  obtain ⟨B,l,hg⟩ := origin_gauge (u:=93) (b:=219) (by decide) (by decide)
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H 219 93 l S y e 5628535300 261612089460 :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,by norm_num,
      hc (hg.band hH hi) e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans B219U93_charge.2.1.le⟩
  have hw (x) (hx : x ∈ S) : 1 ≤ e x ∧ e x ≤ 219 := by
    have hd := ht.model.degree
    rw [hg.first,one_weight] at hd
    exact ⟨hv x hx,(ht.orders x hx).upper.trans hd.le⟩
  have h₀ : 0 < strength B l 219 93 := by
    rw [hg.volume_eq,B219U93_charge.2.2];norm_num
  have hx := hh.exact_account (L:=219) (by decide) le_rfl (by decide) ht hp hS hD
    (B219U93_margin ht hg hS' hn) hS' h₀
  have heq : density 5628535300 S.card = 180457200000000000000/5628535300 := by
    rw [density,hn];norm_num
  have hbud := ht.budget
  rw [heq] at hbud
  have hfinal := B219U93_bill hS' hw hbud
  have hz : costM 219 93 (originRate 219 93) 0 0 = 0 := by simp [costM]
  rw [B219U93_occ,center,hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq,B219U93_charge.1,
    B219U93_charge.2.1,B219U93_charge.2.2,hz,heq] at hx
  rw [show depthBound 1440000 0 0 219 = 6576 by decide] at hx
  norm_num at hx hfinal
  exact hfinal.not_ge (hσ.trans hx)

end Aster71.Layers
end

end
