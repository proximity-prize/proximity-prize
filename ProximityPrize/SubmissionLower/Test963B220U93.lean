-- B220U93
import ProximityPrize.SubmissionLower.Test963ScaledMarch
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Tests
open Aster71.Layers
def ridgeB220U93Part0 : List (ℕ × List RidgeBand) := [
  (2000,[⟨119,263094740100,256682514169,801647977643,9881,10000,17⟩,
    ⟨205,263094740100,250270288239,671345134515,9795,10119,13⟩,
    ⟨408,263094740100,250270288239,478365989031,9592,10205,7⟩,
    ⟨2000,256682514169,250270288239,416988162426,10000,10408,5⟩])]
theorem acceptedB220U93Part0 : ridgeCover 100131402744901817823848301 10711536565697383818350666
  515637828180 263094740100 1766080842348061 180457200000000000000 5628535300 6546 0 2000 ridgeB220U93Part0 := by decide +kernel

def ridgeB220U93Part1 : List (ℕ × List RidgeBand) := [
  (4103,[⟨449,263094740100,0,1304228627718,9551,12000,34⟩,
    ⟨464,263094740100,236785377108,538256179219,9536,10449,9⟩,
    ⟨476,263094740100,236785377108,537909919019,9524,10464,9⟩,
    ⟨486,263094740100,236785377108,537621368852,9514,10476,9⟩,
    ⟨551,263094740100,236785377108,505451231360,9449,10486,8⟩,
    ⟨693,263094740100,236785377108,471969793666,9307,10551,7⟩,
    ⟨1161,263094740100,236785377108,404788902594,8839,10693,5⟩,
    ⟨4103,249940058604,236785377108,378184577210,10000,11161,4⟩]),
  (11798,[⟨1646,263094740100,0,664852755760,8354,14103,15⟩,
    ⟨1735,263094740100,187443298574,448584405698,8265,11646,7⟩,
    ⟨1811,263094740100,187443298574,446878753600,8189,11735,7⟩,
    ⟨2181,263094740100,187443298574,413506323746,7819,11811,6⟩,
    ⟨3030,263094740100,187443298574,374827776935,6970,12181,5⟩,
    ⟨11798,225269019337,187443298574,353513537943,10000,13030,4⟩]),
  (23677,[⟨23677,187183603424,0,347489251681,10000,21798,5⟩])]
theorem acceptedB220U93Part1 : ridgeCover 100131402744901817823848301 10711536565697383818350666
  515637828180 263094740100 1767578340805217 180457200000000000000 5628535300 6546 2000 23677 ridgeB220U93Part1 := by decide +kernel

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
def B220U93Error (S : Finset J) (e : J → ℕ) : ℚ :=
  if meanExtra S e ≤ 2000/10000 then 2217739853881 else
  3715238311037

theorem B220U93_charge :
    costM 220 93 (originRate 220 93) 1440003 630003 = 1763863102494180 ∧
    costM 220 93 (originRate 220 93) 220 93 = 263094740100 ∧
    costH 220 93 (originRate 220 93) = 515637828180 := by
  norm_num [costM,costH,originRate,vRate]

theorem B220U93_margin (ht : Tested B H 220 93 l S y e 5628535300 263094740100)
    (hg : Gauge B 220 93 l (originRate 220 93))
    (hs : S.Nonempty) (hn : S.card = 250635000000000000) :
    ExactMargin B 220 93 l 1440000 630000 S e 5628535300 (B220U93Error S e) := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨by unfold B220U93Error;split_ifs <;> norm_num,630003/181,by norm_num,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have he := hg.hor
    norm_num [originRate,vRate] at he ⊢
    linarith only [he,hl]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    norm_num [vRate]
  rw [hg.mixed_eq,B220U93_charge.1]
  unfold B220U93Error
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

theorem B220U93_occ : occupancy 1440000 630000 220 93 0 0 0 1440000 = 10711536565697383818350666 := by
  rw [←occI_eq (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem B220U93_bill {w : J → ℕ}
    (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ 220)
    (hb : ((180457200000000000000:ℚ)/5628535300)*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*263094740100) :
    (10711536565697383818350666:ℚ) +
      largeBill 515637828180 263094740100 0 (1763863102494180+B220U93Error S w)
        (180457200000000000000/5628535300) 6546 S w < 100131402744901817823848301 := by
  have hm := mean_bounds hs hw (by positivity) hb
  unfold B220U93Error
  split
  · rename_i hq
    have he := ridgeCover.sound acceptedB220U93Part0 (by decide +kernel) (by decide) (by decide) (by decide)
      hs hw (by push_cast;exact hb) (by simpa using hm.1) (by simpa using hq)
      (Or.inl (by decide +kernel)) 0
    norm_num at he ⊢
    exact he
  rename_i above1
  have hq : meanExtra S w ≤ (23677:ℚ)/10000 := by linarith only [hm.2]
  have he := ridgeCover.sound acceptedB220U93Part1 (by decide +kernel) (by decide) (by decide) (by decide)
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

theorem B220U93_deny (hσ : (100131402744901817823848301:ℚ) ≤ σ)
    (hh : Supply T y 1440000 630000 1440000 P σ) (hp : Prior D T y 1440000 630000 0 0 0)
    (hH : TypeCap H 220 93) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H}))
    (hS : S ⊆ T) (hn : S.card = 250635000000000000) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ}, Band B H 220 93 (sRate 220 93) (vRate 93) l →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (5628535300/(l:ℚ)^2) (117200/(l:ℚ))) : False := by
  obtain ⟨B,l,hg⟩ := origin_gauge (u:=93) (b:=220) (by decide) (by decide)
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H 220 93 l S y e 5628535300 263094740100 :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,by norm_num,
      hc (hg.band hH hi) e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans B220U93_charge.2.1.le⟩
  have hw (x) (hx : x ∈ S) : 1 ≤ e x ∧ e x ≤ 220 := by
    have hd := ht.model.degree
    rw [hg.first,one_weight] at hd
    exact ⟨hv x hx,(ht.orders x hx).upper.trans hd.le⟩
  have h₀ : 0 < strength B l 220 93 := by
    rw [hg.volume_eq,B220U93_charge.2.2];norm_num
  have hx := hh.exact_account (L:=220) (by decide) le_rfl (by decide) ht hp hS hD
    (B220U93_margin ht hg hS' hn) hS' h₀
  have heq : density 5628535300 S.card = 180457200000000000000/5628535300 := by
    rw [density,hn];norm_num
  have hbud := ht.budget
  rw [heq] at hbud
  have hfinal := B220U93_bill hS' hw hbud
  have hz : costM 220 93 (originRate 220 93) 0 0 = 0 := by simp [costM]
  rw [B220U93_occ,center,hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq,B220U93_charge.1,
    B220U93_charge.2.1,B220U93_charge.2.2,hz,heq] at hx
  rw [show depthBound 1440000 0 0 220 = 6546 by decide] at hx
  norm_num at hx hfinal
  exact hfinal.not_ge (hσ.trans hx)

end Aster71.Layers
end

end
