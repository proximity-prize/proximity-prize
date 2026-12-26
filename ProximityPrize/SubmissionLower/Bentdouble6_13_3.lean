-- B217U93
import ProximityPrize.SubmissionLower.ScaledMarch
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Tests
open Aster71.Layers
def ridgeSmallB217U93 : List (ℕ × List RidgeBand) := [
  (539,[⟨22,258646788180,255274841200,1819188855117,9978,10000,50⟩,
    ⟨38,258646788180,255274841200,819541078168,9962,10022,18⟩,
    ⟨62,258646788180,255274841200,600589738017,9938,10038,11⟩,
    ⟨130,258646788180,255274841200,443884914466,9870,10062,6⟩,
    ⟨539,258646788180,255274841200,317834154367,9461,10130,2⟩]),
  (715,[⟨50,258646788180,0,4647026208523,9950,10539,141⟩,
    ⟨63,258646788180,254173797288,662720519888,9937,10050,13⟩,
    ⟨86,258646788180,254173797288,568753303546,9914,10063,10⟩,
    ⟨142,258646788180,254173797288,474495186399,9858,10086,7⟩,
    ⟨715,254173797288,0,6757558477161,10142,10539,205⟩]),
  (868,[⟨73,258646788180,0,3519034872647,9927,10715,105⟩,
    ⟨88,258646788180,253216639797,599695139839,9912,10073,11⟩,
    ⟨117,258646788180,253216639797,536869949591,9883,10088,9⟩,
    ⟨205,258646788180,253216639797,442477329920,9795,10117,6⟩,
    ⟨868,253216639797,0,5328638077162,10205,10715,159⟩]),
  (1049,[⟨98,258646788180,0,2922334759769,9902,10868,86⟩,
    ⟨115,258646788180,252084316228,567846193506,9885,10098,10⟩,
    ⟨141,258646788180,252084316228,536194309009,9859,10115,9⟩,
    ⟨237,258646788180,252084316228,441876760514,9763,10141,6⟩,
    ⟨1049,252084316228,0,4350770325091,10237,10868,128⟩]),
  (1283,[⟨133,258646788180,0,2419101388727,9867,11049,70⟩,
    ⟨143,258646788180,250620428300,566970363121,9857,10133,10⟩,
    ⟨184,258646788180,250620428300,504279675397,9816,10143,8⟩,
    ⟨294,258646788180,250620428300,440806996259,9706,10184,6⟩,
    ⟨1283,250620428300,0,3695943226384,10294,11049,107⟩]),
  (1731,[⟨187,258646788180,0,2008246227472,9813,11283,57⟩,
    ⟨205,258646788180,247817771070,534392600790,9795,10187,9⟩,
    ⟨246,258646788180,247817771070,502728204431,9754,10205,8⟩,
    ⟨376,258646788180,247817771070,439268037155,9624,10246,6⟩,
    ⟨1731,247817771070,0,3103925678096,10376,11283,88⟩]),
  (2000,[⟨320,258646788180,0,1500073798655,9680,11731,41⟩,
    ⟨563,258646788180,246134925546,406239847768,9437,10320,5⟩,
    ⟨2000,246134925546,0,2492902610468,10563,11731,68⟩])]
theorem acceptedSmallB217U93 : ridgeCover 100608352902476340553763291 10759348285892314139787910
  506922091740 258646788180 1743311617045095 180457200000000000000 5769155410 6636 0 2000 ridgeSmallB217U93 := by decide +kernel

def ridgeLargeB217U93 : List (ℕ × List RidgeBand) := [
  (2088,[⟨2088,252115595885,0,1534581515797,10000,12000,41⟩]),
  (2266,[⟨2266,251558817998,0,1471465424744,10000,12088,39⟩]),
  (2605,[⟨2605,250498437640,0,1376566074636,10000,12266,36⟩]),
  (3311,[⟨3311,248290093885,0,1217959447965,10000,12605,31⟩]),
  (4868,[⟨4868,243419851355,0,994131609353,10000,13311,24⟩]),
  (8426,[⟨8426,232290549542,0,732765054874,10000,14868,16⟩]),
  (16959,[⟨16959,205599618580,0,455836871246,10000,18426,8⟩]),
  (24000,[⟨24000,183575612380,0,308694238713,10000,26959,4⟩])]
theorem acceptedLargeB217U93 : ridgeCover 100608352902476340553763291 10759348285892314139787910
  506922091740 258646788180 1744768761310599 180457200000000000000 5769155410 6636 2000 24000 ridgeLargeB217U93 := by decide +kernel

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
def B217U93Error (S : Finset J) (e : J → ℕ) : ℚ :=
  if meanExtra S e ≤ 2000/10000 then 2149715051355 else 3606859316859

theorem B217U93_charge :
    costM 217 93 (originRate 217 93) 1440003 630003 = 1741161901993740 ∧
    costM 217 93 (originRate 217 93) 217 93 = 258646788180 ∧
    costH 217 93 (originRate 217 93) = 506922091740 := by
  norm_num [costM,costH,originRate,vRate]

theorem B217U93_mass (hs : S.Nonempty) (hn : S.card = 250635000000000000)
    (hu : meanExtra S e ≤ 2000/10000) :
    ((∑ x ∈ S,e x:ℕ):ℚ) ≤ 300762000000000000 := by
  unfold meanExtra at hu
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hn] at hu
  rw [Nat.cast_sum]
  norm_num at hu
  linarith

theorem B217U93_margin (ht : Tested B H 217 93 l S y e 5769155410 258646788180)
    (hg : Gauge B 217 93 l (originRate 217 93))
    (hs : S.Nonempty) (hn : S.card = 250635000000000000) :
    ExactMargin B 217 93 l 1440000 630000 S e 5769155410 (B217U93Error S e) := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨by unfold B217U93Error;split <;> norm_num,630003/181,by norm_num,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have he := hg.hor
    norm_num [originRate,vRate] at he ⊢
    linarith only [he,hl]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    norm_num [vRate]
  rw [hg.mixed_eq,B217U93_charge.1]
  unfold B217U93Error
  split
  · rename_i hu
    have hm := B217U93_mass hs hn hu
    linarith only [hm]
  have hx := ht.total_min
  rw [hn] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  linarith only [hy]

theorem B217U93_occ : occupancy 1440000 630000 217 93 0 0 0 1440000 = 10759348285892314139787910 := by
  rw [←occI_eq (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem B217U93_bill {w : J → ℕ}
    (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ 217)
    (hb : ((180457200000000000000:ℚ)/5769155410)*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*258646788180) :
    (10759348285892314139787910:ℚ) +
      largeBill 506922091740 258646788180 0 (1741161901993740+B217U93Error S w)
        (180457200000000000000/5769155410) 6636 S w < 100608352902476340553763291 := by
  have hm := mean_bounds hs hw (by positivity) hb
  unfold B217U93Error
  split
  · rename_i small
    have he := ridgeCover.sound acceptedSmallB217U93 (by decide +kernel) (by decide) (by decide) (by decide)
      hs hw (by push_cast;exact hb) (by simpa using hm.1) (by simpa using small)
      (Or.inl (by decide +kernel)) 0
    norm_num at he ⊢
    exact he
  rename_i large
  have hq : meanExtra S w ≤ (24000:ℚ)/10000 := by linarith only [hm.2]
  have he := ridgeCover.sound acceptedLargeB217U93 (by decide +kernel) (by decide) (by decide) (by decide)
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

theorem B217U93_deny (hσ : (100608352902476340553763291:ℚ) ≤ σ)
    (hh : Supply T y 1440000 630000 1440000 P σ) (hp : Prior D T y 1440000 630000 0 0 0)
    (hH : TypeCap H 217 93) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H}))
    (hS : S ⊆ T) (hn : S.card = 250635000000000000) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ}, Band B H 217 93 (sRate 217 93) (vRate 93) l →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (5769155410/(l:ℚ)^2) (117200/(l:ℚ))) : False := by
  obtain ⟨B,l,hg⟩ := origin_gauge (u:=93) (b:=217) (by decide) (by decide)
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H 217 93 l S y e 5769155410 258646788180 :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,by norm_num,
      hc (hg.band hH hi) e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans B217U93_charge.2.1.le⟩
  have hw (x) (hx : x ∈ S) : 1 ≤ e x ∧ e x ≤ 217 := by
    have hd := ht.model.degree
    rw [hg.first,one_weight] at hd
    exact ⟨hv x hx,(ht.orders x hx).upper.trans hd.le⟩
  have h₀ : 0 < strength B l 217 93 := by
    rw [hg.volume_eq,B217U93_charge.2.2];norm_num
  have hx := hh.exact_account (L:=217) (by decide) le_rfl (by decide) ht hp hS hD
    (B217U93_margin ht hg hS' hn) hS' h₀
  have heq : density 5769155410 S.card = 180457200000000000000/5769155410 := by
    rw [density,hn];norm_num
  have hbud := ht.budget
  rw [heq] at hbud
  have hfinal := B217U93_bill hS' hw hbud
  have hz : costM 217 93 (originRate 217 93) 0 0 = 0 := by simp [costM]
  rw [B217U93_occ,center,hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq,B217U93_charge.1,
    B217U93_charge.2.1,B217U93_charge.2.2,hz,heq] at hx
  rw [show depthBound 1440000 0 0 217 = 6636 by decide] at hx
  norm_num at hx hfinal
  exact hfinal.not_ge (hσ.trans hx)

end Aster71.Layers
end

end
