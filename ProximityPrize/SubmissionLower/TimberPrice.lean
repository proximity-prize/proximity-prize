import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.BevelQuartic
import ProximityPrize.SubmissionLower.LinearGraph
import ProximityPrize.SubmissionLower.RillMeter
import ProximityPrize.SubmissionLower.BevelRank

set_option linter.all false
set_option Elab.async false

section UnitTimberPrice
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Aster71.Swell.Timber
open Tests Layers Census Deck Gauge Pool
open Koala73.Geometry
variable {b u u₁ a w s l : ℕ} {B₁ : Box (Fin 4)}
def timberY (u : ℕ) := u-2
def timberX (b u : ℕ) := max (u-1) (b-1)
def timberRate (_b _u : ℕ) := 89000

def timberPrice (b u a w : ℕ) : ℚ :=
  let s := timberX b u
  let t := timberY u
  (timberRate b u:ℚ)^2 * Census.mixed s t b u a w

theorem Tile.timberPrice_eq (hx : Tile B₁ (timberX b u₁) (timberY u₁)) (a w : ℕ) :
    ticket B₁ 6 b u₁ ((timberRate b u₁:ℚ)^2) a w = timberPrice b u₁ a w := by
  unfold ticket Aster71.Layers.charge timberPrice
  rw [hx.x,hx.y]
  unfold Census.mixed
  push_cast
  ring

def timberGross (b u a w : ℕ) : ℕ :=
  let s := timberX b u
  let t := timberY u
  timberRate b u ^ 2 * t * ((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)

def timberBill (b u a w : ℕ) : ℕ := (timberGross b u a w + 35999999)/36000000

def timberBillRate (b u : ℕ) := timberBill b u (b-1) (u-2)


theorem timberGross_identity (ht : timberY u₁≤timberX b u₁) (a w : ℕ) :
    (timberGross b u₁ a w:ℚ) = 36 * timberPrice b u₁ a w := by
  have he : 11*u₁*w*timberY u₁ ≤
      (6*u₁*a+6*w*b)*timberY u₁+12*u₁*w*timberX b u₁ := by
    refine (Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  unfold timberGross timberPrice
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  unfold Census.mixed
  push_cast
  ring

theorem timberPrice_le (hp : core b u₁) (a w : ℕ) :
    timberPrice b u₁ a w ≤ 1000000*(timberBill b u₁ a w:ℚ) := by
  have he := timberGross_identity (show timberY u₁ ≤ timberX b u₁ by unfold timberY timberX; omega) a w
  have hh : (timberGross b u₁ a w:ℚ) ≤ 36000000*(timberBill b u₁ a w:ℚ) := by
    exact_mod_cast (show timberGross b u₁ a w ≤ 36000000*timberBill b u₁ a w by unfold timberBill;omega)
  linarith only [he,hh]

def timberBoth (b u a w l : ℕ) := 2*l*timberBill b u a w
def timberDrift (b u l : ℕ) := l*timberBillRate b u


end Aster71.Swell.Timber
end
end UnitTimberPrice

section UnitTimberOffer
-- TimberOffer

set_option autoImplicit false

section TimberOffer
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {θ x y z x' y' z' R R' : ℚ}


def budget (b u : ℕ) := Tests.income b u
def fuel (b u : ℕ) := budget b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 4

def cutTest (c m n t x y z r : ℕ) :=
  decide (1032*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1032) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1032*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1032*k<y
  cap : y≤1032*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1032*timberBoth b u a w l*47244) (k+1) (y-1032*k) y (y/1032)
  bend : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1032*timberBoth b u a w l*hazard u) (k+1) (y-1032*k) e (y/1032)

theorem Offer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : Offer b u a w l e x y) (h₁ : Offer b u a w l e x' y') :
    Offer b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1032) (y'/1032)=blend θ y y'/1032 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1032*x) (y'-1032*x') = blend θ y y'-1032*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hS,hD] at hr
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hS,hD,blend.self] at hr

end Aster71.Swell.Timber
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := timberBoth b u a w l
  let n := timberDrift b u l
  decide (1032*k<y ∧ y≤1032*l) &&
    cutTest (fuel b u) m n (1032*m*47244) (k+1) (y-1032*k) y y &&
    cutTest (fuel b u) m n (1032*m*hazard u) (k+1) (y-1032*k) e y

theorem node_sound (he : 0<e) (h : nodeTest b u a w l e k j=true) :
    Offer b u a w l e k j := by
  simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound (Nat.succ_pos k) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound (Nat.succ_pos k) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_succ,Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*τ*(τ-k))<c

theorem slash (hp : 0<y) (he : 0<e)
    (hc : Cut c m n (1032*m*47244) (k+1:ℚ) (y-1032*k) y (y/1032))
    (hd : Cut c m n (1032*m*t) (k+1:ℚ) (y-1032*k) e (y/1032)) :
    Slash c m n k (1032/max 47244 ((t:ℚ)*y/e)) (y/1032) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1032-k=(y-1032*k)/1032 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1032*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1032*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1032=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1032/κ,y/1032,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Aster71.Swell.Timber
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Tests
variable {μ τ : ℚ}

theorem Slash.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ) :
    Deck.shared l k μ τ (timberPrice b u a w) (timberPrice b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*τ*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*timberPrice b u a w ≤ 1000000*(timberBoth b u a w l:ℚ) := by
    unfold timberBoth
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (timberPrice_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*timberPrice b u (b-1) (u-2) ≤ 1000000*x*(timberDrift b u l:ℚ) := by
    unfold timberDrift timberBillRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (timberPrice_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(timberBoth b u a w l:ℚ)+1000000*x*(timberDrift b u l:ℚ))/(x*τ) =
      1000000*((timberBoth b u a w l:ℚ)/(x*τ)+(timberDrift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (timberBoth b u a w l:ℚ)/(x*τ)+(timberDrift b u l:ℚ)/τ+(timberBoth b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def Suitable (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y

end Aster71.Swell.Timber
end
end

noncomputable section
namespace Aster71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {x y : ℕ} {xs : List Node}

theorem Offer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : Offer b u a w l e i x) (h₁ : Offer b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      Offer b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.Timber
end
end TimberOffer

section TimberTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- In the second regime, split y / (2*k*(y-1032*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1032/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Turn c m n t x y z R) (h₁ : Turn c m n t x' y' z' R') :
    Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hP : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hT : blend θ (2*x) (2*x')=2*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' (show 0<x+1 by positivity) (show 0<x'+1 by positivity)
    hR hR' (Nat.cast_nonneg m)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<2*x by positivity) (show 0<2*x' by positivity)
    hz hz' (Nat.cast_nonneg t)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1032/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1032*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1032*i) (2*i*e) j=true) :
    Turn c m n t i (j-1032*i) e (j/1032) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1032:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1032*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1032*k<y
  cap : y≤1032*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1032*timberBoth b u a w l*47244) (k+1) (y-1032*k) (2064*k) (y/1032)
  bend : Turn (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (timberBoth b u a w l*hazard u) k (y-1032*k) e (y/1032)

theorem OfferF.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : OfferF b u a w l e x y) (h₁ : OfferF b u a w l e x' y') :
    OfferF b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1032) (y'/1032)=blend θ y y'/1032 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1032*x) (y'-1032*x') = blend θ y y'-1032*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2064*x) (2064*x')=2064*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2064*x by positivity) (show 0<2064*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := timberBoth b u a w l
  let n := timberDrift b u l
  decide (0<k ∧ 1032*k<y ∧ y≤1032*l) &&
    cutTest (fuel b u) m n (1032*m*47244) (k+1) (y-1032*k) (2064*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1032*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2064) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1032*k<y) (he : 0<e)
    (hc : Cut c m n (1032*m*47244) (k+1:ℚ) (y-1032*k) (2064*k) (y/1032))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1032*k) e (y/1032)) :
    SlashF c m n k (1032/max 47244 ((t:ℚ)*y/e)) (y/1032) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1032-k=(y-1032*k)/1032 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring

theorem OfferF.slope (he : 0<e) (h : OfferF b u a w l e k y) :
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1032=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1032/κ,y/1032,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]


open Tests
variable {μ τ : ℚ}
theorem SlashF.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ) :
    Deck.sharpened l k μ τ (timberPrice b u a w) (timberPrice b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*(2*k)*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ (by positivity)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*timberPrice b u a w ≤ 1000000*(timberBoth b u a w l:ℚ) := by
    unfold timberBoth
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (timberPrice_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*timberPrice b u (b-1) (u-2) ≤ 1000000*x*(timberDrift b u l:ℚ) := by
    unfold timberDrift timberBillRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (timberPrice_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(timberBoth b u a w l:ℚ)+1000000*x*(timberDrift b u l:ℚ))/(x*τ) =
      1000000*((timberBoth b u a w l:ℚ)/(x*τ)+(timberDrift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (timberBoth b u a w l:ℚ)/(x*τ)+(timberDrift b u l:ℚ)/τ+(timberBoth b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def SuitableF (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ OfferF b u a w l e k y


end Aster71.Swell.Timber
end

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}

theorem OfferF.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : OfferF b u a w l e i x) (h₁ : OfferF b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      OfferF b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.Timber
end
end TimberTurn

section TimberCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}


def pairTest (b u a w l e i x j y : ℕ) :=
  (nodeTest b u a w l e i x && nodeTest b u a w l e j y) ||
  (nodeTestF b u a w l e i x && nodeTestF b u a w l e j y)

def chainMix (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest b u a w l e i x || nodeTestF b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest b u a w l e i x j y &&
      chainMix b u a w l e j y xs

theorem march_mix (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : chainMix b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a w l e s z ∨ OfferF b u a w l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def Mixed (b u a w l e q t r : ℕ) :=
  Suitable b u a w l e q t r ∨ SuitableF b u a w l e q t r

theorem bdr_mix (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chainMix b u a w l e i x xs=true) :
    Mixed b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_mix he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)

def pageMix (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && chainMix b u a w l e i x xs

end Aster71.Swell.Timber
end


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Timber
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤fuel b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<4000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix b u a w l e i x xs=true) :
    Basics b u a w l e ∧ chainMix b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

end Aster71.Swell.Timber
end
end TimberCard

noncomputable section
namespace Aster71.Swell.Timber
open Finset Contact Biv DoubleCut Koala73.Geometry.Halyard71
open scoped Classical
variable {a b u w z r p f l e c t q i j x : ℕ} {xs : List Node}


structure Brook (b u r f q a w z p l e c : ℕ) : Prop extends Basics b u a w l e where
  main : f≠2
  supply : ∃ v : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementBrook r a w z p f b u q t*v t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (v t)

theorem brookCard (h : pageMix b u a w l e i x xs=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≠2 ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : brookCheck a w z p b u r f q i x c xs=true) :
    Brook b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hne,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',hne,bdr u q i x xs,?_,fun t ht => bdr_mix ha'.positive hu ht hc'⟩
  unfold brookCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound
    (brookPlan_sound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hne hd hq hu' hb)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)

end Aster71.Swell.Timber
end
end UnitTimberOffer

section UnitTimberSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Timber
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem fuel_le (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4)+Layers.discard b u₁ ≤ budget b u₁ := by
  have h : 720*(1000000*(fuel b u₁+4))+Tests.fee b u₁ b u₁≤720*budget b u₁ := by
    unfold fuel at *
    unfold floorCash at hx
    split_ifs at hx <;> omega
  have h' : 720*(1000000*((fuel b u₁:ℚ)+4))+(Tests.fee b u₁ b u₁:ℚ)≤720*(budget b u₁:ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']

theorem clear_price (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card ∧
    60000000000000000 ≤ (clearSet H J I₀).card ∧
      (vertical u₁ ≤ 7 ∨ vertical u₁ ≤ 13 ∧ 90000000000000000 ≤ (clearSet H J I₀).card ∨ vertical u₁ ≤ 19 ∧ 155000000000000000 ≤ (clearSet H J I₀).card ∨ 185000000000000000 ≤ (clearSet H J I₀).card) := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have ht : 1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card := by
    linarith only [hs,hc,fuel_le hx,(Nat.cast_lt.mpr hn : (budget b u₁:ℚ)<I₀.card)]
  refine ⟨ht,?_⟩
  have h₁ : 1000000*(fuel b u₁+4) < (clearSet H J I₀).card := by exact_mod_cast ht
  unfold floorCash at hx
  split at hx
  next he => exact ⟨by omega,Or.inl (by rw [he];decide)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩))⟩
  exact ⟨by omega,Or.inr (Or.inr (Or.inr (by omega)))⟩

theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (timberX b u₁) (timberY u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((timberRate b u₁:ℚ)^2) (117790/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  have hv : 0 < timberY u₁ := by unfold timberY;omega
  have hs' : timberY u₁ < timberX b u₁ := by unfold timberX timberY;omega
  obtain ⟨B,hB⟩ := tile hv hs'
  have h₃ : pderiv 3 (pderiv 3 H)=0 := (split_linear htop).1.silent (by decide)
  have hm := hh.model hB.toRoom
  have hJ := g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hJ
  have hcount : 90000000000000000 ≤ (clearSet H J I₀).card := by
    have hc : 1000000*(fuel b u₁+4) < (clearSet H J I₀).card :=
      by exact_mod_cast (clear_price h g hn hx).1
    omega
  have hv' : 3 ≤ timberY u₁ := by unfold timberY;omega
  have hs : b-1 ≤ timberX b u₁ := le_max_right ..
  have hmax : timberX b u₁ ≤ 19 := by unfold timberX; omega
  have hcut := hJ.timber_surface g.properties g.rates hcount h.prime hr hh.vanishes he hB.speed
    hm.law hx'.1 hs hx'.2.2.1 hv' (by unfold timberY;omega) h₃ hs'.le hmax
  have h₁ := g.rates.bounds.2.2.2.1
  have h₂ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have hcur : RateCap (B.chart E) (Ideal.span {H}) (clearSet H J I₀) J (fun _ => 1) 1 ((g.rate.c:ℚ)/6) := by
    have hreg := fun z hz => Coast.simple_regular (hJ.aligned z hz) (hh.vanishes z hz) (he z hz) h₃
    have hsmall : (Coast.simple H g.d).Small B.S (timberX b u₁) := by
      rw [hB.speed.first]
      exact Coast.simple_small (WeightCap.of_total hm.law.ordinary) (after_one 3) hs hB.speed.ordinary
    have hind : (Coast.simple H g.d).Small B.T (timberY u₁) := by
      rw [hB.speed.second]
      exact Coast.simple_small hm.law.index (after_index 3) (by change u₁-3+1≤u₁-2;omega) (Nat.zero_le _)
    have hc := (Coast.simple H g.d).onCurve hreg hJ.init hJ.constant hJ.unit hJ.char hJ.fresh
      hJ.inside hJ.inj hB.speed.pos hsmall hind hB.speed.horizontal hB.speed.vertical
    refine hc.all g.rates (by omega) (by omega) ?_
    simpa only [Motion.flow,Coast.simple,eval_X] using hJ.values
  have hy : (g.rate.c:ℚ)+1≤117790 := by exact_mod_cast g.rates.bounds.2.2.2.2.1
  have hcur' := hcur.mono (div_le_div_of_nonneg_right (by linarith : (g.rate.c:ℚ)≤117790) (by positivity))
  have h₂ : 0<∑ _z∈clearSet H J I₀,(1:ℕ) := by simpa using card_pos.mpr hh.nonempty
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1) ((89000:ℚ)^2/(6:ℚ)^2) (117790/(6:ℚ)) :=
    ⟨h.prime,hB.toStandard,fun z hz => by rw [thick_one,aeval_eq_eval];exact hh.vanishes z hz,
      h₂,hcut,hcur',by positivity,by positivity⟩
  obtain ⟨v,hv⟩ := has_setting (A₀:=((timberRate b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [timberRate,Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

theorem select (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < shared l k μ τ (timberPrice b u₁ a w)
      (timberPrice b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hx' htop hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectBF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < sharpened l k μ τ (timberPrice b u₁ a w)
      (timberPrice b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hx' htop hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectB (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1032) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47244*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (select hh g hn page.floor hp hr hx' htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBF hh g hn page.floor hp hr hx' htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell.Timber
end
end
end UnitTimberSelect

section UnitShoreRoof
set_option autoImplicit false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


variable [Fintype ι] [CharP k 2130706433]

theorem interpolateShore (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : FundedF H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      Clipped.incrementR t₀ a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_surplusFlex hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := Clipped.roof_incrementR hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (Clipped.roof_startC φ l a w z) (Clipped.roof_monoC φ l a w z)
    (fun _ => Clipped.roof_finiteC) (fun t _ => hr t)
    (fun P hP => Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,Clipped.widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Aster71.Bevel
end
end

noncomputable section
namespace Aster71.Swell.Timber
open Finset Contact Biv Clipped Koala73.Geometry.Halyard71
open scoped Classical
variable {a b u w z r v l e c t q i j x : ℕ} {xs : List Node}

structure StreamCard (b u r v a w z l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,3≤q → q≤min u v → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementR r a w z b u q t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (f t)

theorem streamCard (h : pageMix b u a w l e i x xs=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a)
    (hc : ∀ q,3≤q → q≤min u v → rillCheck a w z b u r q i x c xs=true) :
    StreamCard b u r v a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',fun q hq hu => ⟨bdr u q i x xs,?_,fun t ht => bdr_mix ha'.positive (le_min_iff.mp hu).1 ht hc'⟩⟩
  have hk := hc q hq hu
  unfold rillCheck at hk
  split at hk
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (rillPlan_sound (fits_sound ha) (fits_sound ht) (le_min_iff.mp hu).1 hr hz hd hu' hb hq)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hk)

end Aster71.Swell.Timber
end
end UnitShoreRoof

section UnitBirchPath
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Timber
open Finset Contact Biv DoubleCut Koala73.Geometry.Halyard71
open scoped Classical
variable {a b u w z r p f l e c t q i j x v k : ℕ} {xs : List Node}

def pathCheck (v b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius v)≤ i) &&
      (nodeTest b u a w l e i x || nodeTestF b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest b u a w l e i x j y &&
      pathCheck v b u a w l e j y xs

theorem path_march (he : 0<e) (hk : k≤u*w/(6*radius v))
    (h : pathCheck v b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a w l e s z ∨ OfferF b u a w l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [pathCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [pathCheck,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def Quote (v b u a w l e q t r : ℕ) :=
  ∃ (k:ℕ) (y:ℚ), q*t<6*radius v*(k+1) ∧ y<r+1 ∧
    (Offer b u a w l e k y ∨ OfferF b u a w l e k y)

theorem path_quote (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : pathCheck v b u a w l e i x xs=true) :
    Quote v b u a w l e q t (bdr v q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := path_march he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius v := by unfold radius;split <;> decide
  have hx : q*t < 6*radius v*(s+1) := by
    rw [Nat.mul_comm (6*radius v)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact ⟨s,z,hx,hz,hh⟩

def pathTest (v b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && pathCheck v b u a w l e i x xs

theorem path_basic (h : pathTest v b u a w l e i x xs=true) :
    Basics b u a w l e ∧ pathCheck v b u a w l e i x xs=true := by
  rw [pathTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

theorem shiftWide (hu : q≤u) (hr : q≤2*f+r) (hz : r≤z)
    (hi : 2*f≤q) (hf : f≤p) (hd : f≤b) (hq : q≤3*f)
    (hu' : u≤w) (hb : b≤a) (t : ℕ) :
    (rowC (a-b) (w-u) (z-r) (p-f) 3 q t).card ≤ (rowC a w z p 3 0 t).card := by
  let y : Shape := Finsupp.single 2 (3*f-q) + Finsupp.single 3 (q-2*f)
  refine card_le_card_of_injOn (fun x => x+y) ?_ (fun _ _ _ _ he => add_right_cancel he)
  intro x hx
  change x ∈ rowC (a-b) (w-u) (z-r) (p-f) 3 q t at hx
  rw [rowC,mem_filter,Hinge.inside,ord_eq,deg_eq,mark_eq,if_neg (by decide : ¬(3:ℕ)=2)] at hx
  change x+y ∈ rowC a w z p 3 0 t
  rw [rowC,mem_filter,Hinge.inside,ord_eq,deg_eq,mark_eq,if_neg (by decide : ¬(3:ℕ)=2)]
  simp only [y,Finsupp.add_apply,Finsupp.single_apply]
  norm_num at *
  omega

def wideCost (a w z p b u r f q t : ℕ) :=
  (rowC a w z p 3 0 t).card - (rowC (a-b) (w-u) (z-r) (p-f) 3 q t).card

theorem wideSound (ha : BrookFits a w z p) (ht : BrookFits (a-b) (w-u) (z-r) (p-f))
    (hu : q≤u) (hr : q≤2*f+r) (hz : r≤z)
    (hi : 2*f≤q) (hf : f≤p) (hd : f≤b) (hq : q≤3*f) (hu' : u≤w) (hb : b≤a) :
    (brookPlan a w z p b u r f q).Sound (wideCost a w z p b u r f q) := by
  refine ⟨by exact Nat.succ_pos 5,?_,?_⟩
  · intro t
    have hc := shiftWide hu hr hz hi hf hd hq hu' hb t
    simp only [brookPlan,brookEval_eq ha.tall (by decide : (3:ℕ)≠2),brookEval_eq ht.tall (by decide : (3:ℕ)≠2),
      wideCost,Nat.cast_sub hc,mul_sub]
  intro i j hh
  simp only [brookPlan,Bool.and_eq_true] at hh ⊢
  exact (brook_series ha.tall ha.ends ha.cap hh.1).sub (brook_series ht.tall ht.ends ht.cap hh.2)

def wideCheck (v a w z p b u r f q i x c : ℕ) (xs : List Node) :=
  match (brookPlan a w z p b u r f q).scaled w v q 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

structure Settle (v b u r f q a w z p l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ V : ℕ → ℕ,
    (∑ t ∈ range (w+1),wideCost a w z p b u r f q t*V t)≤c ∧
      ∀ t≤w,Quote v b u a w l e q t (V t)

theorem settle (h : pathTest v b u a w l e i x xs=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : wideCheck v a w z p b u r f q i x c xs=true) :
    Settle v b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hc'⟩ := path_basic h
  refine ⟨ha',bdr v q i x xs,?_,fun t ht => path_quote ha'.positive hu ht hc'⟩
  unfold wideCheck at hc
  split at hc
  · contradiction
  rename_i y hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound
    (wideSound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hd hq hu' hb)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)

end Aster71.Swell.Timber
end
end UnitBirchPath

section UnitBirch6x3r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x3r1p2q5m4a0 : pathTest 5 3 6 345000 141329 3326200 5330 1753 14054299 [⟨2277,14125861⟩,⟨2976,14354464⟩,⟨4607,15133544⟩,⟨6238,16070781⟩,⟨8414,17504659⟩,⟨9013,17524330⟩,⟨9813,17665755⟩,⟨10613,17911553⟩,⟨11680,18364611⟩,⟨12479,18777470⟩,⟨13546,19405664⟩,⟨14613,20103958⟩,⟨16036,21119890⟩,⟨17902,22562674⟩,⟨20391,24626523⟩,⟨22880,26801503⟩,⟨24302,28080698⟩,⟨26199,29819342⟩,⟨29698,33100319⟩,⟨31698,35008683⟩,⟨34365,37581872⟩,⟨36365,39528876⟩,⟨39032,42143970⟩,⟨41699,44776712⟩,⟨45255,48309064⟩,⟨49921,52973854⟩,⟨56144,59234304⟩,⟨62366,65526096⟩,⟨65922,69132971⟩,⟨70664,73952688⟩]=true := by decide +kernel
theorem leaf6x3r1p2q5m4a0q5 : Settle 5 3 6 1 2 5 345000 141329 37021 61478 3326200 5330 75008504210990291812123 := by
  apply settle lane6x3r1p2q5m4a0 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x3r1p2q5m4

section UnitBirch6x3r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x3r1p3q6m4a0 : pathTest 5 3 6 345000 142847 3391060 5335 1772 14215377 [⟨2302,14287492⟩,⟨3009,14518542⟩,⟨4659,15306551⟩,⟨6309,16254657⟩,⟨8510,17705271⟩,⟨9116,17725122⟩,⟨9924,17867838⟩,⟨10732,18115860⟩,⟨11811,18573689⟩,⟨12619,18990995⟩,⟨13697,19625398⟩,⟨14775,20330610⟩,⟨16213,21356884⟩,⟨18099,22814701⟩,⟨20615,24900461⟩,⟨23130,27097758⟩,⟨24567,28390240⟩,⟨26485,30147887⟩,⟨30022,33464132⟩,⟨32043,35392357⟩,⟨34738,37992348⟩,⟨36759,39959652⟩,⟨39454,42602025⟩,⟨42149,45262249⟩,⟨45744,48833160⟩,⟨50460,53547739⟩,⟨56749,59874368⟩,⟨63037,66232720⟩,⟨66631,69878052⟩,⟨71423,74748483⟩]=true := by decide +kernel
theorem leaf6x3r1p3q6m4a0q6 : Settle 5 3 6 1 3 6 345000 142847 37419 71366 3391060 5335 81562236055620650109440 := by
  apply settle lane6x3r1p3q6m4a0 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x3r1p3q6m4

section UnitBirch6x4r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x4r1p2q5m4a0 : pathTest 5 4 6 345000 135826 3440230 5554 1779 14268659 [⟨2311,14341122⟩,⟨3021,14573197⟩,⟨3730,14882905⟩,⟨4677,15364060⟩,⟨6333,16315538⟩,⟨8542,17771044⟩,⟨9114,17787531⟩,⟨9877,17914052⟩,⟨10639,18136123⟩,⟨11657,18549401⟩,⟨12419,18928079⟩,⟨13437,19507187⟩,⟨14454,20153030⟩,⟨15811,21096871⟩,⟨17591,22443257⟩,⟨19965,24376892⟩,⟨22339,26421622⟩,⟨23695,27626412⟩,⟨25505,29267169⟩,⟨28842,32367586⟩,⟨30749,34173139⟩,⟨33293,36611005⟩,⟨37744,40937517⟩,⟨40287,43436022⟩,⟨43679,46791601⟩,⟨48130,51225944⟩,⟨54065,57179632⟩,⟨59999,63166289⟩,⟨63390,66598947⟩,⟨67913,71187929⟩]=true := by decide +kernel
theorem leaf6x4r1p2q5m4a0q5 : Settle 5 4 6 1 2 5 345000 135826 35967 59465 3440230 5554 70962371625956464808345 := by
  apply settle lane6x4r1p2q5m4a0 <;> decide +kernel
theorem lane6x4r1p2q5m4a1 : pathTest 5 4 6 345000 134308 3508650 4927 1793 14382263 [⟨2329,14455204⟩,⟨3044,14688806⟩,⟨3759,15001060⟩,⟨4714,15486245⟩,⟨6383,16445163⟩,⟨8610,17912489⟩,⟨9174,17927966⟩,⟨9926,18049791⟩,⟨10678,18264841⟩,⟨11682,18665989⟩,⟨12434,19034553⟩,⟨13437,19598161⟩,⟨14440,20228246⟩,⟨15778,21150134⟩,⟨17533,22467056⟩,⟨19874,24361404⟩,⟨22214,26366172⟩,⟨23552,27549544⟩,⟨25336,29160171⟩,⟨28627,32207437⟩,⟨30508,33983248⟩,⟨33016,36380539⟩,⟨37405,40637831⟩,⟨39913,43097603⟩,⟨43258,46401588⟩,⟨47647,50768446⟩,⟨53499,56632580⟩,⟨59351,62531359⟩,⟨62695,65913898⟩,⟨67154,70434922⟩]=true := by decide +kernel
theorem leaf6x4r1p2q5m4a1q5 : Settle 5 4 6 1 2 5 345000 134308 36263 59767 3508650 4927 70051484244543533046743 := by
  apply settle lane6x4r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x4r1p2q5m4

section UnitBirch6x4r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x4r1p3q6m4a0 : pathTest 5 4 6 345000 136206 3508650 5518 1797 14416915 [⟨2334,14489883⟩,⟨3051,14724065⟩,⟨3768,15037177⟩,⟨4725,15523366⟩,⟨6399,16485164⟩,⟨8631,17955643⟩,⟨9204,17971883⟩,⟨9968,18097448⟩,⟨10732,18318496⟩,⟨11751,18729626⟩,⟨12515,19107242⟩,⟨13534,19684140⟩,⟨14553,20328509⟩,⟨15913,21270975⟩,⟨17696,22615474⟩,⟨20074,24547476⟩,⟨22452,26591443⟩,⟨23811,27796766⟩,⟨25623,29436752⟩,⟨28966,32538633⟩,⟨30877,34345953⟩,⟨33425,36785259⟩,⟨37883,41115044⟩,⟨40430,43615762⟩,⟨43828,46975261⟩,⟨48286,51414316⟩,⟨54231,57375546⟩,⟨60176,63371264⟩,⟨63573,66808993⟩,⟨68103,71403882⟩]=true := by decide +kernel
theorem leaf6x4r1p3q6m4a0q6 : Settle 5 4 6 1 3 6 345000 136206 36333 63635 3508650 5518 75839961474295336669570 := by
  apply settle lane6x4r1p3q6m4a0 <;> decide +kernel
theorem lane6x4r1p3q6m4a1 : pathTest 5 4 6 345000 134878 3508650 4878 1794 14392678 [⟨2330,14465506⟩,⟨3046,14699363⟩,⟨3762,15012055⟩,⟨4717,15497238⟩,⟨6388,16457302⟩,⟨8616,17925472⟩,⟨9182,17941073⟩,⟨9938,18063967⟩,⟨10694,18280879⟩,⟨11702,18684762⟩,⟨12458,19056197⟩,⟨13466,19623882⟩,⟨14474,20258372⟩,⟨15818,21186000⟩,⟨17582,22511627⟩,⟨19934,24417188⟩,⟨22286,26434238⟩,⟨23630,27623937⟩,⟨25422,29243012⟩,⟨28729,32307035⟩,⟨30619,34092302⟩,⟨33139,36502202⟩,⟨37549,40781541⟩,⟨40069,43253898⟩,⟨43429,46573652⟩,⟨47839,50962471⟩,⟨53719,56855838⟩,⟨59599,62783804⟩,⟨62959,66183004⟩,⟨67439,70725885⟩]=true := by decide +kernel
theorem leaf6x4r1p3q6m4a1q6 : Settle 5 4 6 1 3 6 345000 134878 36680 58429 3508650 4878 74387266353993958219877 := by
  apply settle lane6x4r1p3q6m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x4r1p3q6m4

section UnitBirch6x5r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x5r1p2q5m4a0 : pathTest 5 5 6 345000 136396 3391060 5581 1872 15008827 [⟨2431,15085053⟩,⟨3178,15329204⟩,⟨3924,15655051⟩,⟨4920,16161056⟩,⟨6662,17161846⟩,⟨8985,18692156⟩,⟨9555,18706701⟩,⟨10316,18825950⟩,⟨11077,19037775⟩,⟨12092,19434077⟩,⟨12852,19799085⟩,⟨13867,20359285⟩,⟨14881,20986294⟩,⟨16235,21906453⟩,⟨18010,23222969⟩,⟨20378,25120979⟩,⟨22745,27133200⟩,⟨24098,28321857⟩,⟨25903,29941766⟩,⟨29232,33008845⟩,⟨31134,34796891⟩,⟨33671,37212887⟩,⟨38110,41505375⟩,⟨40646,43986141⟩,⟨44029,47320053⟩,⟨48468,51728121⟩,⟨54387,57649981⟩,⟨60306,63608584⟩,⟨63688,67025751⟩,⟨68198,71593951⟩]=true := by decide +kernel
theorem leaf6x5r1p2q5m4a0q5 : Settle 5 5 6 1 2 5 345000 136396 36561 60696 3391060 5581 75961049860887776644536 := by
  apply settle lane6x5r1p2q5m4a0 <;> decide +kernel
theorem lane6x5r1p2q5m4a1 : pathTest 5 5 6 345000 132221 3440230 4869 1874 15031088 [⟨2434,15107280⟩,⟨3182,15351655⟩,⟨3929,15677874⟩,⟨4927,16184852⟩,⟨6671,17186742⟩,⟨8998,18719838⟩,⟨9548,18732615⟩,⟨10282,18843071⟩,⟨11016,19040737⟩,⟨11995,19412358⟩,⟨12728,19755805⟩,⟨13707,20284407⟩,⟨14685,20877553⟩,⟨15991,21750185⟩,⟨17703,23001829⟩,⟨19987,24810960⟩,⟨22270,26733075⟩,⟨23575,27870010⟩,⟨25315,29419967⟩,⟨28525,32358841⟩,⟨30360,34074701⟩,⟨32807,36394047⟩,⟨37088,40517559⟩,⟨39535,42903372⟩,⟨42798,46109743⟩,⟨47079,50350474⟩,⟨52788,56050699⟩,⟨58497,61788429⟩,⟨61759,65079663⟩,⟨66110,69481233⟩]=true := by decide +kernel
theorem leaf6x5r1p2q5m4a1q5 : Settle 5 5 6 1 2 5 345000 132221 36592 59790 3440230 4869 71286416338176461627767 := by
  apply settle lane6x5r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x5r1p2q5m4

section UnitBirch6x5r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x5r1p3q6m4a0 : pathTest 5 5 6 345000 136965 3440230 5561 1886 15129093 [⟨2450,15205812⟩,⟨3203,15451850⟩,⟨3955,15780279⟩,⟨4959,16290317⟩,⟨6715,17299117⟩,⟨9057,18841905⟩,⟨9629,18856348⟩,⟨10393,18975520⟩,⟨11156,19187075⟩,⟨12175,19583602⟩,⟨12938,19949002⟩,⟨13957,20510004⟩,⟨14975,21138118⟩,⟨16333,22059218⟩,⟨18115,23378751⟩,⟨20491,25280600⟩,⟨22867,27298240⟩,⟨24224,28489270⟩,⟨26035,30113164⟩,⟨29376,33189064⟩,⟨31285,34982588⟩,⟨33831,37405845⟩,⟨38286,41711871⟩,⟨40831,44200499⟩,⟨44226,47545129⟩,⟨48681,51967842⟩,⟨54621,57909339⟩,⟨60561,63887956⟩,⟨63955,67316690⟩,⟨68482,71901447⟩]=true := by decide +kernel
theorem leaf6x5r1p3q6m4a0q6 : Settle 5 5 6 1 3 6 345000 136965 36713 64154 3440230 5561 80908369194953834725101 := by
  apply settle lane6x5r1p3q6m4a0 <;> decide +kernel
theorem lane6x5r1p3q6m4a1 : pathTest 5 5 6 345000 132221 3440230 4779 1874 15031088 [⟨2434,15107280⟩,⟨3182,15351655⟩,⟨3929,15677874⟩,⟨4927,16184852⟩,⟨6671,17186742⟩,⟨8998,18719838⟩,⟨9548,18732615⟩,⟨10282,18843071⟩,⟨11016,19040737⟩,⟨11995,19412358⟩,⟨12728,19755805⟩,⟨13707,20284407⟩,⟨14685,20877553⟩,⟨15991,21750185⟩,⟨17703,23001829⟩,⟨19987,24810960⟩,⟨22270,26733075⟩,⟨23575,27870010⟩,⟨25315,29419967⟩,⟨28525,32358841⟩,⟨30360,34074701⟩,⟨32807,36394047⟩,⟨37088,40517559⟩,⟨39535,42903372⟩,⟨42798,46109743⟩,⟨47079,50350474⟩,⟨52788,56050699⟩,⟨58497,61788429⟩,⟨61759,65079663⟩,⟨66110,69481233⟩]=true := by decide +kernel
theorem leaf6x5r1p3q6m4a1q6 : Settle 5 5 6 1 3 6 345000 132221 36334 54581 3440230 4779 74225640485976227611708 := by
  apply settle lane6x5r1p3q6m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x5r1p3q6m4

section UnitBirch6x6r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x6r1p2q5m4a0 : pathTest 5 6 6 345000 135257 3508650 5337 1871 15009668 [⟨2430,15085614⟩,⟨3177,15329560⟩,⟨3923,15655274⟩,⟨4919,16161145⟩,⟨6661,17161752⟩,⟨8985,18692713⟩,⟨9549,18706709⟩,⟨10303,18823548⟩,⟨11056,19031277⟩,⟨12062,19421124⟩,⟨12815,19780454⟩,⟨13820,20331990⟩,⟨14825,20950345⟩,⟨16165,21857032⟩,⟨17923,23156104⟩,⟨20268,25029960⟩,⟨22613,27018548⟩,⟨23953,28193281⟩,⟨25740,29793992⟩,⟨29037,32826733⟩,⟨30921,34595461⟩,⟨33433,36984801⟩,⟨37829,41231495⟩,⟨40341,43686735⟩,⟨43692,46986706⟩,⟨48088,51349375⟩,⟨53950,57211229⟩,⟨59812,63110009⟩,⟨63161,66492626⟩,⟨67628,71015834⟩]=true := by decide +kernel
theorem leaf6x6r1p2q5m4a0q5 : Settle 5 6 6 1 2 5 345000 135257 36519 60839 3508650 5337 77043876358232982326372 := by
  apply settle lane6x6r1p2q5m4a0 <;> decide +kernel
theorem lane6x6r1p2q5m4a1 : pathTest 5 6 6 345000 133170 3577067 4723 1884 15109267 [⟨2447,15185925⟩,⟨3198,15431242⟩,⟨3949,15759130⟩,⟨4952,16268559⟩,⟨6705,17275480⟩,⟨9044,18816711⟩,⟨9598,18829581⟩,⟨10337,18940934⟩,⟨11076,19140185⟩,⟨12063,19515314⟩,⟨12802,19862027⟩,⟨13788,20395054⟩,⟨14774,20993713⟩,⟨16089,21873217⟩,⟨17814,23135406⟩,⟨20115,24959265⟩,⟨22416,26897664⟩,⟨23730,28043023⟩,⟨25484,29606165⟩,⟨28718,32568175⟩,⟨30566,34296764⟩,⟨33032,36634805⟩,⟨37346,40791137⟩,⟨39811,43195010⟩,⟨43098,46425561⟩,⟨47411,50698663⟩,⟨53163,56442567⟩,⟨58915,62224129⟩,⟨62202,65540894⟩,⟨66585,69975201⟩]=true := by decide +kernel
theorem leaf6x6r1p2q5m4a1q5 : Settle 5 6 6 1 2 5 345000 133170 37288 60459 3577067 4723 75149721603299023771835 := by
  apply settle lane6x6r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x6r1p2q5m4

section UnitBirch6x6r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x6r1p3q6m4a0 : pathTest 5 6 6 345000 135637 3577067 5303 1890 15163890 [⟨2455,15240621⟩,⟨3210,15487202⟩,⟨3964,15816445⟩,⟨4970,16327428⟩,⟨6730,17338401⟩,⟨9077,18884740⟩,⟨9642,18898439⟩,⟨10397,19014315⟩,⟨11152,19221024⟩,⟨12159,19608760⟩,⟨12913,19966517⟩,⟨13920,20516367⟩,⟨14926,21132583⟩,⟨16269,22037775⟩,⟨18030,23334810⟩,⟨20379,25206825⟩,⟨22728,27194442⟩,⟨24070,28368700⟩,⟨25860,29969389⟩,⟨29162,33002403⟩,⟨31049,34771801⟩,⟨33566,37163349⟩,⟨37970,41414017⟩,⟨40486,43871339⟩,⟨43842,47174080⟩,⟨48245,51541271⟩,⟨54117,57410446⟩,⟨59988,63316084⟩,⟨63343,66703672⟩,⟨67818,71233687⟩]=true := by decide +kernel
theorem leaf6x6r1p3q6m4a0q6 : Settle 5 6 6 1 3 6 345000 135637 36622 60603 3577067 5303 81737920786413272756353 := by
  apply settle lane6x6r1p3q6m4a0 <;> decide +kernel
theorem lane6x6r1p3q6m4a1 : pathTest 5 6 6 345000 134119 3577067 4647 1887 15130302 [⟨2451,15207211⟩,⟨3203,15452942⟩,⟨3955,15781308⟩,⟨4959,16291267⟩,⟨6715,17299937⟩,⟨9057,18842898⟩,⟨9615,18856101⟩,⟨10361,18969377⟩,⟨11106,19171533⟩,⟨12100,19551281⟩,⟨12845,19902353⟩,⟨13839,20441815⟩,⟨14833,21047427⟩,⟨16159,21936994⟩,⟨17898,23212739⟩,⟨20217,25054784⟩,⟨22536,27011728⟩,⟨23861,28168402⟩,⟨25629,29746128⟩,⟨28890,32736244⟩,⟨30753,34480544⟩,⟨33238,36838594⟩,⟨37586,41030624⟩,⟨40070,43454453⟩,⟨43384,46713223⟩,⟨47732,51022898⟩,⟨53530,56814835⟩,⟨59328,62644356⟩,⟨62641,65988209⟩,⟨67059,70458940⟩]=true := by decide +kernel
theorem leaf6x6r1p3q6m4a1q6 : Settle 5 6 6 1 3 6 345000 134119 35830 53782 3577067 4647 78807941415143512879201 := by
  apply settle lane6x6r1p3q6m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x6r1p3q6m4

section UnitBirch6x7r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x7r1p2q5m4a0 : pathTest 5 7 6 345000 134119 3912300 5116 1802 14459221 [⟨2341,14532409⟩,⟨3060,14767166⟩,⟨3779,15081035⟩,⟨4739,15568584⟩,⟨6417,16532374⟩,⟨8655,18006805⟩,⟨9217,18021872⟩,⟨9968,18142439⟩,⟨10718,18355418⟩,⟨11719,18752962⟩,⟨12469,19118604⟩,⟨13470,19678488⟩,⟨14471,20304801⟩,⟨15806,21221453⟩,⟨17557,22531573⟩,⟨19892,24416611⟩,⟨22227,26413282⟩,⟨23561,27591185⟩,⟨25341,29195862⟩,⟨28624,32232026⟩,⟨30500,34001297⟩,⟨33003,36391661⟩,⟨37381,40635133⟩,⟨39883,43087494⟩,⟨43220,46381789⟩,⟨47598,50735701⟩,⟨53436,56583606⟩,⟨59274,62466477⟩,⟨62610,65840038⟩,⟨67059,70349872⟩]=true := by decide +kernel
theorem leaf6x7r1p2q5m4a0q5 : Settle 5 7 6 1 2 5 345000 134119 36769 60649 3912300 5116 77089191912177846256271 := by
  apply settle lane6x7r1p2q5m4a0 <;> decide +kernel
theorem lane6x7r1p2q5m4a1 : pathTest 5 7 6 345000 135447 3912300 4624 1807 14493185 [⟨2347,14566665⟩,⟨3068,14802173⟩,⟨3788,15116519⟩,⟨4750,15605085⟩,⟨6432,16571168⟩,⟨8675,18049125⟩,⟨9243,18064602⟩,⟨10002,18187475⟩,⟨10761,18404570⟩,⟨11773,18809024⟩,⟨12531,19180600⟩,⟨13543,19749385⟩,⟨14555,20385289⟩,⟨15905,21315704⟩,⟨17675,22644232⟩,⟨20036,24555200⟩,⟨22397,26578374⟩,⟨23746,27771698⟩,⟨25545,29396135⟩,⟨28864,32469764⟩,⟨30761,34260900⟩,⟨33291,36679492⟩,⟨37718,40974063⟩,⟨40247,43454639⟩,⟨43621,46787517⟩,⟨48047,51191473⟩,⟨53950,57107032⟩,⟨59852,63056479⟩,⟨63225,66468486⟩,⟨67723,71029215⟩]=true := by decide +kernel
theorem leaf6x7r1p2q5m4a1q5 : Settle 5 7 6 1 2 5 345000 135447 38839 61899 3912300 4624 80321191997654253383338 := by
  apply settle lane6x7r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x7r1p2q5m4

section UnitBirch6x7r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x7r1p3q6m4a0 : pathTest 5 7 6 345000 133739 3988590 5050 1819 14589887 [⟨2362,14663695⟩,⟨3088,14900745⟩,⟨3814,15217711⟩,⟨4782,15709352⟩,⟨6475,16681755⟩,⟨8733,18169481⟩,⟨9293,18184038⟩,⟨10040,18302262⟩,⟨10787,18511908⟩,⟨11783,18903523⟩,⟨12530,19264525⟩,⟨13526,19817306⟩,⟨14522,20436223⟩,⟨15851,21343298⟩,⟨17594,22640835⟩,⟨19919,24510038⟩,⟨22243,26490618⟩,⟨23571,27659818⟩,⟨25343,29253156⟩,⟨28611,32268887⟩,⟨30478,34026430⟩,⟨32969,36401477⟩,⟨37327,40619872⟩,⟨39817,43057703⟩,⟨43139,46333934⟩,⟨47497,50664307⟩,⟨53309,56482146⟩,⟨59120,62334516⟩,⟨62441,65691282⟩,⟨66869,70177892⟩]=true := by decide +kernel
theorem leaf6x7r1p3q6m4a0q6 : Settle 5 7 6 1 3 6 345000 133739 36404 57855 3988590 5050 80460319977691271869318 := by
  apply settle lane6x7r1p3q6m4a0 <;> decide +kernel
theorem lane6x7r1p3q6m4a1 : pathTest 5 7 6 345000 135447 3988590 4537 1824 14634008 [⟨2369,14708005⟩,⟨3097,14945673⟩,⟨3825,15263479⟩,⟨4796,15756614⟩,⟨6494,16731856⟩,⟨8760,18224418⟩,⟨9327,18239559⟩,⟨10085,18360918⟩,⟨10842,18575394⟩,⟨11853,18976154⟩,⟨12610,19344616⟩,⟨13621,19909297⟩,⟨14631,20540454⟩,⟨15979,21465014⟩,⟨17746,22785862⟩,⟨20104,24688002⟩,⟨22462,26703107⟩,⟨23809,27891870⟩,⟨25606,29511123⟩,⟨28921,32575693⟩,⟨30815,34361357⟩,⟨33341,36772985⟩,⟨37761,41056126⟩,⟨40287,43531505⟩,⟨43656,46856796⟩,⟨48076,51251811⟩,⟨53970,57155076⟩,⟨59864,63093776⟩,⟨63232,66499401⟩,⟨67723,71051455⟩]=true := by decide +kernel
theorem leaf6x7r1p3q6m4a1q6 : Settle 5 7 6 1 3 6 345000 135447 36185 54314 3988590 4537 82522567706789336420918 := by
  apply settle lane6x7r1p3q6m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x7r1p3q6m4

section UnitBirch6x8r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x8r1p2q5m4a0 : pathTest 5 8 6 345000 133170 3781183 4924 1900 15238570 [⟨2468,15315874⟩,⟨3226,15563453⟩,⟨3983,15893907⟩,⟨4994,16407271⟩,⟨6762,17422565⟩,⟨9121,18976561⟩,⟨9674,18989092⟩,⟨10413,19099296⟩,⟨11151,19296615⟩,⟨12136,19668222⟩,⟨12874,20012186⟩,⟨13859,20541563⟩,⟨14843,21135910⟩,⟨16157,22010758⟩,⟨17879,23265894⟩,⟨20177,25081576⟩,⟨22475,27012417⟩,⟨23788,28154342⟩,⟨25539,29711698⟩,⟨28770,32665999⟩,⟨30616,34390271⟩,⟨33078,36721606⟩,⟨37386,40867837⟩,⟨39847,43265701⟩,⟨43130,46489837⟩,⟨47438,50755198⟩,⟨53182,56488037⟩,⟨58926,62259031⟩,⟨62208,65569499⟩,⟨66585,69996246⟩]=true := by decide +kernel
theorem leaf6x8r1p2q5m4a0q5 : Settle 5 8 6 1 2 5 345000 133170 36855 60619 3781183 4924 79432532595571143447857 := by
  apply settle lane6x8r1p2q5m4a0 <;> decide +kernel
theorem lane6x8r1p2q5m4a1 : pathTest 5 8 6 345000 136965 3781183 4501 1914 15354464 [⟨2486,15432170⟩,⟨3250,15681610⟩,⟨4013,16014652⟩,⟨5032,16532072⟩,⟨6814,17555433⟩,⟨9191,19120900⟩,⟨9762,19134736⟩,⟨10524,19251427⟩,⟨11286,19459561⟩,⟨12302,19849885⟩,⟨13064,20210724⟩,⟨14080,20764518⟩,⟨15096,21385888⟩,⟨16451,22297909⟩,⟨18228,23605152⟩,⟨20599,25492816⟩,⟨22969,27496556⟩,⟨24324,28681348⟩,⟨26131,30296229⟩,⟨29464,33356121⟩,⟨31369,35141614⟩,⟨33909,37554086⟩,⟨38354,41842952⟩,⟨40894,44323050⟩,⟨44281,47655520⟩,⟨48725,52062503⟩,⟨54652,57985691⟩,⟨60579,63946877⟩,⟨63966,67366392⟩,⟨68482,71937454⟩]=true := by decide +kernel
theorem leaf6x8r1p2q5m4a1q5 : Settle 5 8 6 1 2 5 345000 136965 39720 62593 3781183 4501 86780748184386085814185 := by
  apply settle lane6x8r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x8r1p2q5m4

section UnitBirch6x8r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x8r1p3q6m4a0 : pathTest 5 8 6 345000 134688 3836010 4881 1919 15395627 [⟨2492,15473379⟩,⟨3258,15723363⟩,⟨4023,16057214⟩,⟨5045,16576110⟩,⟨6832,17602303⟩,⟨9215,19172113⟩,⟨9775,19184880⟩,⟨10522,19296473⟩,⟨11269,19496449⟩,⟨12265,19872598⟩,⟨13012,20221069⟩,⟨14008,20756782⟩,⟨15004,21358800⟩,⟨16332,22243490⟩,⟨18075,23514559⟩,⟨20399,25351547⟩,⟨22723,27304871⟩,⟨24051,28460161⟩,⟨25823,30036590⟩,⟨29091,33025362⟩,⟨30958,34769564⟩,⟨33449,37128735⟩,⟨37806,41322682⟩,⟨40296,43749072⟩,⟨43617,47010849⟩,⟨47974,51325085⟩,⟨53785,57125191⟩,⟨59596,62963831⟩,⟨62916,66312794⟩,⟨67344,70791317⟩]=true := by decide +kernel
theorem leaf6x8r1p3q6m4a0q6 : Settle 5 8 6 1 3 6 345000 134688 37012 56488 3836010 4881 85986709945381014698777 := by
  apply settle lane6x8r1p3q6m4a0 <;> decide +kernel
theorem lane6x8r1p3q6m4a1 : pathTest 5 8 6 345000 138483 3836010 4458 1934 15512006 [⟨2512,15590625⟩,⟨3284,15842760⟩,⟨4055,16179350⟩,⟨5084,16701885⟩,⟨6884,17735594⟩,⟨9285,19317067⟩,⟨9862,19331022⟩,⟨10633,19449147⟩,⟨11403,19659586⟩,⟨12431,20054743⟩,⟨13201,20419566⟩,⟨14228,20979596⟩,⟨15255,21607921⟩,⟨16626,22531032⟩,⟨18423,23853425⟩,⟨20821,25763126⟩,⟨23218,27790187⟩,⟨24588,28988349⟩,⟨26415,30621407⟩,⟨29786,33716676⟩,⟨31712,35522097⟩,⟨34281,37962406⟩,⟨38775,42298981⟩,⟨41343,44806623⟩,⟨44769,48177709⟩,⟨49263,52634554⟩,⟨55257,58625009⟩,⟨61250,64652831⟩,⟨64674,68109825⟩,⟨69241,72732656⟩]=true := by decide +kernel
theorem leaf6x8r1p3q6m4a1q6 : Settle 5 8 6 1 3 6 345000 138483 36996 55532 3836010 4458 91780032602823556882858 := by
  apply settle lane6x8r1p3q6m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x8r1p3q6m4

section UnitBirch6x9r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x9r1p2q5m4a0 : pathTest 5 9 6 345000 135257 3691100 4993 1985 15923856 [⟨2579,16004617⟩,⟨3371,16263255⟩,⟨4163,16608967⟩,⟨5219,17145155⟩,⟨7067,18206316⟩,⟨9531,19829281⟩,⟨10090,19840899⟩,⟨10837,19948340⟩,⟨11583,20141978⟩,⟨12579,20508347⟩,⟨13325,20848394⟩,⟨14321,21373191⟩,⟨15316,21963750⟩,⟨16644,22834432⟩,⟨18386,24087624⟩,⟨20709,25903328⟩,⟨23032,27837921⟩,⟨24359,28983169⟩,⟨26130,30547516⟩,⟨29396,33516527⟩,⟨31262,35250882⟩,⟨33751,37597523⟩,⟨38106,41773757⟩,⟨40595,44191460⟩,⟨43914,47442180⟩,⟨48269,51744190⟩,⟨54077,57529959⟩,⟨59884,63355249⟩,⟨63202,66697570⟩,⟨67628,71168557⟩]=true := by decide +kernel
theorem leaf6x9r1p2q5m4a0q5 : Settle 5 9 6 1 2 5 345000 135257 37872 61407 3691100 4993 86416877533193208854091 := by
  apply settle lane6x9r1p2q5m4a0 <;> decide +kernel
theorem lane6x9r1p2q5m4a1 : pathTest 5 9 6 345000 137914 3691100 4800 1997 16015674 [⟨2594,16096932⟩,⟨3390,16356860⟩,⟨4186,16704264⟩,⟨5249,17243973⟩,⟨7107,18310856⟩,⟨9586,19943653⟩,⟨10158,19956106⟩,⟨10921,20067857⟩,⟨11683,20268512⟩,⟨12701,20647584⟩,⟨13463,20998675⟩,⟨14481,21540215⟩,⟨15498,22148979⟩,⟨16855,23045331⟩,⟨18635,24334026⟩,⟨21009,26199370⟩,⟨23383,28184996⟩,⟨24739,29359666⟩,⟨26549,30963827⟩,⟨29886,34005978⟩,⟨31793,35782714⟩,⟨34337,38186317⟩,⟨38788,42462206⟩,⟨41331,44936077⟩,⟨44723,48262676⟩,⟨49174,52664462⟩,⟨55109,58582223⟩,⟨61043,64539419⟩,⟨64434,67957509⟩,⟨68957,72529146⟩]=true := by decide +kernel
theorem leaf6x9r1p2q5m4a1q5 : Settle 5 9 6 1 2 5 345000 137914 40712 63027 3691100 4800 92361880400678307321458 := by
  apply settle lane6x9r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x9r1p2q5m4

section UnitBirch6x9r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x9r1p3q6m4a0 : pathTest 5 9 6 345000 139965 3708860 4968 2041 16125171 [⟨2651,16216430⟩,⟨3466,16489379⟩,⟨4279,16848840⟩,⟨5365,17404830⟩,⟨7265,18502248⟩,⟨9800,20125874⟩,⟨10379,20125874⟩,⟨11153,20239517⟩,⟨11925,20459353⟩,⟨12957,20861930⟩,⟨13730,21229589⟩,⟨14762,21791648⟩,⟨15793,22419768⟩,⟨17168,23340145⟩,⟨18972,24658900⟩,⟨21379,26563141⟩,⟨23785,28585407⟩,⟨25160,29781181⟩,⟨26994,31411944⟩,⟨30378,34504837⟩,⟨32311,36309463⟩,⟨34889,38749350⟩,⟨39401,43089638⟩,⟨41979,45600244⟩,⟨45417,48975009⟩,⟨49929,53440421⟩,⟨55945,59442440⟩,⟨61961,65484713⟩,⟨65398,68950500⟩,⟨69982,73585344⟩]=true := by decide +kernel
theorem leaf6x9r1p3q6m4a0q6 : Settle 5 9 6 1 3 6 345000 139965 38083 57197 3708860 4968 99109803257587006049941 := by
  apply settle lane6x9r1p3q6m4a0 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x9r1p3q6m4

section UnitBirch6x10r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x10r1p2q5m4a0 : pathTest 5 10 6 345000 137534 3577067 4876 2063 16543261 [⟨2679,16627069⟩,⟨3502,16895758⟩,⟨4324,17254482⟩,⟨5422,17811903⟩,⟨7342,18914309⟩,⟨9902,20600006⟩,⟨11225,20716949⟩,⟨11981,20908831⟩,⟨12990,21272901⟩,⟨13746,21611696⟩,⟨14755,22135332⟩,⟨15763,22725587⟩,⟨17109,23597667⟩,⟨18874,24854601⟩,⟨21228,26679151⟩,⟨23581,28625221⟩,⟨24926,29779048⟩,⟨26720,31355214⟩,⟨30029,34349652⟩,⟨31920,36100438⟩,⟨34442,38470060⟩,⟨36333,40268221⟩,⟨38855,42689819⟩,⟨41377,45133658⟩,⟨44740,48420483⟩,⟨49153,52771901⟩,⟨55037,58624632⟩,⟨60921,64519954⟩,⟨64283,67903023⟩,⟨68767,72428332⟩]=true := by decide +kernel
theorem leaf6x10r1p2q5m4a0q5 : Settle 5 10 6 1 2 5 345000 137534 38957 62605 3577067 4876 94260377920752040434073 := by
  apply settle lane6x10r1p2q5m4a0 <;> decide +kernel
theorem lane6x10r1p2q5m4a1 : pathTest 5 10 6 345000 142658 3619122 4752 2099 16835235 [⟨2726,16920451⟩,⟨3563,17193634⟩,⟨4400,17558860⟩,⟨5517,18125899⟩,⟨7470,19247185⟩,⟨10076,20963642⟩,⟨11453,21088682⟩,⟨12240,21292452⟩,⟨13290,21677877⟩,⟨14076,22035470⟩,⟨15126,22587754⟩,⟨16176,23210023⟩,⟨17576,24126731⟩,⟨19412,25446068⟩,⟨21861,27358463⟩,⟨24310,29396421⟩,⟨25709,30603002⟩,⟨27576,32251164⟩,⟨31020,35380426⟩,⟨32988,37208818⟩,⟨35612,39681828⟩,⟨37580,41558303⟩,⟨40204,44083984⟩,⟨42828,46632164⟩,⟨46327,50058404⟩,⟨50919,54593656⟩,⟨57042,60692254⟩,⟨63165,66833745⟩,⟨66663,70356993⟩,⟨71329,75069951⟩]=true := by decide +kernel
theorem leaf6x10r1p2q5m4a1q5 : Settle 5 10 6 1 2 5 345000 142658 42113 65195 3619122 4752 105541289278168652986825 := by
  apply settle lane6x10r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x10r1p2q5m4

section UnitBirch6x10r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x10r1p3q6m4a0 : pathTest 5 10 6 345000 137534 3619122 4789 2075 16640409 [⟨2695,16724772⟩,⟨3523,16995141⟩,⟨4350,17356085⟩,⟨5454,17916573⟩,⟨7385,19025288⟩,⟨9960,20720934⟩,⟨11282,20836778⟩,⟨12037,21027228⟩,⟨13045,21389000⟩,⟨13800,21725750⟩,⟨14808,22246655⟩,⟨15816,22834725⟩,⟨17160,23702680⟩,⟨18923,24954661⟩,⟨21275,26773407⟩,⟨23626,28714098⟩,⟨24970,29865152⟩,⟨26762,31437219⟩,⟨30068,34425169⟩,⟨31957,36172219⟩,⟨34477,38537710⟩,⟨36366,40332450⟩,⟨38885,42749329⟩,⟨41404,45188609⟩,⟨44764,48470548⟩,⟨49172,52814827⟩,⟨55051,58660132⟩,⟨60929,64547423⟩,⟨64288,67926469⟩,⟨68767,72445536⟩]=true := by decide +kernel
theorem leaf6x10r1p3q6m4a0q6 : Settle 5 10 6 1 3 6 345000 137534 36742 55151 3619122 4789 97557744789146519325709 := by
  apply settle lane6x10r1p3q6m4a0 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x10r1p3q6m4
