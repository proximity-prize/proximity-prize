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
  decide (1049*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1049) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1049*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1049*k<y
  cap : y≤1049*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1049*timberBoth b u a w l*47253) (k+1) (y-1049*k) y (y/1049)
  bend : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1049*timberBoth b u a w l*hazard u) (k+1) (y-1049*k) e (y/1049)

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
  have hY : blend θ (y/1049) (y'/1049)=blend θ y y'/1049 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1049*x) (y'-1049*x') = blend θ y y'-1049*blend θ x x' := by unfold blend;ring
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
  decide (1049*k<y ∧ y≤1049*l) &&
    cutTest (fuel b u) m n (1049*m*47253) (k+1) (y-1049*k) y y &&
    cutTest (fuel b u) m n (1049*m*hazard u) (k+1) (y-1049*k) e y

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
    (hc : Cut c m n (1049*m*47253) (k+1:ℚ) (y-1049*k) y (y/1049))
    (hd : Cut c m n (1049*m*t) (k+1:ℚ) (y-1049*k) e (y/1049)) :
    Slash c m n k (1049/max 47253 ((t:ℚ)*y/e)) (y/1049) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1049-k=(y-1049*k)/1049 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1049*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1049*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47253≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1049=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47253 ((hazard u:ℚ)*y/e)
  have hk : 47253≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1049/κ,y/1049,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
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

-- In the second regime, split y / (2*k*(y-1049*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1049/2:ℚ)*t/(y*z))<c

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
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1049/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1049*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1049*i) (2*i*e) j=true) :
    Turn c m n t i (j-1049*i) e (j/1049) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1049:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1049*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1049*k<y
  cap : y≤1049*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1049*timberBoth b u a w l*47253) (k+1) (y-1049*k) (2098*k) (y/1049)
  bend : Turn (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (timberBoth b u a w l*hazard u) k (y-1049*k) e (y/1049)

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
  have hY : blend θ (y/1049) (y'/1049)=blend θ y y'/1049 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1049*x) (y'-1049*x') = blend θ y y'-1049*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2098*x) (2098*x')=2098*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2098*x by positivity) (show 0<2098*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := timberBoth b u a w l
  let n := timberDrift b u l
  decide (0<k ∧ 1049*k<y ∧ y≤1049*l) &&
    cutTest (fuel b u) m n (1049*m*47253) (k+1) (y-1049*k) (2098*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1049*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2098) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1049*k<y) (he : 0<e)
    (hc : Cut c m n (1049*m*47253) (k+1:ℚ) (y-1049*k) (2098*k) (y/1049))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1049*k) e (y/1049)) :
    SlashF c m n k (1049/max 47253 ((t:ℚ)*y/e)) (y/1049) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1049-k=(y-1049*k)/1049 := by ring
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
    ∃ κ μ τ : ℚ,47253≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1049=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47253 ((hazard u:ℚ)*y/e)
  have hk : 47253≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1049/κ,y/1049,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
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
    (hd : d≤1049) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47253*j+d*i≤r → hazard u₁*j≤m →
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
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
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
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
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

theorem lane6x3r1p2q5m4a0 : pathTest 5 3 6 345000 141329 3326200 5330 1753 14185795 [⟨2277,14258611⟩,⟨2976,14491236⟩,⟨4607,15284169⟩,⟨6238,16238311⟩,⟨8414,17651537⟩,⟨9013,17680456⟩,⟨9813,17835034⟩,⟨10613,18094085⟩,⟨11680,18564935⟩,⟨12479,18991178⟩,⟨13546,19637303⟩,⟨14613,20353577⟩,⟨16036,21393539⟩,⟨17902,22867892⟩,⟨20391,24973913⟩,⟨22880,27191107⟩,⟨24302,28494432⟩,⟨26199,30265275⟩,⟨29698,33605663⟩,⟨31698,35547995⟩,⟨34365,38166486⟩,⟨36365,40147467⟩,⟨39032,42807872⟩,⟨41699,45485929⟩,⟨45255,49078706⟩,⟨49921,53822790⟩,⟨56144,60188999⟩,⟨62366,66586540⟩,⟨65922,70253855⟩,⟨70664,75154172⟩]=true := by decide +kernel
theorem leaf6x3r1p2q5m4a0q5 : Settle 5 3 6 1 2 5 345000 141329 37021 61478 3326200 5330 76062524379423458348747 := by
  apply settle lane6x3r1p2q5m4a0 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x3r1p2q5m4

section UnitBirch6x3r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x3r1p3q6m4a0 : pathTest 5 3 6 345000 142847 3391060 5335 1772 14348382 [⟨2302,14421759⟩,⟨3009,14656874⟩,⟨4659,15458895⟩,⟨6309,16424101⟩,⟨8510,17853531⟩,⟨9116,17883034⟩,⟨9924,18039032⟩,⟨10732,18300441⟩,⟨11811,18776261⟩,⟨12619,19207102⟩,⟨13697,19859621⟩,⟨14775,20582997⟩,⟨16213,21633554⟩,⟨18099,23123278⟩,⟨20615,25251667⟩,⟨23130,27491620⟩,⟨24567,28808485⟩,⟨26485,30598689⟩,⟨30022,33974990⟩,⟨32043,35937539⟩,⟨34738,38583308⟩,⟨36759,40584945⟩,⟨39454,43273105⟩,⟨42149,45979120⟩,⟨45744,49611119⟩,⟨50460,54405840⟩,⟨56749,60839351⟩,⟨63037,67304574⟩,⟨66631,71010991⟩,⟨71423,75962872⟩]=true := by decide +kernel
theorem leaf6x3r1p3q6m4a0q6 : Settle 5 3 6 1 3 6 345000 142847 37419 71366 3391060 5335 82718968877199914308890 := by
  apply settle lane6x3r1p3q6m4a0 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x3r1p3q6m4

section UnitBirch6x4r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x4r1p2q5m4a0 : pathTest 5 4 6 345000 135826 3440230 5554 1779 14402179 [⟨2311,14475910⟩,⟨3021,14712067⟩,⟨3730,15027256⟩,⟨4677,15516992⟩,⟨6333,16485631⟩,⟨8542,17920140⟩,⟨9114,17945459⟩,⟨9877,18084513⟩,⟨10639,18319195⟩,⟨11657,18749427⟩,⟨12419,19140856⟩,⟨13437,19737056⟩,⟨14454,20400022⟩,⟨15811,21366762⟩,⟨17591,22743246⟩,⟨19965,24717089⟩,⟨22339,26802072⟩,⟨23695,28029866⟩,⟨25505,29701340⟩,⟨28842,32858411⟩,⟨30749,34696348⟩,⟨33293,37177422⟩,⟨37744,41579548⟩,⟨40287,44121259⟩,⟨43679,47534473⟩,⟨48130,52044451⟩,⟨54065,58099002⟩,⟨59999,64186510⟩,⟨63390,67676803⟩,⟨67913,72342660⟩]=true := by decide +kernel
theorem leaf6x4r1p2q5m4a0q5 : Settle 5 4 6 1 2 5 345000 135826 35967 59465 3440230 5554 71950630239256627901944 := by
  apply settle lane6x4r1p2q5m4a0 <;> decide +kernel
theorem lane6x4r1p2q5m4a1 : pathTest 5 4 6 345000 134308 3508650 4927 1793 14516847 [⟨2329,14591064⟩,⟨3044,14828776⟩,⟨3759,15146556⟩,⟨4714,15640393⟩,⟨6383,16616605⟩,⟨8610,18062781⟩,⟨9174,18086946⟩,⟨9926,18221121⟩,⟨10678,18448612⟩,⟨11682,18866476⟩,⟨12434,19247620⟩,⟨13437,19828062⟩,⟨14440,20475029⟩,⟨15778,21419490⟩,⟨17533,22766082⟩,⟨19874,24700074⟩,⟨22214,26744514⟩,⟨23552,27950584⟩,⟨25336,29591484⟩,⟨28627,32694619⟩,⟨30508,34502371⟩,⟨33016,36942259⟩,⟨37405,41274108⟩,⟨39913,43776491⟩,⟨43258,47137311⟩,⟨47647,51578751⟩,⟨53499,57542335⟩,⟨59351,63540571⟩,⟨62695,66979944⟩,⟨67154,71576756⟩]=true := by decide +kernel
theorem leaf6x4r1p2q5m4a1q5 : Settle 5 4 6 1 2 5 345000 134308 36263 59767 3508650 4927 71024742535828374619105 := by
  apply settle lane6x4r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x4r1p2q5m4

section UnitBirch6x4r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x4r1p3q6m4a0 : pathTest 5 4 6 345000 136206 3508650 5518 1797 14551823 [⟨2334,14626068⟩,⟨3051,14864370⟩,⟨3768,15183022⟩,⟨4725,15677881⟩,⟨6399,16657026⟩,⟨8631,18106478⟩,⟨9204,18131375⟩,⟨9968,18269489⟩,⟨10732,18503179⟩,⟨11751,18931279⟩,⟨12515,19321677⟩,⟨13534,19915681⟩,⟨14553,20577204⟩,⟨15913,21542618⟩,⟨17696,22917264⟩,⟨20074,24889539⟩,⟨22452,26973825⟩,⟨23811,28202203⟩,⟨25623,29872939⟩,⟨28966,33031574⟩,⟨30877,34871346⟩,⟨33425,37353928⟩,⟨37883,41759445⟩,⟨40430,44303436⟩,⟨43828,47720671⟩,⟨48286,52235481⟩,⟨54231,58297742⟩,⟨60176,64394499⟩,⟨63573,67889963⟩,⟨68103,72561847⟩]=true := by decide +kernel
theorem leaf6x4r1p3q6m4a0q6 : Settle 5 4 6 1 3 6 345000 136206 36333 63635 3508650 5518 76906012404788558392638 := by
  apply settle lane6x4r1p3q6m4a0 <;> decide +kernel
theorem lane6x4r1p3q6m4a1 : pathTest 5 4 6 345000 134878 3508650 4878 1794 14527360 [⟨2330,14601461⟩,⟨3046,14839432⟩,⟨3762,15157659⟩,⟨4717,15651493⟩,⟨6388,16628873⟩,⟨8616,18075703⟩,⟨9182,18100191⟩,⟨9938,18235500⟩,⟨10694,18464920⟩,⟨11702,18885587⟩,⟨12458,19269669⟩,⟨13466,19854273⟩,⟨14474,20505730⟩,⟨15818,21456034⟩,⟨17582,22811484⟩,⟨19934,24756876⟩,⟨22286,26813802⟩,⟨23630,28026301⟩,⟨25422,29675786⟩,⟨28729,32795950⟩,⟨30619,34613311⟩,⟨33139,37066012⟩,⟨37549,41420266⟩,⟨40069,43935436⟩,⟨43429,47312282⟩,⟨47839,51776039⟩,⟨53719,57769332⟩,⟨59599,63797231⟩,⟨62959,67253537⟩,⟨67439,71872564⟩]=true := by decide +kernel
theorem leaf6x4r1p3q6m4a1q6 : Settle 5 4 6 1 3 6 345000 134878 36680 58429 3508650 4878 75431922566682293673538 := by
  apply settle lane6x4r1p3q6m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x4r1p3q6m4

section UnitBirch6x5r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x5r1p2q5m4a0 : pathTest 5 5 6 345000 136396 3391060 5581 1872 15149293 [⟨2431,15226853⟩,⟨3178,15475298⟩,⟨3924,15806911⟩,⟨4920,16321939⟩,⟨6662,17340777⟩,⟨8985,18849171⟩,⟨9555,18872321⟩,⟨10316,19004060⟩,⟨11077,19228467⟩,⟨12092,19641658⟩,⟨12852,20019371⟩,⟨13867,20596597⟩,⟨14881,21240666⟩,⟨16235,22183659⟩,⟨18010,23530173⟩,⟨20378,25468274⟩,⟨22745,27520618⟩,⟨24098,28732225⟩,⟨25903,30382761⟩,⟨29232,33506349⟩,⟨31134,35326691⟩,⟨33671,37785773⟩,⟨38110,42153666⟩,⟨40646,44677516⟩,⟨44029,48068907⟩,⟨48468,52552404⟩,⟨54387,58574851⟩,⟨60306,64634048⟩,⟨63688,68108695⟩,⟨68198,72753548⟩]=true := by decide +kernel
theorem leaf6x5r1p2q5m4a0q5 : Settle 5 5 6 1 2 5 345000 136396 36561 60696 3391060 5581 77011767765242707443086 := by
  apply settle lane6x5r1p2q5m4a0 <;> decide +kernel
theorem lane6x5r1p2q5m4a1 : pathTest 5 5 6 345000 132221 3440230 4869 1874 15171764 [⟨2434,15249288⟩,⟨3182,15497962⟩,⟨3929,15829953⟩,⟨4927,16345971⟩,⟨6671,17365930⟩,⟨8998,18876871⟩,⟨9548,18898137⟩,⟨10282,19020635⟩,⟨11016,19230430⟩,⟨11995,19618330⟩,⟨12728,19974023⟩,⟨13707,20519039⟩,⟨14685,21128630⟩,⟨15991,22023277⟩,⟨17703,23303844⟩,⟨19987,25151634⟩,⟨22270,27112442⟩,⟨23575,28271508⟩,⟨25315,29850985⟩,⟨28525,32844344⟩,⟨30360,34591359⟩,⟨32807,36952260⟩,⟨37088,41148488⟩,⟨39535,43575873⟩,⟨42798,46837682⟩,⟨47079,51151155⟩,⟨52788,56948396⟩,⟨58497,62783149⟩,⟨61759,66129823⟩,⟨66110,70605343⟩]=true := by decide +kernel
theorem leaf6x5r1p2q5m4a1q5 : Settle 5 5 6 1 2 5 345000 132221 36592 59790 3440230 4869 72267155192608368678809 := by
  apply settle lane6x5r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x5r1p2q5m4

section UnitBirch6x5r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x5r1p3q6m4a0 : pathTest 5 5 6 345000 136965 3440230 5561 1886 15270686 [⟨2450,15348747⟩,⟨3203,15599112⟩,⟨3955,15933352⟩,⟨4959,16452485⟩,⟨6715,17479479⟩,⟨9057,19000191⟩,⟨9629,19023255⟩,⟨10393,19154964⟩,⟨11156,19379134⟩,⟨12175,19792615⟩,⟨12938,20170769⟩,⟨13957,20748864⟩,⟨14975,21394102⟩,⟨16333,22338103⟩,⟨18115,23687752⟩,⟨20491,25629826⟩,⟨22867,27687741⟩,⟨24224,28901787⟩,⟨26035,30556410⟩,⟨29376,33689023⟩,⟨31285,35514961⟩,⟨33831,37981457⟩,⟨38286,42363158⟩,⟨40831,44895024⟩,⟨44226,48297337⟩,⟨48681,52795750⟩,⟨54621,58838190⟩,⟨60561,64917758⟩,⟨63955,68404176⟩,⟨68482,73065875⟩]=true := by decide +kernel
theorem leaf6x5r1p3q6m4a0q6 : Settle 5 5 6 1 3 6 345000 136965 36713 64154 3440230 5561 82038968283332115715839 := by
  apply settle lane6x5r1p3q6m4a0 <;> decide +kernel
theorem lane6x5r1p3q6m4a1 : pathTest 5 5 6 345000 132221 3440230 4779 1874 15171764 [⟨2434,15249288⟩,⟨3182,15497962⟩,⟨3929,15829953⟩,⟨4927,16345971⟩,⟨6671,17365930⟩,⟨8998,18876871⟩,⟨9548,18898137⟩,⟨10282,19020635⟩,⟨11016,19230430⟩,⟨11995,19618330⟩,⟨12728,19974023⟩,⟨13707,20519039⟩,⟨14685,21128630⟩,⟨15991,22023277⟩,⟨17703,23303844⟩,⟨19987,25151634⟩,⟨22270,27112442⟩,⟨23575,28271508⟩,⟨25315,29850985⟩,⟨28525,32844344⟩,⟨30360,34591359⟩,⟨32807,36952260⟩,⟨37088,41148488⟩,⟨39535,43575873⟩,⟨42798,46837682⟩,⟨47079,51151155⟩,⟨52788,56948396⟩,⟨58497,62783149⟩,⟨61759,66129823⟩,⟨66110,70605343⟩]=true := by decide +kernel
theorem leaf6x5r1p3q6m4a1q6 : Settle 5 5 6 1 3 6 345000 132221 36334 54581 3440230 4779 75256935476818344423261 := by
  apply settle lane6x5r1p3q6m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x5r1p3q6m4

section UnitBirch6x6r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x6r1p2q5m4a0 : pathTest 5 6 6 345000 135257 3508650 5337 1871 15150157 [⟨2430,15227430⟩,⟨3177,15475666⟩,⟨3923,15807143⟩,⟨4919,16322034⟩,⟨6661,17340686⟩,⟨8985,18849555⟩,⟨9549,18872247⟩,⟨10303,19001457⟩,⟨11056,19221632⟩,⟨12062,19628213⟩,⟨12815,20000127⟩,⟨13820,20568518⟩,⟨14825,21203778⟩,⟨16165,22133060⟩,⟨17923,23461839⟩,⟨20268,25375394⟩,⟨22613,27403730⟩,⟨23953,28601190⟩,⟨25740,30232221⟩,⟨29037,33320927⟩,⟨30921,35121644⟩,⟨33433,37553645⟩,⟨37829,41875011⟩,⟨40341,44372928⟩,⟨43692,47729834⟩,⟨48088,52167201⟩,⟨53950,58128672⟩,⟨59812,64127078⟩,⟨63161,67566613⟩,⟨67628,72165744⟩]=true := by decide +kernel
theorem leaf6x6r1p2q5m4a0q5 : Settle 5 6 6 1 2 5 345000 135257 36519 60839 3508650 5337 78110356089837407693307 := by
  apply settle lane6x6r1p2q5m4a0 <;> decide +kernel
theorem lane6x6r1p2q5m4a1 : pathTest 5 6 6 345000 133170 3577067 4723 1884 15250689 [⟨2447,15328688⟩,⟨3198,15578319⟩,⟨3949,15912008⟩,⟨4952,16430521⟩,⟨6705,17455600⟩,⟨9044,18974171⟩,⟨9598,18995984⟩,⟨10337,19119459⟩,⟨11076,19330919⟩,⟨12063,19722459⟩,⟨12802,20081519⟩,⟨13788,20631075⟩,⟨14774,21246313⟩,⟨16089,22147983⟩,⟨17814,23439315⟩,⟨20115,25302121⟩,⟨22416,27279517⟩,⟨23730,28447159⟩,⟨25484,30040060⟩,⟨28718,33056961⟩,⟨30566,34816927⟩,⟨33032,37196845⟩,⟨37346,41426455⟩,⟨39811,43872204⟩,⟨43098,47158602⟩,⟨47411,51504989⟩,⟨53163,57346640⟩,⟨58915,63225956⟩,⟨62202,66598585⟩,⟨66585,71107387⟩]=true := by decide +kernel
theorem leaf6x6r1p2q5m4a1q5 : Settle 5 6 6 1 2 5 345000 133170 37288 60459 3577067 4723 76186591472035047797742 := by
  apply settle lane6x6r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x6r1p2q5m4

section UnitBirch6x6r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x6r1p3q6m4a0 : pathTest 5 6 6 345000 135637 3577067 5303 1890 15305823 [⟨2455,15383895⟩,⟨3210,15634813⟩,⟨3964,15969882⟩,⟨4970,16489976⟩,⟨6730,17519180⟩,⟨9077,19042982⟩,⟨9642,19065595⟩,⟨10397,19193858⟩,⟨11152,19413044⟩,⟨12159,19817528⟩,⟨12913,20187885⟩,⟨13920,20754621⟩,⟨14926,21387757⟩,⟨16269,22315591⟩,⟨18030,23642382⟩,⟨20379,25554161⟩,⟨22728,27581591⟩,⟨24070,28778610⟩,⟨25860,30409669⟩,⟨29162,33498731⟩,⟨31049,35300170⟩,⟨33566,37734463⟩,⟨37970,42059938⟩,⟨40486,44560004⟩,⟨43842,47919764⟩,⟨48245,52361772⟩,⟨54117,58330734⟩,⟨59988,64336149⟩,⟨63343,67780758⟩,⟨67818,72386831⟩]=true := by decide +kernel
theorem leaf6x6r1p3q6m4a0q6 : Settle 5 6 6 1 3 6 345000 135637 36622 60603 3577067 5303 82880394082022169300336 := by
  apply settle lane6x6r1p3q6m4a0 <;> decide +kernel
theorem lane6x6r1p3q6m4a1 : pathTest 5 6 6 345000 134119 3577067 4647 1887 15271921 [⟨2451,15350175⟩,⟨3203,15600227⟩,⟨3955,15934403⟩,⟨4959,16453455⟩,⟨6715,17480315⟩,⟨9057,19000868⟩,⟨9615,19022795⟩,⟨10361,19148309⟩,⟨11106,19362775⟩,⟨12100,19759052⟩,⟨12845,20122572⟩,⟨13839,20678699⟩,⟨14833,21301026⟩,⟨16159,22212946⟩,⟨17898,23518072⟩,⟨20217,25399371⟩,⟨22536,27395618⟩,⟨23861,28574764⟩,⟨25629,30182485⟩,⟨28890,33227951⟩,⟨30753,35003884⟩,⟨33238,37404134⟩,⟨37586,41670020⟩,⟨40070,44136049⟩,⟨43384,47451124⟩,⟨47732,51834680⟩,⟨53530,57725146⟩,⟨59328,63653203⟩,⟨62641,67053362⟩,⟨67059,71599182⟩]=true := by decide +kernel
theorem leaf6x6r1p3q6m4a1q6 : Settle 5 6 6 1 3 6 345000 134119 35830 53782 3577067 4647 79906059581227481369698 := by
  apply settle lane6x6r1p3q6m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x6r1p3q6m4

section UnitBirch6x7r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x7r1p2q5m4a0 : pathTest 5 7 6 345000 134119 3912300 5116 1802 14594570 [⟨2341,14669036⟩,⟨3060,14907922⟩,⟨3779,15227344⟩,⟨4739,15723586⟩,⟨6417,16704756⟩,⟨8655,18157687⟩,⟨9217,18181649⟩,⟨9968,18314540⟩,⟨10718,18539920⟩,⟨11719,18954121⟩,⟨12469,19332303⟩,⟨13470,19908982⟩,⟨14471,20552139⟩,⟨15806,21491308⟩,⟨17557,22831026⟩,⟨19892,24755601⟩,⟨22227,26791856⟩,⟨23561,27992388⟩,⟨25341,29627269⟩,⟨28624,32719164⟩,⟨30500,34520292⟩,⟨33003,36953165⟩,⟨37381,41271008⟩,⟨39883,43765877⟩,⟨43220,47116870⟩,⟨47598,51545177⟩,⟨53436,57492293⟩,⟨59274,63474382⟩,⟨62610,66904642⟩,⟨67059,71490093⟩]=true := by decide +kernel
theorem leaf6x7r1p2q5m4a0q5 : Settle 5 7 6 1 2 5 345000 134119 36769 60649 3912300 5116 78165844681362336847640 := by
  apply settle lane6x7r1p2q5m4a0 <;> decide +kernel
theorem lane6x7r1p2q5m4a1 : pathTest 5 7 6 345000 135447 3912300 4624 1807 14628851 [⟨2347,14703616⟩,⟨3068,14943265⟩,⟨3788,15263172⟩,⟨4750,15760449⟩,⟨6432,16743953⟩,⟨8675,18200121⟩,⟨9243,18224824⟩,⟨10002,18360154⟩,⟨10761,18589801⟩,⟨11773,19011098⟩,⟨12531,19395349⟩,⟨13543,19981115⟩,⟨14555,20634050⟩,⟨15905,21587238⟩,⟨17675,22945687⟩,⟨20036,24896634⟩,⟨22397,26959835⟩,⟨23746,28176042⟩,⟨25545,29831008⟩,⟨28864,32960980⟩,⟨30761,34784329⟩,⟨33291,37245890⟩,⟨37718,41615664⟩,⟨40247,44139208⟩,⟨43621,47529414⟩,⟨48047,52008580⟩,⟨53950,58024455⟩,⟨59852,64074209⟩,⟨63225,67543544⟩,⟨67723,72180724⟩]=true := by decide +kernel
theorem leaf6x7r1p2q5m4a1q5 : Settle 5 7 6 1 2 5 345000 135447 38839 61899 3912300 4624 81447228658236504338757 := by
  apply settle lane6x7r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x7r1p2q5m4

section UnitBirch6x7r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x7r1p3q6m4a0 : pathTest 5 7 6 345000 133739 3988590 5050 1819 14726460 [⟨2362,14801558⟩,⟨3088,15042776⟩,⟨3814,15365350⟩,⟨4782,15865757⟩,⟨6475,16855695⟩,⟨8733,18321593⟩,⟨9293,18345141⟩,⟨10040,18475621⟩,⟨10787,18697615⟩,⟨11783,19105802⟩,⟨12530,19479291⟩,⟨13526,20048780⟩,⟨14522,20684453⟩,⟨15851,21613940⟩,⟨17594,22940936⟩,⟨19919,24849503⟩,⟨22243,26869478⟩,⟨23571,28061204⟩,⟨25343,29684609⟩,⟨28611,32755815⟩,⟨30478,34545060⟩,⟨32969,36962413⟩,⟨37327,41254836⟩,⟨39817,43734971⟩,⟨43139,47067646⟩,⟨47497,51472072⟩,⟨53309,57388679⟩,⟨59120,63339809⟩,⟨62441,66753018⟩,⟨66869,71314888⟩]=true := by decide +kernel
theorem leaf6x7r1p3q6m4a0q6 : Settle 5 7 6 1 3 6 345000 133739 36404 57855 3988590 5050 81593657765982726739274 := by
  apply settle lane6x7r1p3q6m4a0 <;> decide +kernel
theorem lane6x7r1p3q6m4a1 : pathTest 5 7 6 345000 135447 3988590 4537 1824 14770994 [⟨2369,14846284⟩,⟨3097,15088131⟩,⟨3825,15411560⟩,⟨4796,15913487⟩,⟨6494,16906315⟩,⟨8760,18377408⟩,⟨9327,18401244⟩,⟨10085,18535042⟩,⟨10842,18762034⟩,⟨11853,19179618⟩,⟨12610,19560736⟩,⟨13621,20142379⟩,⟨14631,20790530⟩,⟨15979,21737826⟩,⟨17746,23088541⟩,⟨20104,25030607⟩,⟨22462,27085686⟩,⟨23809,28297298⟩,⟨25606,29947043⟩,⟨28921,33067888⟩,⟨30815,34885713⟩,⟨33341,37340243⟩,⟨37761,41698466⟩,⟨40287,44216761⟩,⟨43656,47599294⟩,⟨48076,52069417⟩,⟨53970,58072845⟩,⟨59864,64111715⟩,⟨63232,67574583⟩,⟨67723,72202968⟩]=true := by decide +kernel
theorem leaf6x7r1p3q6m4a1q6 : Settle 5 7 6 1 3 6 345000 135447 36185 54314 3988590 4537 83686028001387127692575 := by
  apply settle lane6x7r1p3q6m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x7r1p3q6m4

section UnitBirch6x8r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x8r1p2q5m4a0 : pathTest 5 8 6 345000 133170 3781183 4924 1900 15381236 [⟨2468,15459891⟩,⟨3226,15711822⟩,⟨3983,16048122⟩,⟨4994,16570638⟩,⟨6762,17604240⟩,⟨9121,19135505⟩,⟨9674,19156853⟩,⟨10413,19279173⟩,⟨11151,19488679⟩,⟨12136,19876656⟩,⟨12874,20232944⟩,⟨13859,20778828⟩,⟨14843,21389717⟩,⟨16157,22286709⟩,⟨17879,23570932⟩,⟨20177,25425505⟩,⟨22475,27395288⟩,⟨23788,28559479⟩,⟨25539,30146540⟩,⟨28770,33155679⟩,⟨30616,34911294⟩,⟨33078,37284437⟩,⟨37386,41503842⟩,⟨39847,43943514⟩,⟨43130,47223428⟩,⟨47438,51561989⟩,⟨53182,57392438⟩,⟨58926,63261049⟩,⟨62208,66627297⟩,⟨66585,71128435⟩]=true := by decide +kernel
theorem leaf6x8r1p2q5m4a0q5 : Settle 5 8 6 1 2 5 345000 133170 36855 60619 3781183 4924 80529501051288158782989 := by
  apply settle lane6x8r1p2q5m4a0 <;> decide +kernel
theorem lane6x8r1p2q5m4a1 : pathTest 5 8 6 345000 136965 3781183 4501 1914 15498215 [⟨2486,15577277⟩,⟨3250,15831102⟩,⟨4013,16170036⟩,⟨5032,16696681⟩,⟨6814,17738495⟩,⟨9191,19281491⟩,⟨9762,19304008⟩,⟨10524,19433194⟩,⟨11286,19653916⟩,⟨12302,20061133⟩,⟨13064,20434701⟩,⟨14080,21005529⟩,⟨15096,21643983⟩,⟨16451,22578845⟩,⟨18228,23916112⟩,⟨20599,25843908⟩,⟨22969,27887817⟩,⟨24324,29095589⟩,⟨26131,30741127⟩,⟨29464,33857593⟩,⟨31369,35675431⟩,⟨33909,38131039⟩,⟨38354,42495408⟩,⟨40894,45018657⟩,⟨44281,48408673⟩,⟨48725,52891169⟩,⟨54652,58915078⟩,⟨60579,64976993⟩,⟨63966,68454073⟩,⟨68482,73101890⟩]=true := by decide +kernel
theorem leaf6x8r1p2q5m4a1q5 : Settle 5 8 6 1 2 5 345000 136965 39720 62593 3781183 4501 87987407481892082131198 := by
  apply settle lane6x8r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x8r1p2q5m4

section UnitBirch6x8r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x8r1p3q6m4a0 : pathTest 5 8 6 345000 134688 3836010 4881 1919 15539765 [⟨2492,15618874⟩,⟨3258,15873253⟩,⟨4023,16213010⟩,⟨5045,16741157⟩,⟨6832,17785854⟩,⟨9215,19332701⟩,⟨9775,19354392⟩,⟨10522,19478232⟩,⟨11269,19690544⟩,⟨12265,20083246⟩,⟨13012,20444192⟩,⟨14008,20996597⟩,⟨15004,21615358⟩,⟨16332,22522428⟩,⟨18075,23822939⟩,⟨20399,25699259⟩,⟨22723,27691965⟩,⟨24051,28869776⟩,⟨25823,30476267⟩,⟨29091,33520505⟩,⟨30958,35296406⟩,⟨33449,37697878⟩,⟨37806,41965831⟩,⟨40296,44434522⟩,⟨43617,47752723⟩,⟨47974,52140991⟩,⟨53785,58039846⟩,⟨59596,63977242⟩,⟨62916,67382630⟩,⟨67344,71936412⟩]=true := by decide +kernel
theorem leaf6x8r1p3q6m4a0q6 : Settle 5 8 6 1 3 6 345000 134688 37012 56488 3836010 4881 87189076892956135963428 := by
  apply settle lane6x8r1p3q6m4a0 <;> decide +kernel
theorem lane6x8r1p3q6m4a1 : pathTest 5 8 6 345000 138483 3836010 4458 1934 15657232 [⟨2512,15737224⟩,⟨3284,15993791⟩,⟨4055,16336336⟩,⟨5084,16868187⟩,⟨6884,17920536⟩,⟨9285,19479100⟩,⟨9862,19502028⟩,⟨10633,19632796⟩,⟨11403,19855956⟩,⟨12431,20268205⟩,⟨13201,20645891⟩,⟨14228,21223139⟩,⟨15255,21868733⟩,⟨16626,22814956⟩,⟨18423,24167710⟩,⟨20821,26118002⟩,⟨23218,28185688⟩,⟨24588,29407084⟩,⟨26415,31071140⟩,⟨29786,34223628⟩,⟨31712,36061751⟩,⟨34281,38545687⟩,⟨38775,42958598⟩,⟨41343,45509867⟩,⟨44769,48939162⟩,⟨49263,53472370⟩,⟨55257,59564684⟩,⟨61250,65694356⟩,⟨64674,69209544⟩,⟨69241,73909997⟩]=true := by decide +kernel
theorem leaf6x8r1p3q6m4a1q6 : Settle 5 8 6 1 3 6 345000 138483 36996 55532 3836010 4458 93067514794819026084857 := by
  apply settle lane6x8r1p3q6m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x8r1p3q6m4

section UnitBirch6x9r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x9r1p2q5m4a0 : pathTest 5 9 6 345000 135257 3691100 4993 1985 16072957 [⟨2579,16155128⟩,⟨3371,16418312⟩,⟨4163,16770139⟩,⟨5219,17315885⟩,⟨7067,18396181⟩,⟨9531,19995483⟩,⟨10090,20015912⟩,⟨10837,20135592⟩,⟨11583,20341542⟩,⟨12579,20724453⟩,⟨13325,21076950⟩,⟨14321,21618428⟩,⟨15316,22225704⟩,⟨16644,23118756⟩,⟨18386,24401361⟩,⟨20709,26256368⟩,⟨23032,28230320⟩,⟨24359,29398068⟩,⟨26130,30992455⟩,⟨29396,34016892⟩,⟨31262,35782927⟩,⟨33751,38171833⟩,⟨38106,42422034⟩,⟨40595,44882019⟩,⟨43914,48189127⟩,⟨48269,52565133⟩,⟨54077,58449598⟩,⟨59884,64373575⟩,⟨63202,67772286⟩,⟨67628,72318496⟩]=true := by decide +kernel
theorem leaf6x9r1p2q5m4a0q5 : Settle 5 9 6 1 2 5 345000 135257 37872 61407 3691100 4993 87604803959488434057118 := by
  apply settle lane6x9r1p2q5m4a0 <;> decide +kernel
theorem lane6x9r1p2q5m4a1 : pathTest 5 9 6 345000 137914 3691100 4800 1997 16165633 [⟨2594,16248310⟩,⟨3390,16512806⟩,⟨4186,16866357⟩,⟨5249,17415686⟩,⟨7107,18501807⟩,⟨9586,20110831⟩,⟨10158,20132287⟩,⟨10921,20256542⟩,⟨11683,20469775⟩,⟨12701,20865759⟩,⟨13463,21229571⟩,⟨14481,21788165⟩,⟨15498,22414019⟩,⟨16855,23333234⟩,⟨18635,24651989⟩,⟨21009,26557505⟩,⟨23383,28583357⟩,⟨24739,29781019⟩,⟨26549,31415884⟩,⟨29886,34514669⟩,⟨31793,36323782⟩,⟨34337,38770585⟩,⟨38788,43122074⟩,⟨41331,45639145⟩,⟨44723,49023373⟩,⟨49174,53500788⟩,⟨55109,59519403⟩,⟨61043,65577445⟩,⟨64434,69053166⟩,⟨68957,73701675⟩]=true := by decide +kernel
theorem leaf6x9r1p2q5m4a1q5 : Settle 5 9 6 1 2 5 345000 137914 40712 63027 3691100 4800 93638480715796146005930 := by
  apply settle lane6x9r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x9r1p2q5m4

section UnitBirch6x9r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x9r1p3q6m4a0 : pathTest 5 9 6 345000 136965 3708860 4968 1997 16171427 [⟨2594,16253904⟩,⟨3391,16518636⟩,⟨4187,16872155⟩,⟨5250,17421437⟩,⟨7109,18508086⟩,⟨9589,20117722⟩,⟨10156,20138937⟩,⟨10913,20261098⟩,⟨11669,20471091⟩,⟨12679,20861492⟩,⟨13435,21220446⟩,⟨14445,21771930⟩,⟨15454,22390162⟩,⟨16800,23298443⟩,⟨18565,24601785⟩,⟨20920,26486886⟩,⟨23275,28492020⟩,⟨24620,29677657⟩,⟨26415,31296151⟩,⟨29726,34366275⟩,⟨31618,36158920⟩,⟨34141,38582853⟩,⟨38556,42895172⟩,⟨41079,45390505⟩,⟨44443,48744506⟩,⟨48858,53183120⟩,⟨54745,59150193⟩,⟨60632,65157895⟩,⟨63996,68604775⟩,⟨68482,73213866⟩]=true := by decide +kernel
theorem leaf6x9r1p3q6m4a0q6 : Settle 5 9 6 1 3 6 345000 136965 38083 57197 3708860 4968 95327180072005029977472 := by
  apply settle lane6x9r1p3q6m4a0 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x9r1p3q6m4

section UnitBirch6x10r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x10r1p2q5m4a0 : pathTest 5 10 6 345000 137534 3577067 4876 2063 16698178 [⟨2679,16783448⟩,⟨3502,17056859⟩,⟨4324,17421928⟩,⟨5422,17989285⟩,⟨7342,19111568⟩,⟨9902,20773066⟩,⟨11225,20910947⟩,⟨11981,21115300⟩,⟨12990,21496119⟩,⟨13746,21847524⟩,⟨14755,22388051⟩,⟨15763,22995234⟩,⟨17109,23889978⟩,⟨18874,25176706⟩,⟨21228,27041074⟩,⟨23581,29027005⟩,⟨24926,30203634⟩,⟨26720,31810227⟩,⟨30029,34860817⟩,⟨31920,36643704⟩,⟨34442,39056149⟩,⟨36333,40886424⟩,⟨38855,43350858⟩,⟨41377,45837539⟩,⟨44740,49181497⟩,⟨49153,53607896⟩,⟨55037,59560611⟩,⟨60921,65555927⟩,⟨64283,68996132⟩,⟨68767,73597650⟩]=true := by decide +kernel
theorem leaf6x10r1p2q5m4a0q5 : Settle 5 10 6 1 2 5 345000 137534 38957 62605 3577067 4876 95552436086327165465842 := by
  apply settle lane6x10r1p2q5m4a0 <;> decide +kernel
theorem lane6x10r1p2q5m4a1 : pathTest 5 10 6 345000 142658 3619122 4752 2099 16992885 [⟨2726,17079588⟩,⟨3563,17357571⟩,⟨4400,17729258⟩,⟨5517,18306404⟩,⟨7470,19447908⟩,⟨10076,21139198⟩,⟨11453,21286594⟩,⟨12240,21503350⟩,⟨13290,21906211⟩,⟨14076,22276920⟩,⟨15126,22846788⟩,⟨16176,23486696⟩,⟨17576,24426984⟩,⟨19412,25777321⟩,⟨21861,27731149⟩,⟨24310,29810598⟩,⟨25709,31040899⟩,⟨27576,32720730⟩,⟨31020,35908438⟩,⟨32988,37770241⟩,⟨35612,40287807⟩,⟨37580,42197705⟩,⟨40204,44767956⟩,⟨42828,47360711⟩,⟨46327,50846396⟩,⟨50919,55459672⟩,⟨57042,61662318⟩,⟨63165,67907865⟩,⟨66663,71490563⟩,⟨71329,76282822⟩]=true := by decide +kernel
theorem leaf6x10r1p2q5m4a1q5 : Settle 5 10 6 1 2 5 345000 142658 42113 65195 3619122 4752 106997302167603632620836 := by
  apply settle lane6x10r1p2q5m4a1 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x10r1p2q5m4

section UnitBirch6x10r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Timber

theorem lane6x10r1p3q6m4a0 : pathTest 5 10 6 345000 137534 3619122 4789 2075 16796237 [⟨2695,16882072⟩,⟨3523,17157192⟩,⟨4350,17524521⟩,⟨5454,18094999⟩,⟨7385,19223705⟩,⟨9960,20894921⟩,⟨11282,21031770⟩,⟨12037,21234673⟩,⟨13045,21613175⟩,⟨13800,21962517⟩,⟨14808,22500295⟩,⟨15816,23105290⟩,⟨17160,23995875⟩,⟨18923,25277613⟩,⟨21275,27136142⟩,⟨23626,29116657⟩,⟨24970,30290496⟩,⟨26762,31892954⟩,⟨30068,34937004⟩,⟨31957,36716121⟩,⟨34477,39124400⟩,⟨36366,40951220⟩,⟨38885,43410884⟩,⟨41404,45892954⟩,⟨44764,49231975⟩,⟨49172,53651149⟩,⟨55051,59596354⟩,⟨60929,65583535⟩,⟨64288,69019668⟩,⟨68767,73614857⟩]=true := by decide +kernel
theorem leaf6x10r1p3q6m4a0q6 : Settle 5 10 6 1 3 6 345000 137534 36742 55151 3619122 4789 98908901004237587910888 := by
  apply settle lane6x10r1p3q6m4a0 <;> decide +kernel
end Aster71.Swell.Timber
end UnitBirch6x10r1p3q6m4
