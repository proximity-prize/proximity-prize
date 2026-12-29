import ProximityPrize.SubmissionLower.P16Arc029
import ProximityPrize.SubmissionLower.P16BevelQuartic
import ProximityPrize.SubmissionLower.P16LinearGraph
import ProximityPrize.SubmissionLower.P16RillMeter
import ProximityPrize.SubmissionLower.P16BevelRank

set_option linter.all false
set_option Elab.async false

section UnitTimberPrice
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Pine71.Swell.Timber
open Tests Layers Census Deck Gauge Pool
open Koala73.Geometry
variable {b u u₁ a w s l : ℕ} {B₁ : Box (Fin 4)}
def timberY (u : ℕ) := u-2
def timberX (b u : ℕ) := max (u-1) (b-1)
def timberRate (_b _u : ℕ) := 88200

def timberPrice (b u a w : ℕ) : ℚ :=
  let s := timberX b u
  let t := timberY u
  (timberRate b u:ℚ)^2 * Census.mixed s t b u a w

theorem Tile.timberPrice_eq (hx : Tile B₁ (timberX b u₁) (timberY u₁)) (a w : ℕ) :
    ticket B₁ 6 b u₁ ((timberRate b u₁:ℚ)^2) a w = timberPrice b u₁ a w := by
  unfold ticket Pine71.Layers.charge timberPrice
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


end Pine71.Swell.Timber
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
namespace Pine71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {θ x y z x' y' z' R R' : ℚ}


def budget (b u : ℕ) := Tests.income b u
def fuel (b u : ℕ) := budget b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 4

def cutTest (c m n t x y z r : ℕ) :=
  decide (1030*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1030) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1030*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1030*k<y
  cap : y≤1030*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1030*timberBoth b u a w l*47244) (k+1) (y-1030*k) y (y/1030)
  bend : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1030*timberBoth b u a w l*hazard u) (k+1) (y-1030*k) e (y/1030)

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
  have hY : blend θ (y/1030) (y'/1030)=blend θ y y'/1030 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1030*x) (y'-1030*x') = blend θ y y'-1030*blend θ x x' := by unfold blend;ring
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

end Pine71.Swell.Timber
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := timberBoth b u a w l
  let n := timberDrift b u l
  decide (1030*k<y ∧ y≤1030*l) &&
    cutTest (fuel b u) m n (1030*m*47244) (k+1) (y-1030*k) y y &&
    cutTest (fuel b u) m n (1030*m*hazard u) (k+1) (y-1030*k) e y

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
    (hc : Cut c m n (1030*m*47244) (k+1:ℚ) (y-1030*k) y (y/1030))
    (hd : Cut c m n (1030*m*t) (k+1:ℚ) (y-1030*k) e (y/1030)) :
    Slash c m n k (1030/max 47244 ((t:ℚ)*y/e)) (y/1030) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1030-k=(y-1030*k)/1030 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1030*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1030*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1030=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1030/κ,y/1030,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Pine71.Swell.Timber
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber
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

end Pine71.Swell.Timber
end
end

noncomputable section
namespace Pine71.Swell.Timber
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

end Pine71.Swell.Timber
end
end TimberOffer

section TimberTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- In the second regime, split y / (2*k*(y-1030*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1030/2:ℚ)*t/(y*z))<c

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
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1030/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1030*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1030*i) (2*i*e) j=true) :
    Turn c m n t i (j-1030*i) e (j/1030) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1030:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1030*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1030*k<y
  cap : y≤1030*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1030*timberBoth b u a w l*47244) (k+1) (y-1030*k) (2060*k) (y/1030)
  bend : Turn (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (timberBoth b u a w l*hazard u) k (y-1030*k) e (y/1030)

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
  have hY : blend θ (y/1030) (y'/1030)=blend θ y y'/1030 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1030*x) (y'-1030*x') = blend θ y y'-1030*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2060*x) (2060*x')=2060*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2060*x by positivity) (show 0<2060*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := timberBoth b u a w l
  let n := timberDrift b u l
  decide (0<k ∧ 1030*k<y ∧ y≤1030*l) &&
    cutTest (fuel b u) m n (1030*m*47244) (k+1) (y-1030*k) (2060*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1030*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2060) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1030*k<y) (he : 0<e)
    (hc : Cut c m n (1030*m*47244) (k+1:ℚ) (y-1030*k) (2060*k) (y/1030))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1030*k) e (y/1030)) :
    SlashF c m n k (1030/max 47244 ((t:ℚ)*y/e)) (y/1030) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1030-k=(y-1030*k)/1030 := by ring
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
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1030=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1030/κ,y/1030,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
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


end Pine71.Swell.Timber
end

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Timber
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

end Pine71.Swell.Timber
end
end TimberTurn

section TimberCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Timber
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

end Pine71.Swell.Timber
end


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber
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

end Pine71.Swell.Timber
end
end TimberCard

noncomputable section
namespace Pine71.Swell.Timber
open Finset Contact Biv DoubleCut Koala73.Geometry.HalyardP16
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

end Pine71.Swell.Timber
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
namespace Pine71.Swell.Timber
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
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1) ((88200:ℚ)^2/(6:ℚ)^2) (117790/(6:ℚ)) :=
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
    (hd : d≤1030) (he : e≤m)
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


end Pine71.Swell.Timber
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
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Bevel
end
end

noncomputable section
namespace Pine71.Swell.Timber
open Finset Contact Biv Clipped Koala73.Geometry.HalyardP16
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

end Pine71.Swell.Timber
end
end UnitShoreRoof

section UnitBirchPath
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber
open Finset Contact Biv DoubleCut Koala73.Geometry.HalyardP16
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

end Pine71.Swell.Timber
end
end UnitBirchPath

section UnitBirch6x3r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x3r1p2q5m4a0 : pathTest 5 3 6 345000 141329 3326200 5330 1753 14038912 [⟨2277,14110328⟩,⟨2976,14338458⟩,⟨4607,15115908⟩,⟨6238,16051156⟩,⟨8414,17487633⟩,⟨9013,17506143⟩,⟨9813,17646007⟩,⟨10613,17890232⟩,⟨11680,18341183⟩,⟨12479,18752459⟩,⟨13546,19378533⟩,⟨14613,20074703⟩,⟨16036,21087798⟩,⟨17902,22526857⟩,⟨20391,24585734⟩,⟨22880,26755738⟩,⟨24302,28032091⟩,⟨26199,29766942⟩,⟨29698,33040921⟩,⟨31698,34945286⟩,⟨34365,37513141⟩,⟨36365,39456146⟩,⟨39032,42065905⟩,⟨41699,44693313⟩,⟨45255,48218554⟩,⟨49921,52874012⟩,⟨56144,59122016⟩,⟨62366,65401364⟩,⟨65922,69001127⟩,⟨70664,73811360⟩]=true := by decide +kernel
theorem leaf6x3r1p2q5m4a0q5 : Settle 5 3 6 1 2 5 345000 141329 37021 61478 3326200 5330 74884728709970329510255 := by
  apply settle lane6x3r1p2q5m4a0 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x3r1p2q5m4

section UnitBirch6x3r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x3r1p3q6m4a0 : pathTest 5 3 6 345000 142847 3391060 5335 1772 14199814 [⟨2302,14271781⟩,⟨3009,14502352⟩,⟨4659,15288713⟩,⟨6309,16234807⟩,⟨8510,17688051⟩,⟨9116,17706728⟩,⟨9924,17847865⟩,⟨10732,18094301⟩,⟨11811,18549999⟩,⟨12619,18965703⟩,⟨13697,19597965⟩,⟨14775,20301030⟩,⟨16213,21324438⟩,⟨18099,22778490⟩,⟨20615,24859223⟩,⟨23130,27051494⟩,⟨24567,28341102⟩,⟨26485,30094915⟩,⟨30022,33404086⟩,⟨32043,35328270⟩,⟨34738,37922872⟩,⟨36759,39886133⟩,⟨39454,42523116⟩,⟨42149,45177951⟩,⟨45744,48741671⟩,⟨50460,53446819⟩,⟨56749,59760870⟩,⟨63037,66106646⟩,⟨66631,69744789⟩,⟨71423,74605637⟩]=true := by decide +kernel
theorem leaf6x3r1p3q6m4a0q6 : Settle 5 3 6 1 3 6 345000 142847 37419 71366 3391060 5335 81426379547083681169459 := by
  apply settle lane6x3r1p3q6m4a0 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x3r1p3q6m4

section UnitBirch6x4r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x4r1p2q5m4a0 : pathTest 5 4 6 345000 134826 3440230 5554 1779 14234980 [⟨2311,14307909⟩,⟨3021,14540006⟩,⟨3730,14849407⟩,⟨4677,15329891⟩,⟨6333,16279819⟩,⟨8542,17730832⟩,⟨9114,17747680⟩,⟨9877,17874406⟩,⟨10639,18096429⟩,⟨11657,18509335⟩,⟨12419,18887553⟩,⟨13437,19465853⟩,⟨14454,20110712⟩,⟨15811,21053023⟩,⟨17591,22397118⟩,⟨19965,24327338⟩,⟨22339,26368363⟩,⟨23695,27570941⟩,⟨25505,29208661⟩,⟨28842,32303284⟩,⟨30749,34105438⟩,⟨33293,36538695⟩,⟨37744,40856986⟩,⟨40287,43350726⟩,⟨43679,46699890⟩,⟨48130,51125735⟩,⟨54065,57067990⟩,⟨59999,63043127⟩,⟨63390,66469173⟩,⟨67913,71049309⟩]=true := by decide +kernel
theorem leaf6x4r1p2q5m4a0q5 : Settle 5 4 6 1 2 5 345000 134826 35967 59465 3440230 5554 69897296345663719317973 := by
  apply settle lane6x4r1p2q5m4a0 <;> decide +kernel
theorem lane6x4r1p2q5m4a1 : pathTest 5 4 6 345000 134308 3508650 4927 1793 14366516 [⟨2329,14439306⟩,⟨3044,14672425⟩,⟨3759,14984029⟩,⟨4714,15468196⟩,⟨6383,16425080⟩,⟨8610,17895064⟩,⟨9174,17909448⟩,⟨9926,18029807⟩,⟨10678,18243381⟩,⟨11682,18642548⟩,⟨12434,19009624⟩,⟨13437,19571241⟩,⟨14440,20199331⟩,⟨15778,21118553⟩,⟨17533,22431974⟩,⟨19874,24321647⟩,⟨22214,26321738⟩,⟨23552,27502436⟩,⟨25336,29109496⟩,⟨28627,32150181⟩,⟨30508,33922230⟩,⟨33016,36314506⟩,⟨37405,40563020⟩,⟨39913,43017776⟩,⟨43258,46315071⟩,⟨47647,50673152⟩,⟨53499,56525582⟩,⟨59351,62412657⟩,⟨62695,65788508⟩,⟨67154,70300614⟩]=true := by decide +kernel
theorem leaf6x4r1p2q5m4a1q5 : Settle 5 4 6 1 2 5 345000 134308 36263 59767 3508650 4927 69937208222333192339162 := by
  apply settle lane6x4r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x4r1p2q5m4

section UnitBirch6x4r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x4r1p3q6m4a0 : pathTest 5 4 6 345000 135206 3508650 5518 1797 14382903 [⟨2334,14456342⟩,⟨3051,14690546⟩,⟨3768,15003348⟩,⟨4725,15488858⟩,⟨6399,16449089⟩,⟨8631,17915037⟩,⟨9204,17931636⟩,⟨9968,18057408⟩,⟨10732,18278411⟩,⟨11751,18689175⟩,⟨12515,19066333⟩,⟨13534,19642428⟩,⟨14553,20285817⟩,⟨15913,21226758⟩,⟨17696,22568972⟩,⟨20074,24497565⟩,⟨22452,26537830⟩,⟨23811,27740941⟩,⟨25623,29377893⟩,⟨28966,32473979⟩,⟨30877,34277898⟩,⟨33425,36712594⟩,⟨37883,41034154⟩,⟨40430,43530103⟩,⟨43828,46883180⟩,⟨48286,51313730⟩,⟨54231,57263512⟩,⟨60176,63247695⟩,⟨63573,66678802⟩,⟨68103,71264835⟩]=true := by decide +kernel
theorem leaf6x4r1p3q6m4a0q6 : Settle 5 4 6 1 3 6 345000 135206 36333 63635 3508650 5518 74469475878865100321388 := by
  apply settle lane6x4r1p3q6m4a0 <;> decide +kernel
theorem lane6x4r1p3q6m4a1 : pathTest 5 4 6 345000 134878 3508650 4878 1794 14376920 [⟨2330,14449597⟩,⟨3046,14682970⟩,⟨3762,14995012⟩,⟨4717,15479176⟩,⟨6388,16437203⟩,⟨8616,17908035⟩,⟨9182,17922539⟩,⟨9938,18043958⟩,⟨10694,18259387⟩,⟨11702,18661282⟩,⟨12458,19031221⟩,⟨13466,19596905⟩,⟨14474,20229389⟩,⟨15818,21154340⟩,⟨17582,22476447⟩,⟨19934,24377311⟩,⟨22286,26389660⟩,⟨23630,27576673⟩,⟨25422,29192165⟩,⟨28729,32249575⟩,⟨30619,34031062⟩,⟨33139,36435923⟩,⟨37549,40706443⟩,⟨40069,43173759⟩,⟨43429,46486794⟩,⟨47839,50866793⟩,⟨53719,56748400⟩,⟨59599,62664606⟩,⟨62959,66057086⟩,⟨67439,70591007⟩]=true := by decide +kernel
theorem leaf6x4r1p3q6m4a1q6 : Settle 5 4 6 1 3 6 345000 134878 36680 58429 3508650 4878 74264589038107123731677 := by
  apply settle lane6x4r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x4r1p3q6m4

section UnitBirch6x5r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x5r1p2q5m4a0 : pathTest 5 5 6 345000 135396 3391060 5581 1872 14971942 [⟨2431,15048708⟩,⟨3178,15292922⟩,⟨3924,15618473⟩,⟨4920,16123799⟩,⟨6662,17122996⟩,⟨8985,18648007⟩,⟨9555,18663029⟩,⟨10316,18782631⟩,⟨11077,18994548⟩,⟨12092,19390650⟩,⟨12852,19755315⟩,⟨13867,20314850⟩,⟨14881,20941006⟩,⟨16235,21859789⟩,⟨18010,23174192⟩,⟨20378,25068983⟩,⟨22745,27077664⟩,⟨24098,28264190⟩,⟨25903,29881160⟩,⟨29232,32942598⟩,⟨31134,34727322⟩,⟨33671,37138800⟩,⟨38110,41423204⟩,⟨40646,43899272⟩,⟨44029,47226849⟩,⟨48468,51626513⟩,⟨54387,57537046⟩,⟨60306,63484222⟩,⟨63688,66894824⟩,⟨68198,71454240⟩]=true := by decide +kernel
theorem leaf6x5r1p2q5m4a0q5 : Settle 5 5 6 1 2 5 345000 135396 36561 60696 3391060 5581 74767457471423819367435 := by
  apply settle lane6x5r1p2q5m4a0 <;> decide +kernel
theorem lane6x5r1p2q5m4a1 : pathTest 5 5 6 345000 132221 3440230 4869 1874 15014628 [⟨2434,15090663⟩,⟨3182,15334533⟩,⟨3929,15660072⟩,⟨4927,16165987⟩,⟨6671,17165752⟩,⟨8998,18701625⟩,⟨9548,18713338⟩,⟨10282,18822363⟩,⟨11016,19018590⟩,⟨11995,19388282⟩,⟨12728,19730279⟩,⟨13707,20256939⟩,⟨14685,20848142⟩,⟨15991,21718173⟩,⟨17703,22966403⟩,⟨19987,24770974⟩,⟨22270,26688528⟩,⟨23575,27822854⟩,⟨25315,29369333⟩,⟨28525,32301789⟩,⟨30360,34013979⟩,⟨32807,36328431⟩,⟨37088,40443382⟩,⟨39535,42824302⟩,⟨42798,46024147⟩,⟨47079,50256316⟩,⟨52788,55945122⟩,⟨58497,61671435⟩,⟨61759,64956145⟩,⟨66110,69349013⟩]=true := by decide +kernel
theorem leaf6x5r1p2q5m4a1q5 : Settle 5 5 6 1 2 5 345000 132221 36592 59790 3440230 4869 71171275705108234649352 := by
  apply settle lane6x5r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x5r1p2q5m4

section UnitBirch6x5r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x5r1p3q6m4a0 : pathTest 5 5 6 345000 135965 3440230 5561 1886 15091943 [⟨2450,15169206⟩,⟨3203,15415307⟩,⟨3955,15743437⟩,⟨4959,16252791⟩,⟨6715,17259985⟩,⟨9057,18797443⟩,⟨9629,18812363⟩,⟨10393,18931888⟩,⟨11156,19143535⟩,⟨12175,19539862⟩,⟨12938,19904919⟩,⟨13957,20465256⟩,⟨14975,21092514⟩,⟨16333,22012238⟩,⟨18115,23329653⟩,⟨20491,25228277⟩,⟨22867,27242368⟩,⟨24224,28431263⟩,⟨26035,30052211⟩,⟨29376,33122455⟩,⟨31285,34912646⟩,⟨33831,37331372⟩,⟨38286,41629288⟩,⟨40831,44113205⟩,⟨44226,47451480⟩,⟨48681,51865761⟩,⟨54621,57795894⟩,⟨60561,63763045⟩,⟨63955,67185193⟩,⟨68482,71761134⟩]=true := by decide +kernel
theorem leaf6x5r1p3q6m4a0q6 : Settle 5 5 6 1 3 6 345000 135965 36713 64154 3440230 5561 79427888910330924609076 := by
  apply settle lane6x5r1p3q6m4a0 <;> decide +kernel
theorem lane6x5r1p3q6m4a1 : pathTest 5 5 6 345000 132221 3440230 4779 1874 15014628 [⟨2434,15090663⟩,⟨3182,15334533⟩,⟨3929,15660072⟩,⟨4927,16165987⟩,⟨6671,17165752⟩,⟨8998,18701625⟩,⟨9548,18713338⟩,⟨10282,18822363⟩,⟨11016,19018590⟩,⟨11995,19388282⟩,⟨12728,19730279⟩,⟨13707,20256939⟩,⟨14685,20848142⟩,⟨15991,21718173⟩,⟨17703,22966403⟩,⟨19987,24770974⟩,⟨22270,26688528⟩,⟨23575,27822854⟩,⟨25315,29369333⟩,⟨28525,32301789⟩,⟨30360,34013979⟩,⟨32807,36328431⟩,⟨37088,40443382⟩,⟨39535,42824302⟩,⟨42798,46024147⟩,⟨47079,50256316⟩,⟨52788,55945122⟩,⟨58497,61671435⟩,⟨61759,64956145⟩,⟨66110,69349013⟩]=true := by decide +kernel
theorem leaf6x5r1p3q6m4a1q6 : Settle 5 5 6 1 3 6 345000 132221 36334 54581 3440230 4779 74104549252533924558719 := by
  apply settle lane6x5r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x5r1p3q6m4

section UnitBirch6x6r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x6r1p2q5m4a0 : pathTest 5 6 6 345000 135257 3508650 5337 1871 14993230 [⟨2430,15069020⟩,⟨3177,15312461⟩,⟨3923,15637496⟩,⟨4919,16142307⟩,⟨6661,17140791⟩,⟨8985,18674524⟩,⟨9549,18687429⟩,⟨10303,18802798⟩,⟨11056,19009051⟩,⟨12062,19396915⟩,⟨12815,19754755⟩,⟨13820,20304298⟩,⟨14825,20920655⟩,⟨16165,21824673⟩,⟨17923,23120239⟩,⟨20268,24989413⟩,⟨22613,26973315⟩,⟨23953,28145369⟩,⟨25740,29742508⟩,⟨29037,32768657⟩,⟨30921,34533617⟩,⟨33433,36917933⟩,⟨37829,41155836⟩,⟨40341,43606052⟩,⟨43692,46899321⟩,⟨48088,51253198⟩,⟨53950,57103329⟩,⟨59812,62990385⟩,⟨63161,66366304⟩,⟨67628,70880578⟩]=true := by decide +kernel
theorem leaf6x6r1p2q5m4a0q5 : Settle 5 6 6 1 2 5 345000 135257 36519 60839 3508650 5337 76918660261316777630259 := by
  apply settle lane6x6r1p2q5m4a0 <;> decide +kernel
theorem lane6x6r1p2q5m4a1 : pathTest 5 6 6 345000 133170 3577067 4723 1884 15092719 [⟨2447,15169220⟩,⟨3198,15414030⟩,⟨3949,15741234⟩,⟨4952,16249595⟩,⟨6705,17254381⟩,⟨9044,18798402⟩,⟨9598,18810200⟩,⟨10337,18920114⟩,⟨11076,19117915⟩,⟨12063,19491100⟩,⟨12802,19836352⟩,⟨13788,20367424⟩,⟨14774,20964123⟩,⟨16089,21841009⟩,⟨17814,23099758⟩,⟨20115,24919023⟩,⟨22416,26852824⟩,⟨23730,27995557⟩,⟨25484,29555193⟩,⟨28718,32510736⟩,⟨30566,34235631⟩,⟨33032,36568740⟩,⟨37346,40716445⟩,⟨39811,43115387⟩,⟨43098,46339365⟩,⟨47411,50603840⟩,⟨53163,56336241⟩,⟨58915,62106299⟩,⟨62202,65416490⟩,⟨66585,69842031⟩]=true := by decide +kernel
theorem leaf6x6r1p2q5m4a1q5 : Settle 5 6 6 1 2 5 345000 133170 37288 60459 3577067 4723 75027982382565547063235 := by
  apply settle lane6x6r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x6r1p2q5m4

section UnitBirch6x6r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x6r1p3q6m4a0 : pathTest 5 6 6 345000 135637 3577067 5303 1890 15147282 [⟨2455,15223855⟩,⟨3210,15469927⟩,⟨3964,15798485⟩,⟨4970,16308396⟩,⟨6730,17317224⟩,⟨9077,18866364⟩,⟨9642,18878970⟩,⟨10397,18993375⟩,⟨11152,19198604⟩,⟨12159,19584356⟩,⟨12913,19940621⟩,⟨13920,20488474⟩,⟨14926,21102690⟩,⟨16269,22005207⟩,⟨18030,23298731⟩,⟨20379,25166056⟩,⟨22728,27148979⟩,⟨24070,28320554⟩,⟨25860,29917665⟩,⟨29162,32944076⟩,⟨31049,34709701⟩,⟨33566,37096216⟩,⟨37970,41338076⟩,⟨40486,43790366⟩,⟨43842,47086395⟩,⟨48245,51444780⟩,⟨54117,57302212⟩,⟨59988,63196108⟩,⟨63343,66576986⟩,⟨67818,71098051⟩]=true := by decide +kernel
theorem leaf6x6r1p3q6m4a0q6 : Settle 5 6 6 1 3 6 345000 135637 36622 60603 3577067 5303 81603763378632353708307 := by
  apply settle lane6x6r1p3q6m4a0 <;> decide +kernel
theorem lane6x6r1p3q6m4a1 : pathTest 5 6 6 345000 134119 3577067 4647 1887 15113731 [⟨2451,15190482⟩,⟨3203,15435705⟩,⟨3955,15763387⟩,⟨4959,16272276⟩,⟨6715,17278807⟩,⟨9057,18824563⟩,⟨9615,18836686⟩,⟨10361,18948509⟩,⟨11106,19149204⟩,⟨12100,19526994⟩,⟨12845,19876593⟩,⟨13839,20414083⟩,⟨14833,21017719⟩,⟨16159,21904646⟩,⟨17898,23176923⟩,⟨20217,25014338⟩,⟨22536,26966648⟩,⟨23861,28120675⟩,⟨25629,29694866⟩,⟨28890,32678461⟩,⟨30753,34419036⟩,⟨33238,36772116⟩,⟨37586,40955451⟩,⟨40070,43374313⟩,⟨43384,46626455⟩,⟨47732,50927434⟩,⟨53530,56707775⟩,⟨59328,62525700⟩,⟨62641,65862927⟩,⟨67059,70324822⟩]=true := by decide +kernel
theorem leaf6x6r1p3q6m4a1q6 : Settle 5 6 6 1 3 6 345000 134119 35830 53782 3577067 4647 78678998183653217327690 := by
  apply settle lane6x6r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x6r1p3q6m4

section UnitBirch6x7r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x7r1p2q5m4a0 : pathTest 5 7 6 345000 133313 3912300 5116 1802 14422754 [⟨2341,14496494⟩,⟨3060,14731340⟩,⟨3779,15044942⟩,⟨4739,15531854⟩,⟨6417,16494135⟩,⟨8655,17963094⟩,⟨9217,17978702⟩,⟨9968,18099694⟩,⟨10718,18312825⟩,⟨11719,18710235⟩,⟨12469,19075576⟩,⟨13470,19634846⟩,⟨14471,20260349⟩,⟨15806,21175679⟩,⟨17557,22483747⟩,⟨19892,24365641⟩,⟨22227,26358841⟩,⟨23561,27534652⟩,⟨25341,29136442⟩,⟨28624,32167056⟩,⟨30500,33933057⟩,⟨33003,36318969⟩,⟨37381,40554476⟩,⟨39883,43002206⟩,⟨43220,46290256⟩,⟨47598,50635884⟩,⟨53436,56472620⟩,⟨59274,62344222⟩,⟨62610,65711309⟩,⟨67059,70212479⟩]=true := by decide +kernel
theorem leaf6x7r1p2q5m4a0q5 : Settle 5 7 6 1 2 5 345000 133313 38453 61375 3912300 5116 77087527896151549880243 := by
  apply settle lane6x7r1p2q5m4a0 <;> decide +kernel
theorem lane6x7r1p2q5m4a1 : pathTest 5 7 6 345000 135447 3912300 4624 1807 14477311 [⟨2347,14550640⟩,⟨3068,14785661⟩,⟨3788,15099352⟩,⟨4750,15586894⟩,⟨6432,16550927⟩,⟨8675,18031562⟩,⟨9243,18045940⟩,⟨10002,18167333⟩,⟨10761,18382940⟩,⟨11773,18785398⟩,⟨12531,19155474⟩,⟨13543,19722251⟩,⟨14555,20356142⟩,⟨15905,21283868⟩,⟨17675,22608865⟩,⟨20036,24515118⟩,⟨22397,26533574⟩,⟨23746,27724201⟩,⟨25545,29345042⟩,⟨28864,32412034⟩,⟨30761,34199377⟩,⟨33291,36612909⟩,⟨37718,40898626⟩,⟨40247,43374145⟩,⟨43621,46700275⟩,⟨48047,51095379⟩,⟨53950,56999132⟩,⟨59852,62936775⟩,⟨63225,66342036⟩,⟨67723,70893769⟩]=true := by decide +kernel
theorem leaf6x7r1p2q5m4a1q5 : Settle 5 7 6 1 2 5 345000 135447 38839 61899 3912300 4624 80188958459219190580918 := by
  apply settle lane6x7r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x7r1p2q5m4

section UnitBirch6x7r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x7r1p3q6m4a0 : pathTest 5 7 6 345000 133739 3988590 5050 1819 14573906 [⟨2362,14647563⟩,⟨3088,14884122⟩,⟨3814,15200429⟩,⟨4782,15691039⟩,⟨6475,16661379⟩,⟨8733,18151801⟩,⟨9293,18165274⟩,⟨10040,18282042⟩,⟨10787,18490223⟩,⟨11783,18879875⟩,⟨12530,19239399⟩,⟨13526,19790204⟩,⟨14522,20407141⟩,⟨15851,21311569⟩,⟨17594,22605629⟩,⟨19919,24470190⟩,⟨22243,26446125⟩,⟨23571,27612671⟩,⟨25343,29202466⟩,⟨28611,32211663⟩,⟨30478,33965472⟩,⟨32969,36335538⟩,⟨37327,40545217⟩,⟨39817,42978068⟩,⟨43139,46247656⟩,⟨47497,50569313⟩,⟨53309,56375528⟩,⟨59120,62216276⟩,⟨62441,65566399⟩,⟨66869,70044154⟩]=true := by decide +kernel
theorem leaf6x7r1p3q6m4a0q6 : Settle 5 7 6 1 3 6 345000 133739 36404 56855 3988590 5050 80281098960676974700570 := by
  apply settle lane6x7r1p3q6m4a0 <;> decide +kernel
theorem lane6x7r1p3q6m4a1 : pathTest 5 7 6 345000 135447 3988590 4537 1824 14617980 [⟨2369,14691824⟩,⟨3097,14929001⟩,⟨3825,15246146⟩,⟨4796,15738246⟩,⟨6494,16711419⟩,⟨8760,18206683⟩,⟨9327,18220726⟩,⟨10085,18340608⟩,⟨10842,18553599⟩,⟨11853,18952367⟩,⟨12610,19319330⟩,⟨13621,19882005⟩,⟨14631,20511154⟩,⟨15979,21433029⟩,⟨17746,22750352⟩,⟨20104,24647783⟩,⟨22462,26658176⟩,⟨23809,27844247⟩,⟨25606,29459907⟩,⟨28921,32517849⟩,⟨30815,34299725⟩,⟨33341,36706302⟩,⟨37761,40980603⟩,⟨40287,43450931⟩,⟨43656,46769484⟩,⟨48076,51155659⟩,⟨53970,57047136⟩,⟨59864,62974048⟩,⟨63232,66372937⟩,⟨67723,70916009⟩]=true := by decide +kernel
theorem leaf6x7r1p3q6m4a1q6 : Settle 5 7 6 1 3 6 345000 135447 36185 54314 3988590 4537 82385935118903596697810 := by
  apply settle lane6x7r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x7r1p3q6m4

section UnitBirch6x8r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x8r1p2q5m4a0 : pathTest 5 8 6 345000 133170 3781183 4924 1900 15221876 [⟨2468,15299022⟩,⟨3226,15546089⟩,⟨3983,15875855⟩,⟨4994,16388142⟩,⟨6762,17401283⟩,⟨9121,18958092⟩,⟨9674,18969553⟩,⟨10413,19078318⟩,⟨11151,19274191⟩,⟨12136,19643858⟩,⟨12874,19986363⟩,⟨13859,20513787⟩,⟨14843,21106180⟩,⟨16157,21978412⟩,⟨17879,23230115⟩,⟨20177,25041209⟩,⟨22475,26967458⟩,⟨23788,28106760⟩,⟨25539,29660615⟩,⟨28770,32608456⟩,⟨30616,34329037⟩,⟨33078,36655449⟩,⟨37386,40793064⟩,⟨39847,43186006⟩,⟨43130,46403577⟩,⟨47438,50660321⟩,⟨53182,56381673⟩,⟨58926,62141179⟩,⟨62208,65445083⟩,⟨66585,69863075⟩]=true := by decide +kernel
theorem leaf6x8r1p2q5m4a0q5 : Settle 5 8 6 1 2 5 345000 133170 36855 60619 3781183 4924 79303737225280111071850 := by
  apply settle lane6x8r1p2q5m4a0 <;> decide +kernel
theorem lane6x8r1p2q5m4a1 : pathTest 5 8 6 345000 136965 3781183 4501 1914 15337644 [⟨2486,15415190⟩,⟨3250,15664114⟩,⟨4013,15996463⟩,⟨5032,16512798⟩,⟨6814,17533989⟩,⟨9191,19102289⟩,⟨9762,19115021⟩,⟨10524,19230228⟩,⟨11286,19436868⟩,⟨12302,19825191⟩,⟨13064,20184523⟩,⟨14080,20736302⟩,⟨15096,21355653⟩,⟨16451,22264976⟩,⟨18228,23568676⟩,⟨20599,25451605⟩,⟨22969,27450611⟩,⟨24324,28632694⟩,⟨26131,30243962⟩,⟨29464,33297190⟩,⟨31369,35078874⟩,⟨33909,37486267⟩,⟨38354,41766244⟩,⟨40894,44241261⟩,⟨44281,47566957⟩,⟨48725,51965053⟩,⟨54652,57876387⟩,⟨60579,63825719⟩,⟨63966,67238460⟩,⟨68482,71800490⟩]=true := by decide +kernel
theorem leaf6x8r1p2q5m4a1q5 : Settle 5 8 6 1 2 5 345000 136965 39720 62593 3781183 4501 86639068243922009247646 := by
  apply settle lane6x8r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x8r1p2q5m4

section UnitBirch6x8r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x8r1p3q6m4a0 : pathTest 5 8 6 345000 136074 3836010 4881 1919 15421333 [⟨2492,15497473⟩,⟨3258,15745756⟩,⟨4023,16078115⟩,⟨5045,16595126⟩,⟨6832,17618040⟩,⟨9215,19207597⟩,⟨9775,19216117⟩,⟨10522,19322560⟩,⟨11269,19517867⟩,⟨12265,19888393⟩,⟨13012,20233011⟩,⟨14008,20763980⟩,⟨15004,21361620⟩,⟨16332,22240931⟩,⟨18075,23505554⟩,⟨20399,25334743⟩,⟨22723,27280922⟩,⟨24051,28432349⟩,⟨25823,30003821⟩,⟨29091,32983908⟩,⟨30958,34723354⟩,⟨33449,37076360⟩,⟨37806,41259904⟩,⟨40296,43680514⟩,⟨43617,46934726⟩,⟨47974,51239231⟩,⟨53785,57026619⟩,⟨59596,62852755⟩,⟨62916,66194648⟩,⟨67344,70663808⟩,⟨68037,71364333⟩]=true := by decide +kernel
theorem leaf6x8r1p3q6m4a0q6 : Settle 5 8 6 1 3 6 345000 136074 36285 54431 3836010 4881 87249471782584765746381 := by
  apply settle lane6x8r1p3q6m4a0 <;> decide +kernel
theorem lane6x8r1p3q6m4a1 : pathTest 5 8 6 345000 138483 3836010 4458 1934 15495013 [⟨2512,15573471⟩,⟨3284,15825084⟩,⟨4055,16160974⟩,⟨5084,16682413⟩,⟨6884,17713930⟩,⟨9285,19298266⟩,⟨9862,19311105⟩,⟨10633,19427728⟩,⟨11403,19636658⟩,⟨12431,20029790⟩,⟨13201,20393090⟩,⟨14228,20951084⟩,⟨15255,21577367⟩,⟨16626,22497749⟩,⟨18423,23816558⟩,⟨20821,25721472⟩,⟨23218,27743743⟩,⟨24588,28939166⟩,⟨26415,30568573⟩,⟨29786,33657102⟩,⟨31712,35458671⟩,⟨34281,37893842⟩,⟨38775,42221430⟩,⟨41343,44723937⟩,⟨44769,48088170⟩,⟨49263,52536028⟩,⟨55257,58514495⟩,⟨61250,64530331⟩,⟨64674,67980477⟩,⟨69241,72594174⟩]=true := by decide +kernel
theorem leaf6x8r1p3q6m4a1q6 : Settle 5 8 6 1 3 6 345000 138483 36996 55532 3836010 4458 91628843221827707881744 := by
  apply settle lane6x8r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x8r1p3q6m4

section UnitBirch6x9r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x9r1p2q5m4a0 : pathTest 5 9 6 345000 139257 3691100 4993 1985 16044385 [⟨2579,16120260⟩,⟨3371,16374521⟩,⟨4163,16716926⟩,⟨5219,17249411⟩,⟨7067,18304756⟩,⟨9531,19985910⟩,⟨10090,19986508⟩,⟨10837,20080814⟩,⟨11583,20262833⟩,⟨12579,20615565⟩,⟨13325,20946543⟩,⟨14321,21460472⟩,⟨15316,22041339⟩,⟨16644,22900535⟩,⟨18386,24140621⟩,⟨20709,25941404⟩,⟨23032,27863183⟩,⟨24359,29001822⟩,⟨26130,30557985⟩,⟨29396,33513393⟩,⟨31262,35240650⟩,⟨33751,37578410⟩,⟨38106,41740346⟩,⟨40595,44150423⟩,⟨43914,47391445⟩,⟨48269,51681374⟩,⟨54077,57451884⟩,⟨59884,63262629⟩,⟨63202,66596883⟩,⟨67628,71057328⟩,⟨69628,73077006⟩]=true := by decide +kernel
theorem leaf6x9r1p2q5m4a0q5 : Settle 5 9 6 1 2 5 345000 139257 39552 63407 3691100 4993 93873035343196817697707 := by
  apply settle lane6x9r1p2q5m4a0 <;> decide +kernel
theorem lane6x9r1p2q5m4a1 : pathTest 5 9 6 345000 137914 3691100 4800 1997 15998127 [⟨2594,16079219⟩,⟨3390,16338609⟩,⟨4186,16685291⟩,⟨5249,17223867⟩,⟨7107,18288488⟩,⟨9586,19924240⟩,⟨10158,19935587⟩,⟨10921,20045852⟩,⟨11683,20245015⟩,⟨12701,20622083⟩,⟨13463,20971668⟩,⟨14481,21511191⟩,⟨15498,22117934⟩,⟨16855,23011586⟩,⟨18635,24296732⟩,⟨21009,26157338⟩,⟨23383,28138221⟩,⟨24739,29310180⟩,⟨26549,30910723⟩,⟨29886,33946202⟩,⟨31793,35719126⟩,⟨34337,38117641⟩,⟨38788,42384629⟩,⟨41331,44853414⟩,⟨44723,48173230⟩,⟨49174,52566113⟩,⟨55109,58472005⟩,⟨61043,64417333⟩,⟨64434,67828641⟩,⟨68957,72391231⟩]=true := by decide +kernel
theorem leaf6x9r1p2q5m4a1q5 : Settle 5 9 6 1 2 5 345000 137914 40712 63027 3691100 4800 92211994866547880565980 := by
  apply settle lane6x9r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x9r1p2q5m4

section UnitBirch6x9r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x9r1p3q6m4a0 : pathTest 5 9 6 345000 141165 3708860 4968 1997 16148524 [⟨2594,16224472⟩,⟨3391,16480063⟩,⟨4187,16824003⟩,⟨5250,17359828⟩,⟨7109,18421228⟩,⟨9589,20115860⟩,⟨10156,20116259⟩,⟨10913,20212221⟩,⟨11669,20397549⟩,⟨12679,20756883⟩,⟨13435,21093736⟩,⟨14445,21616943⟩,⟨15454,22208106⟩,⟨16800,23081748⟩,⟨18565,24341665⟩,⟨20920,26171437⟩,⟨23275,28123401⟩,⟨24620,29279403⟩,⟨26415,30859000⟩,⟨29726,33858913⟩,⟨31618,35612132⟩,⟨34141,37984097⟩,⟨38556,42206761⟩,⟨41079,44651422⟩,⟨44443,47938348⟩,⟨48858,52289596⟩,⟨54745,58141055⟩,⟨60632,64033878⟩,⟨63996,67415364⟩,⟨68482,71937478⟩,⟨70582,74058698⟩]=true := by decide +kernel
theorem leaf6x9r1p3q6m4a0q6 : Settle 5 9 6 1 3 6 345000 141165 39283 58928 3708860 4968 102126925718681702356478 := by
  apply settle lane6x9r1p3q6m4a0 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x9r1p3q6m4

section UnitBirch6x10r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x10r1p2q5m4a0 : pathTest 5 10 6 345000 141534 3577067 4876 2063 16676469 [⟨2679,16754937⟩,⟨3502,17018855⟩,⟨4324,17373997⟩,⟨5422,17927419⟩,⟨7342,19023576⟩,⟨9902,20772956⟩,⟨11225,20864138⟩,⟨11981,21043589⟩,⟨12990,21393052⟩,⟨13746,21722119⟩,⟨14755,22234093⟩,⟨15763,22813941⟩,⟨17109,23673684⟩,⟨18874,24916554⟩,⟨21228,26725112⟩,⟨23581,28657485⟩,⟨24926,29804258⟩,⟨26720,31371711⟩,⟨30029,34351709⟩,⟨31920,36094982⟩,⟨34442,38455232⟩,⟨36333,40246765⟩,⟨38855,42659961⟩,⟨41377,45095811⟩,⟨44740,48372506⟩,⟨49153,52711344⟩,⟨55037,58548246⟩,⟨60921,64428529⟩,⟨64283,67803275⟩,⟨68767,72317730⟩,⟨70767,74335580⟩]=true := by decide +kernel
theorem leaf6x10r1p2q5m4a0q5 : Settle 5 10 6 1 2 5 345000 141534 40637 64605 3577067 4876 102298839895589895004094 := by
  apply settle lane6x10r1p2q5m4a0 <;> decide +kernel
theorem lane6x10r1p2q5m4a1 : pathTest 5 10 6 345000 142658 3619122 4752 2099 16816789 [⟨2726,16901830⟩,⟨3563,17174448⟩,⟨4400,17538914⟩,⟨5517,18104764⟩,⟨7470,19223672⟩,⟨10076,20943235⟩,⟨11453,21065602⟩,⟨12240,21267831⟩,⟨13290,21651190⟩,⟨14076,22007231⟩,⟨15126,22557434⟩,⟨16176,23177618⟩,⟨17576,24091540⟩,⟨19412,25407218⟩,⟨21861,27314725⟩,⟨24310,29347790⟩,⟨25709,30551576⟩,⟨27576,32196006⟩,⟨31020,35318382⟩,⟨32988,37142840⟩,⟨35612,39610602⟩,⟨37580,41483141⟩,⟨40204,44003575⟩,⟨42828,46546507⟩,⟨46327,49965749⟩,⟨50919,54491818⟩,⟨57042,60578170⟩,⟨63165,66707415⟩,⟨66663,70223667⟩,⟨71329,74927292⟩]=true := by decide +kernel
theorem leaf6x10r1p2q5m4a1q5 : Settle 5 10 6 1 2 5 345000 142658 42113 65195 3619122 4752 105370341637297735873728 := by
  apply settle lane6x10r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x10r1p2q5m4

section UnitBirch6x10r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x10r1p3q6m4a0 : pathTest 5 10 6 345000 137534 3619122 4789 2075 16622176 [⟨2695,16706366⟩,⟨3523,16976176⟩,⟨4350,17336369⟩,⟨5454,17895681⟩,⟨7385,19002045⟩,⟨9960,20700761⟩,⟨11282,20814040⟩,⟨12037,21003013⟩,⟨13045,21362802⟩,⟨13800,21698061⟩,⟨14808,22216970⟩,⟨15816,22803038⟩,⟨17160,23668320⟩,⟨18923,24916787⟩,⟨21275,26730840⟩,⟨23626,28666834⟩,⟨24970,29815204⟩,⟨26762,31383688⟩,⟨30068,34365029⟩,⟨31957,36108302⟩,⟨34477,38468753⟩,⟨36366,40259716⟩,⟨38885,42671558⟩,⟨41404,45105800⟩,⟨44764,48381020⟩,⟨49172,52716483⟩,⟨55051,58550030⟩,⟨60929,64425565⟩,⟨64288,67797893⟩,⟨68767,72308002⟩]=true := by decide +kernel
theorem leaf6x10r1p3q6m4a0q6 : Settle 5 10 6 1 3 6 345000 137534 36742 55151 3619122 4789 97399106614043982913059 := by
  apply settle lane6x10r1p3q6m4a0 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x10r1p3q6m4
