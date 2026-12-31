import ProximityPrize.SubmissionLower.Slateord5_15
import ProximityPrize.SubmissionLower.BevelSelectD
import ProximityPrize.SubmissionLower.TicketRows
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- SixLinearRows
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section SixLinearRows
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{cuts:List ℕ}{xs:List Node}
def lineChain(b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (nodeTest b u a 0 l e i x || nodeTestF b u a 0 l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && pairTest b u a 0 l e i x j y &&
   lineChain b u a w l e j y xs
theorem line_march(he:0<e)(hk:k≤u*w/(6*radius u))
  (h:lineChain b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (Offer b u a 0 l e s z∨OfferF b u a 0 l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[lineChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (node_sound he) (node_soundF he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[lineChain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh
def linearPage(b u a w l e z i x:ℕ)(xs:List Node):=
 decide (floorCash u≤cash b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b∧LinearPermit b u a w z) && lineChain b u z w l e i x xs
theorem linearPage_basic(h:linearPage b u a w l e z i x xs=true):
  Basics b u a w l e∧LinearPermit b u a w z∧lineChain b u z w l e i x xs=true:=by
 rw[linearPage,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩
structure LineCardM(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∃z:ℕ,LinearPermit b u a w z∧ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
   ∀t≤w,MixedLin b u z 0 l e t (r t)
end Aster71.Swell
end
end SixLinearRows
section BevelPlans
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
def PlanB(b u:ℕ):= ∃a w l d c,Card b u a w l d c∧MapReady b u a w w w u u l d c
end Aster71.Bevel
end BevelPlans
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Aster71.Swell.Affine
open Deck Tests
abbrev Scheme := (ℕ × ℕ × Bool) × Bool
variable {σ : Scheme} {b u₁ : ℕ}
def stride (σ : Scheme) := if σ.2 then 1 else if 30≤σ.1.1 then 1 else 2
def amount (σ : Scheme) (b u : ℕ) := if σ.1.1 < 20 then Tests.income b u else 264939999999999998
def budget (σ : Scheme) (b u : ℕ) :=
  if 30≤σ.1.1 then (if σ.1.1=31 then Tests.income b u else 264939999999999998)
  else amount σ b u - 170000000000000
def verticalFast (r : ℕ) (m : Bool) := if r=4 ∧ m=true then 4 else if r=2 ∧ m=false then 2 else 3
def horizontalFast (χ r : ℕ) (m : Bool) (b : ℕ) := if r=4 ∧ m=true then max 4 (3*b-5) else max 3 (if r=2 ∧ χ=24 ∧ b=13 then (if m=true then 20 else 33) else if r=2 ∧ (χ=14 ∨ χ=15 ∨ χ=24) ∧ b=12 then (if m=true then 18 else 30) else if r=2 ∧ m=true then 2*b-5 else if r=3 ∧ 12≤b then 3*b-10 else if r=3 ∧ 9≤b then 3*b-9 else 3*b-5)
def height (σ : Scheme) (u : ℕ) := if σ.2 then verticalFast σ.1.2.1 σ.1.2.2 else vertical u
def lengthX (σ : Scheme) (b u : ℕ) := if σ.2 then horizontalFast σ.1.1 σ.1.2.1 σ.1.2.2 b else horizontal b u
def fastWage (n : ℕ) := 87850+(41*n+39)/40
theorem fastWage_bound (n : ℕ) (_hn : n≤782) :
    7717500000*(43200+n) ≤ fastWage n ^ 2 * 43200 := by
  have hh : 41*n ≤ 40*((41*n+39)/40) := by omega
  unfold fastWage
  nlinarith only [hh,Nat.zero_le n,sq_nonneg ((41*n+39)/40)]
theorem fastWage_pos (n : ℕ) : 0<fastWage n := by
  unfold fastWage
  omega
def wage (σ : Scheme) (b u : ℕ) := if σ.2 then fastWage (b*lengthX σ b u) else rate b u
def cost (σ : Scheme) (b u a w : ℕ) : ℚ :=
  let s := lengthX σ b u
  let t := height σ u
  (wage σ b u:ℚ)^2 * Census.mixed s t b u a w
def gross (σ : Scheme) (b u a w : ℕ) : ℕ :=
  let s := lengthX σ b u
  let t := height σ u
  wage σ b u ^ 2 * t * ((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)
def bill (σ : Scheme) (b u a w : ℕ) : ℕ := (gross σ b u a w + 35999999)/36000000
def billRate (σ : Scheme) (b u : ℕ) := bill σ b u (b-1) (u-2)
theorem gross_identity (ht : height σ u₁≤lengthX σ b u₁) (a w : ℕ) :
    (gross σ b u₁ a w:ℚ) = 36 * cost σ b u₁ a w := by
  have he : 11*u₁*w*height σ u₁ ≤
      (6*u₁*a+6*w*b)*height σ u₁+12*u₁*w*lengthX σ b u₁ := by
    refine (Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  unfold gross cost
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  unfold Census.mixed
  push_cast
  ring
theorem price_le (hp : core b u₁) (a w : ℕ) :
    cost σ b u₁ a w ≤ 1000000*(bill σ b u₁ a w:ℚ) := by
  have ht : height σ u₁ ≤ lengthX σ b u₁ := by
    unfold height lengthX
    split
    · unfold verticalFast horizontalFast;split_ifs <;> omega
    exact (bounds hp).2.2.2.2.2.1.le
  have he := gross_identity ht a w
  have hh : (gross σ b u₁ a w:ℚ) ≤ 36000000*(bill σ b u₁ a w:ℚ) := by
    exact_mod_cast (show gross σ b u₁ a w ≤ 36000000*bill σ b u₁ a w by unfold bill;omega)
  linarith only [he,hh]
def both (σ : Scheme) (b u a w l : ℕ) := 2*l*bill σ b u a w
def drift (σ : Scheme) (b u l : ℕ) := l*billRate σ b u
end Aster71.Swell.Affine
end
set_option autoImplicit false
section TiltOffer
section
/-! The two rational limits used at each pole node allow linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}
def fuel (σ : Scheme) (b u : ℕ) := budget σ b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 18
def cutTest (c m n t x y z r : ℕ) :=
  decide (952*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))
theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/952) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 952*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]
structure Offer (σ : Scheme) (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 952*k<y
  cap : y≤952*l
  gain : Cut (fuel σ b u) (952*(both σ b u a w l+drift σ b u l)) (drift σ b u l)
    (952*both σ b u a w l*47224) y (y-952*k) y (y/952)
  bend : Cut (fuel σ b u) (952*(both σ b u a w l+drift σ b u l)) (drift σ b u l)
    (952*both σ b u a w l*hazard u) y (y-952*k) e (y/952)
theorem Offer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : Offer σ b u a w l e x y) (h₁ : Offer σ b u a w l e x' y') :
    Offer σ b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/952) (y'/952)=blend θ y y'/952 := by unfold blend;ring
  have hD : blend θ (y-952*x) (y'-952*x') = blend θ y y'-952*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hD] at hr
  · have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr
end Aster71.Swell.Affine
end
end
/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {μ τ κ y : ℚ}
def nodeTest (σ : Scheme) (b u a w l e k y : ℕ) :=
  let m := both σ b u a w l
  let n := drift σ b u l
  decide (952*k<y ∧ y≤952*l) &&
    cutTest (fuel σ b u) (952*(m+n)) n (952*m*47224) y (y-952*k) y y &&
    cutTest (fuel σ b u) (952*(m+n)) n (952*m*hazard u) y (y-952*k) e y
theorem node_sound (he : 0<e) (h : nodeTest σ b u a w l e k j=true) :
    Offer σ b u a w l e k j := by
  simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩
def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*τ*(τ-k))<c
theorem slash (hp : 0<y) (he : 0<e)
    (hc : Cut c (952*(m+n)) n (952*m*47224) y (y-952*k) y (y/952))
    (hd : Cut c (952*(m+n)) n (952*m*t) y (y-952*k) e (y/952)) :
    Slash c m n k (952/max 47224 ((t:ℚ)*y/e)) (y/952) := by
  unfold Cut at hc hd
  have hpay : (((952*(m+n):ℕ):ℚ))/(y*(y/952))=((m:ℚ)+n)/((y/952)*(y/952)) := by
    push_cast
    ring
  rw [hpay] at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/952-k=(y-952*k)/952 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-952*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-952*k=0
    · simp [hz]
    · push_cast
      field_simp
theorem Offer.slope (he : 0<e) (h : Offer σ b u a w l e k y) :
    ∃ κ μ τ : ℚ,47224≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 952=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47224 ((hazard u:ℚ)*y/e)
  have hk : 47224≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,952/κ,y/952,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]
end Aster71.Swell.Affine
end
end
/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
open Tests
variable {μ τ : ℚ}
theorem Slash.toll (hp : core b u) (hl : l<18000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (fuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ) :
    Deck.shared l k μ τ (cost σ b u a w) (cost σ b u (b-1) (u-2)) ≤
      1000000*((fuel σ b u:ℚ)+18) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*τ*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hx : 0≤x := by unfold x;positivity
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*cost σ b u a w ≤ 1000000*(both σ b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*cost σ b u (b-1) (u-2) ≤ 1000000*x*(drift σ b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤18000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
    (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (drift σ b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both σ b u a w l:ℚ)+1000000*(τ+1)*(drift σ b u l:ℚ))/(τ*τ) =
      1000000*(((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ) := by
    field_simp
    <;> ring
  rw [he,mul_div_assoc]
  change ((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ+(both σ b u a w l:ℚ)/D<_ at hh
  linarith only [hh]
def Suitable (σ : Scheme) (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*stride σ*(k+1) ∧ y<r+1 ∧ Offer σ b u a w l e k y
end Aster71.Swell.Affine
end
end
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}
theorem Offer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : Offer σ b u a w l e i x) (h₁ : Offer σ b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      Offer σ b u a w l e s z := by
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
end Aster71.Swell.Affine
end
end TiltOffer
section TiltTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}
-- Split the discrete collision charge into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  ((m:ℚ)+n)/(r*r)+n/r+(20*952*t/((38*y+78*952*x)*z)+(952/2:ℚ)*t/(y*z))<c
theorem Turn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Turn c m n t x y z R) (h₁ : Turn c m n t x' y' z' R') :
    Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hT : blend θ (38*y+78*952*x) (38*y'+78*952*x') =
      38*blend θ y y'+78*952*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<38*y+78*952*x by positivity)
    (show 0<38*y'+78*952*x' by positivity) hz hz' (show (0:ℚ)≤20*952*t by positivity)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(952/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)
theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 952*i<j)
    (h : cutTest c (952*(m+n)) n (39*952*t*j) j (j-952*i) ((38*j+40*952*i)*e) j=true) :
    Turn c m n t i (j-952*i) e (j/952) := by
  have hs := cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
    (show 0<(38*j+40*952*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (952:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  rw [show ((952:ℚ)*(m+n))/(j*(j/952))=((m:ℚ)+n)/((j/952)*(j/952)) by ring] at hs
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  rw [show (38:ℚ)*(j-952*i)+78*952*i=38*j+40*952*i by ring]
  field_simp
  <;> ring
structure OfferF (σ : Scheme) (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 952*k<y
  cap : y≤952*l
  gain : Cut (fuel σ b u) (952*(both σ b u a w l+drift σ b u l)) (drift σ b u l)
    (39*952*both σ b u a w l*47224) y (y-952*k) (38*y+40*952*k) (y/952)
  bend : Turn (fuel σ b u) (both σ b u a w l) (drift σ b u l)
    (both σ b u a w l*hazard u) k (y-952*k) e (y/952)
theorem OfferF.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : OfferF σ b u a w l e x y) (h₁ : OfferF σ b u a w l e x' y') :
    OfferF σ b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/952) (y'/952)=blend θ y y'/952 := by unfold blend;ring
  have hD : blend θ (y-952*x) (y'-952*x') = blend θ y y'-952*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (38*y+40*952*x) (38*y'+40*952*x')=
        38*blend θ y y'+40*952*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<38*y+40*952*x by positivity) (show 0<38*y'+40*952*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr
def nodeTestF (σ : Scheme) (b u a w l e k y : ℕ) :=
  let m := both σ b u a w l
  let n := drift σ b u l
  decide (0<k ∧ 952*k<y ∧ y≤952*l) &&
    cutTest (fuel σ b u) (952*(m+n)) n (39*952*m*47224) y (y-952*k) (38*y+40*952*k) y &&
    cutTest (fuel σ b u) (952*(m+n)) n (39*952*(m*hazard u)*y) y (y-952*k) ((38*y+40*952*k)*e) y
theorem node_soundF (he : 0<e) (h : nodeTestF σ b u a w l e k j=true) :
    OfferF σ b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
    (show 0<38*j+40*952*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_sub ha.le] at hx
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩
def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.shiftWidth μ τ k*(τ-k))<c
theorem slashF (hk : (0:ℚ)<k) (hp : 952*k<y) (he : 0<e)
    (hc : Cut c (952*(m+n)) n (39*952*m*47224) y (y-952*k) (38*y+40*952*k) (y/952))
    (hd : Turn c m n (m*t) (k:ℚ) (y-952*k) e (y/952)) :
    SlashF c m n k (952/max 47224 ((t:ℚ)*y/e)) (y/952) := by
  unfold Cut at hc
  have hpay : (((952*(m+n):ℕ):ℚ))/(y*(y/952))=((m:ℚ)+n)/((y/952)*(y/952)) := by
    push_cast
    ring
  rw [hpay] at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/952-k=(y-952*k)/952 := by ring
  have hsmall : (952:ℚ)/max 47224 ((t:ℚ)*y/e) ≤ 1/46 := by
    have hm : (47224:ℚ) ≤ max 47224 ((t:ℚ)*y/e) := le_max_left ..
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
    linarith only [hm]
  rw [show (38:ℚ)*(y-952*k)+78*952*k=38*y+40*952*k by ring] at hd
  rw [Gauge.shiftWidth,ite_eq_left hsmall,Gauge.discreteWidth,hR,max_def]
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
theorem OfferF.slope (he : 0<e) (h : OfferF σ b u a w l e k y) :
    ∃ κ μ τ : ℚ,47224≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 952=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47224 ((hazard u:ℚ)*y/e)
  have hk : 47224≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,952/κ,y/952,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]
open Tests
variable {μ τ : ℚ}
theorem SlashF.toll (hp : core b u) (hl : l<18000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF (fuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ) :
    Deck.sharpened l k μ τ (cost σ b u a w) (cost σ b u (b-1) (u-2)) ≤
      1000000*((fuel σ b u:ℚ)+18) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*Gauge.shiftWidth μ τ k*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hx : 0≤x := by unfold x;positivity
  have hD : 0<D := mul_pos (mul_pos hμ
    (Gauge.shiftWidth_pos μ hτ (by exact_mod_cast hk₀ : (0:ℚ)<k))) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*cost σ b u a w ≤ 1000000*(both σ b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*cost σ b u (b-1) (u-2) ≤ 1000000*x*(drift σ b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤18000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
    (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (drift σ b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both σ b u a w l:ℚ)+1000000*(τ+1)*(drift σ b u l:ℚ))/(τ*τ) =
      1000000*(((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ) := by
    field_simp
    <;> ring
  rw [he,mul_div_assoc]
  change ((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ+(both σ b u a w l:ℚ)/D<_ at hh
  linarith only [hh]
def SuitableF (σ : Scheme) (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*stride σ*(k+1) ∧ y<r+1 ∧ OfferF σ b u a w l e k y
end Aster71.Swell.Affine
end
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}
theorem OfferF.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : OfferF σ b u a w l e i x) (h₁ : OfferF σ b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      OfferF σ b u a w l e s z := by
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
end Aster71.Swell.Affine
end
end TiltTurn
section TiltCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}
def pairTest (σ : Scheme) (b u a w l e i x j y : ℕ) :=
  (nodeTest σ b u a w l e i x && nodeTest σ b u a w l e j y) ||
  (nodeTestF σ b u a w l e i x && nodeTestF σ b u a w l e j y)
def chainMix (σ : Scheme) (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*stride σ)≤ i) &&
      (nodeTest σ b u a w l e i x || nodeTestF σ b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest σ b u a w l e i x j y &&
      chainMix σ b u a w l e j y xs
theorem march_mix (he : 0<e) (hk : k≤u*w/(6*stride σ))
    (h : chainMix σ b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer σ b u a w l e s z ∨ OfferF σ b u a w l e s z) := by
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
def Mixed (σ : Scheme) (b u a w l e q t r : ℕ) :=
  Suitable σ b u a w l e q t r ∨ SuitableF σ b u a w l e q t r
theorem bdr_mix (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chainMix σ b u a w l e i x xs=true) :
    Mixed σ b u a w l e q t (march (q*t/(6*stride σ)) i x xs) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_mix he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*stride σ := by unfold stride;split_ifs <;> decide
  have hx : q*t < 6*stride σ*(s+1) := by
    rw [Nat.mul_comm (6*stride σ)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)
def pageMix (σ : Scheme) (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel σ b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && chainMix σ b u a w l e i x xs
end Aster71.Swell.Affine
end
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}
structure Basics (σ : Scheme) (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤fuel σ b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<18000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b
theorem page_basic (h : pageMix σ b u a w l e i x xs=true) :
    Basics σ b u a w l e ∧ chainMix σ b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩
structure CardD (σ : Scheme) (b u a w z p r l e c : ℕ) : Prop extends Basics σ b u a w l e where
  rule : r=2 ∨ r=3
  supply : OrderedD b a w z p r → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
      ∀ t≤w,Mixed σ b u a w l e u t (f t)
def widen (d : ℕ) (xs : List Node) := xs.map fun v => (⟨d*v.step,v.level⟩ : Node)
theorem march_at_least (hs : chainMix σ b u a w l e i x xs=true) :
    x ≤ march t (d*i) x (widen d xs) := by
  induction xs generalizing i x with
  | nil => simp [widen,march]
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
    change x ≤ march t (d*i) x (⟨d*j,y⟩ :: widen d xs)
    rw [march]
    split
    · exact Nat.le_add_right ..
    exact hs.1.1.2.trans (ih hs.2)
theorem stretch (hd : 0<d) (hs : chainMix σ b u a w l e i x xs=true) :
    march (t/d) i x xs ≤ march t (d*i) x (widen d xs) := by
  induction xs generalizing i x with
  | nil => simp [widen,march]
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨⟨hi,hx⟩,_⟩,hh⟩ := hs
    change march (t/d) i x (⟨j,y⟩ :: xs) ≤ march t (d*i) x (⟨d*j,y⟩ :: widen d xs)
    rw [march,march]
    by_cases hj : t≤d*j
    · have hq : t/d≤j := (Nat.div_le_div_right hj).trans (by rw [Nat.mul_div_cancel_left _ hd])
      rw [if_pos hj,if_pos hq]
      apply Nat.add_le_add_left
      rw [←Nat.mul_sub, Nat.le_div_iff_mul_le (Nat.mul_pos hd (by omega))]
      have ha := Nat.div_mul_le_self ((t/d-i)*(y-x)) (j-i)
      have hb : (t/d-i)*d≤t-d*i := by
        rw [Nat.sub_mul,Nat.mul_comm i d]
        exact Nat.sub_le_sub_right (Nat.div_mul_le_self t d) _
      calc
        _ = ((t/d-i)*(y-x)/(j-i)*(j-i))*d := by ring
        _ ≤ ((t/d-i)*(y-x))*d := Nat.mul_le_mul_right _ ha
        _ = (t/d-i)*d*(y-x) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hb
    rw [if_neg hj]
    split
    next ht =>
      apply le_trans _ (march_at_least hh)
      have he := Nat.sub_le_sub_right ht i
      have hq : (t/d-i)*(y-x)/(j-i) ≤ y-x :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ he)).trans (by rw [Nat.mul_div_cancel_left _ (by omega)])
      omega
    exact ih hh
end Aster71.Swell.Affine
end
end TiltCard
end
