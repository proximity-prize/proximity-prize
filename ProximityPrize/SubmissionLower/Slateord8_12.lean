import ProximityPrize.SubmissionLower.BevelCouple
import ProximityPrize.SubmissionLower.Slateord7_9
import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.Slateord7_13
import ProximityPrize.SubmissionLower.AffineCard
set_option linter.all false
set_option Elab.async false

section AgMerge_Slateord8_16
set_option autoImplicit false

section TiltRates
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false


set_option linter.unusedSectionVars false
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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ trim₀ trim₁ X₀ : ℕ}



variable {M B C J V Z₁ h₀ χ ξ : ℕ}

def atHeight (χ b x y L₁ M B V C J Z₁ h₀ : ℕ) :=
  decide (262144*(C-(969-h₀)*Z₁) ≤
    B*(credit χ b M L₁ x y h₀-J)+V*(credit χ b 8 L₁ x y h₀-J))

/-- Discrete convexity between a height and the last two heights. -/
def Chord (h a b c : ℕ) := (969-h)*b ≤ a+(968-h)*c

theorem Chord.high {h a b c a' b' c' : ℕ} (hx : Chord h a b c)
    (hy : Chord h a' b' c') : Chord h (max a a') (max b b') (max c c') := by
  unfold Chord at *
  rcases le_total b b' with he|he
  · rw [max_eq_right he]
    exact hy.trans (Nat.add_le_add (le_max_right ..) (Nat.mul_le_mul_left _ (le_max_right ..)))
  rw [max_eq_left he]
  exact hx.trans (Nat.add_le_add (le_max_left ..) (Nat.mul_le_mul_left _ (le_max_left ..)))

theorem Chord.line {h : ℕ} (x y : ℕ) (hh : h≤968) :
    Chord h (x+y*(131071+h)) (x+y*(131071+968)) (x+y*(131071+969)) := by
  unfold Chord
  have h₀ : 969-h = 968-h+1 := by omega
  rw [h₀]
  have h₁ : h+(968-h) = 968 := by omega
  nlinarith only [congrArg (fun v : ℕ => v*y) h₁]

theorem Chord.flat {h : ℕ} (x : ℕ) (hh : h≤968) : Chord h x x x := by
  simpa using Chord.line x 0 hh

theorem credit_chord (χ b M L₁ x y h : ℕ) (hl : 1≤h) (hh : h≤968) :
    Chord h (credit χ b M L₁ x y h) (credit χ b M L₁ x y 968) (credit χ b M L₁ x y 969) := by
  unfold credit
  split
  · exact Chord.flat _ hh
  split
  · exact Chord.flat _ hh
  generalize (if x < y then L₁-b else 0) = g
  unfold enhanced
  dsimp only
  repeat' apply Chord.high
  all_goals split
  all_goals try first | exact Chord.flat _ hh | exact Chord.line _ _ hh
  rw [min_eq_left (by omega),min_eq_left (by decide),min_eq_left (by decide)]
  exact Chord.line _ _ hh

theorem Chord.net {h a b c : ℕ} (hx : Chord h a b c) (hh : h≤968) (J : ℕ) :
    Chord h (a-J) (b-J) (c-J) := by
  unfold Chord at *
  rw [Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  apply hx.trans
  rw [show 969-h=968-h+1 by omega,add_mul,one_mul]
  have hy : (968-h)*c ≤ (968-h)*((c-J)+J) := Nat.mul_le_mul_left _ (by omega)
  rw [mul_add] at hy
  omega

def grant (χ b x y L₁ M B V J h : ℕ) :=
  B*(credit χ b M L₁ x y h-J)+V*(credit χ b 8 L₁ x y h-J)

def endCheck (χ b x y L₁ M B V C J Z₁ : ℕ) :=
  let f := grant χ b x y L₁ M B V J
  decide (262144*C ≤ f 969 ∧ f 969 ≤ f 968+262144*Z₁) &&
    atHeight χ b x y L₁ M B V C J Z₁ 0

theorem endCheck_sound {x y : ℕ} (ht : endCheck χ b x y L₁ M B V C J Z₁=true)
    (hs : h₀≤969) : atHeight χ b x y L₁ M B V C J Z₁ h₀=true := by
  simp only [endCheck,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨ha,hb⟩,hc⟩ := ht
  by_cases hlo : h₀=0
  · rwa [hlo]
  rw [atHeight,decide_eq_true_eq]
  by_cases hhi : h₀=969
  · rw [hhi,Nat.sub_self,zero_mul,Nat.sub_zero]
    exact ha
  have hh : h₀≤968 := by omega
  have he (i : ℕ) := (credit_chord χ b i L₁ x y h₀ (by omega) hh).net hh J
  let f := grant χ b x y L₁ M B V J
  have hq : (969-h₀)*f 968 ≤ f h₀ + (968-h₀)*f 969 := by
    have hm := he M
    have hn := he 8
    unfold Chord at hm hn
    unfold f grant
    nlinarith only [Nat.mul_le_mul_left B hm,Nat.mul_le_mul_left V hn]
  change f 969 ≤ f 968+262144*Z₁ at hb
  change 262144*C ≤ f 969 at ha
  rw [Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  apply ha.trans
  change f 969 ≤ f h₀+_
  have hz := Nat.mul_le_mul_left (969-h₀) hb
  rw [show 969-h₀=968-h₀+1 by omega] at hz hq ⊢
  nlinarith only [hz,hq]

def refundTest (χ b x y L₁ M B V C J Z₁ : ℕ) :=
  if Z₁=0 then atHeight χ b x y L₁ M B V C J Z₁ 0
  else if endCheck χ b x y L₁ M B V C J Z₁=true then true
  else Tests.check (atHeight χ b x y L₁ M B V C J Z₁) 970

theorem refund_sound {x y : ℕ} (ht : refundTest χ b x y L₁ M B V C J Z₁=true)
    (hl : L ≤ J) (hs : h₀≤969) : Pays χ b u L h₀ L₁ x y M B V (C-(969-h₀)*Z₁) := by
  intro ι _ μ bal
  have hh := bal M
  have hh' := bal 8
  have hpay : atHeight χ b x y L₁ M B V C J Z₁ h₀=true := by
    rw [refundTest] at ht
    split at ht
    next h =>
      simp only [atHeight,h,mul_zero,tsub_zero,decide_eq_true_eq] at ht ⊢
      exact ht.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (credit_up χ b M L₁ x y h₀) _)) (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (credit_up χ b 8 L₁ x y h₀) _)))
    split at ht
    next he => exact endCheck_sound he hs
    exact Tests.checked ht (Nat.lt_succ_of_le hs)
  rw [atHeight,decide_eq_true_eq] at hpay
  exact hpay.trans (Nat.add_le_add
    (Nat.mul_le_mul_left B (show credit χ b M L₁ x y h₀-J ≤ ∑ i,(M-μ i) by omega))
    (Nat.mul_le_mul_left V (show credit χ b 8 L₁ x y h₀-J ≤ ∑ i,(8-μ i) by omega)))

end Aster71.Bevel
end
end
end TiltRates

section TiltMeter
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
variable {ξ χ : ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ trim₀ trim₁ X₀ : ℕ}

variable {M B C J V ξ χ Z₁ h₀ : ℕ}

def adjust (b u a w _z p _t₀ r₀ L₁ y t j : ℕ) :=
  min (min y (a-b-t))
    (min ((a+4*p-t-w)/3) ((a-b+4*(p-r₀)-(t-j)-(w-u))/3))

def adjustedTest (b u a w z p t₀ r₀ L₀ L₁ t j c : ℕ) :=
  let trim := adjust b u a w z p t₀ r₀ L₁ (a+w-L₀) t j
  let U := a+w-trim
  let v := a-b+(w-u)-(U-L₁)
  decide (L₀ ≤ U ∧ U-L₁≤a-b+(w-u) ∧ v≤trim) &&
    checksFit a w z p trim t && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v (t-j) &&
    rebateTest b u a w z p t₀ r₀ trim v t j c

theorem adjusted_sound (ht : adjustedTest b u a w z p t₀ r₀ L₀ L₁ m j c=true) :
    ∃ U,L₀≤U ∧ bill a w z p U m ≤
      c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j) := by
  unfold adjustedTest at ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨hu,hv,hy⟩,h₁⟩,h₂⟩,h⟩ := ht
  refine ⟨_,hu,?_⟩
  have hm := rebate_sound hy (fit_sound h₁) (fit_sound h₂) h
  rwa [Nat.sub_sub_self hv] at hm

def meterAt (b u a w z p t₀ r₀ L₀ L₁ t j c : ℕ) :=
  if z=w ∧ p=w ∧ t₀=u ∧ r₀=u then
    Flat.testOrder b u a w (a+w-L₀) L₁ t j c
  else adjustedTest b u a w z p t₀ r₀ L₀ L₁ t j c

theorem meterAt_sound (hb : b≤a) (hu : u≤w)
    (ht : meterAt b u a w z p t₀ r₀ L₀ L₁ m j c=true) (hl : L₀ < a+w) :
    ∃ U,L₀≤U ∧ bill a w z p U m ≤
      c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j) := by
  unfold meterAt at ht
  split at ht
  next hh =>
    obtain ⟨hz,hp,ht₀,hr₀⟩ := hh
    subst z p t₀ r₀
    simp only [Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨hz,hx,hy⟩,hc⟩ := ht
    let localY := Flat.localTrim b u a w (a+w-L₀) m
    have hY : localY ≤ a+w-L₀ := min_le_left ..
    have hZ : b+u≤L₁+localY := hz
    refine ⟨a+w-localY,by omega,?_⟩
    have hq := Flat.step_sound (Flat.plain_of hx) (Flat.plain_of hy) hc
    rw [show a+w-localY-L₁=a-b+(w-u)-(localY+L₁-(b+u)) by omega]
    exact hq
  exact adjusted_sound ht

def slideTest (b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁ : ℕ) :=
  refundTest χ b (L₀-L₁) (a-b+(w-u)) L₁ M B V C J Z₁ &&
  decide (5*ξ≤e ∧ b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  (if a+w≤L₀ then
     decide (a-b+(w-u)≤L₀-L₁) &&
     Tests.check (fun j => decide ((B*(M-j)+V*(8-j))≤δ+C) &&
       bulkTest b u a w z p t₀ r₀ (payAt m e ξ j) j (δ+C-(B*(M-j)+V*(8-j)))) (b+u+1)
   else
     Tests.check (fun j => decide ((B*(M-j)+V*(8-j))≤δ+C) &&
       meterAt b u a w z p t₀ r₀ L₀ L₁ (payAt m e ξ j) j (δ+C-(B*(M-j)+V*(8-j)))) (b+u+1))

theorem slide_sound {L : ℕ} (h : slideTest b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁=true)
    (hl : L ≤ J) (hheight : h₀≤969) : Sliding χ ξ b u a w z p L₀ t₀ r₀ L₁ m e (δ+(969-h₀)*Z₁) L h₀ := by
  unfold slideTest at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨he,hξ,ha,hw,hz,hp,hL⟩,ht⟩,h⟩ := h
  refine ⟨hξ,ha,hw,hz,hp,hL,hotTest_sound ht,M,B,V,C-(969-h₀)*Z₁,refund_sound he hl hheight,fun j hj => ?_⟩
  split at h
  next h₀ =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨L₀,le_rfl,?_⟩
    rw [bill_full h₀,bill_full h.1]
    have hv := Tests.checked h.2 (Nat.lt_succ_of_le hj)
    rw [Bool.and_eq_true,decide_eq_true_eq] at hv
    have hh := bulkTest_sound hv.2
    omega
  next =>
    have he := Tests.checked h (Nat.lt_succ_of_le hj)
    rw [Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨U,hu,hc⟩ := meterAt_sound ha hw he.2 (by omega)
    exact ⟨U,hu,by omega⟩

end Aster71.Bevel
end
end
end TiltMeter
end AgMerge_Slateord8_16

section AgMerge_Slateord8_15
set_option autoImplicit false

section TiltOffer
section
/-! The two rational limits used at each pole node allow linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {θ x y z x' y' z' R R' : ℚ}


def budget (b u : ℕ) := Tests.income b u - if 9≤b ∧ b≤14 ∧ u=6 then 160000000000000 else 0
def fuel (b u : ℕ) := budget b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 18

def cutTest (c m n t x y z r : ℕ) :=
  decide (969*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/969) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 969*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 969*k<y
  cap : y≤969*l
  gain : Cut (fuel b u) (969*(both b u a w l+drift b u l)) (drift b u l)
    (969*both b u a w l*47282) y (y-969*k) y (y/969)
  bend : Cut (fuel b u) (969*(both b u a w l+drift b u l)) (drift b u l)
    (969*both b u a w l*hazard u) y (y-969*k) e (y/969)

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
  have hY : blend θ (y/969) (y'/969)=blend θ y y'/969 := by unfold blend;ring
  have hD : blend θ (y-969*x) (y'-969*x') = blend θ y y'-969*blend θ x x' := by unfold blend;ring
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

end Aster71.Swell.Tilt
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (969*k<y ∧ y≤969*l) &&
    cutTest (fuel b u) (969*(m+n)) n (969*m*47282) y (y-969*k) y y &&
    cutTest (fuel b u) (969*(m+n)) n (969*m*hazard u) y (y-969*k) e y

theorem node_sound (he : 0<e) (h : nodeTest b u a w l e k j=true) :
    Offer b u a w l e k j := by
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
    (hc : Cut c (969*(m+n)) n (969*m*47282) y (y-969*k) y (y/969))
    (hd : Cut c (969*(m+n)) n (969*m*t) y (y-969*k) e (y/969)) :
    Slash c m n k (969/max 47282 ((t:ℚ)*y/e)) (y/969) := by
  unfold Cut at hc hd
  have hpay : (((969*(m+n):ℕ):ℚ))/(y*(y/969))=((m:ℚ)+n)/((y/969)*(y/969)) := by
    push_cast
    ring
  rw [hpay] at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/969-k=(y-969*k)/969 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-969*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-969*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47282≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 969=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47282 ((hazard u:ℚ)*y/e)
  have hk : 47282≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,969/κ,y/969,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Aster71.Swell.Tilt
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Tests
variable {μ τ : ℚ}

theorem Slash.toll (hp : core b u) (hl : l<18000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+18) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*τ*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hx : 0≤x := by unfold x;positivity
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤18000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
    (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
      1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
    <;> ring
  rw [he,mul_div_assoc]
  change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def Suitable (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y

end Aster71.Swell.Tilt
end
end

noncomputable section
namespace Aster71.Swell.Tilt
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

end Aster71.Swell.Tilt
end
end TiltOffer

section TiltTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- Split the discrete collision charge into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  ((m:ℚ)+n)/(r*r)+n/r+(20*969*t/((38*y+78*969*x)*z)+(969/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Turn c m n t x y z R) (h₁ : Turn c m n t x' y' z' R') :
    Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hT : blend θ (38*y+78*969*x) (38*y'+78*969*x') =
      38*blend θ y y'+78*969*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<38*y+78*969*x by positivity)
    (show 0<38*y'+78*969*x' by positivity) hz hz' (show (0:ℚ)≤20*969*t by positivity)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(969/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 969*i<j)
    (h : cutTest c (969*(m+n)) n (39*969*t*j) j (j-969*i) ((38*j+40*969*i)*e) j=true) :
    Turn c m n t i (j-969*i) e (j/969) := by
  have hs := cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
    (show 0<(38*j+40*969*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (969:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  rw [show ((969:ℚ)*(m+n))/(j*(j/969))=((m:ℚ)+n)/((j/969)*(j/969)) by ring] at hs
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  rw [show (38:ℚ)*(j-969*i)+78*969*i=38*j+40*969*i by ring]
  field_simp
  <;> ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 969*k<y
  cap : y≤969*l
  gain : Cut (fuel b u) (969*(both b u a w l+drift b u l)) (drift b u l)
    (39*969*both b u a w l*47282) y (y-969*k) (38*y+40*969*k) (y/969)
  bend : Turn (fuel b u) (both b u a w l) (drift b u l)
    (both b u a w l*hazard u) k (y-969*k) e (y/969)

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
  have hY : blend θ (y/969) (y'/969)=blend θ y y'/969 := by unfold blend;ring
  have hD : blend θ (y-969*x) (y'-969*x') = blend θ y y'-969*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (38*y+40*969*x) (38*y'+40*969*x')=
        38*blend θ y y'+40*969*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<38*y+40*969*x by positivity) (show 0<38*y'+40*969*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (0<k ∧ 969*k<y ∧ y≤969*l) &&
    cutTest (fuel b u) (969*(m+n)) n (39*969*m*47282) y (y-969*k) (38*y+40*969*k) y &&
    cutTest (fuel b u) (969*(m+n)) n (39*969*(m*hazard u)*y) y (y-969*k) ((38*y+40*969*k)*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
    (show 0<38*j+40*969*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_sub ha.le] at hx
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.shiftWidth μ τ k*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 969*k<y) (he : 0<e)
    (hc : Cut c (969*(m+n)) n (39*969*m*47282) y (y-969*k) (38*y+40*969*k) (y/969))
    (hd : Turn c m n (m*t) (k:ℚ) (y-969*k) e (y/969)) :
    SlashF c m n k (969/max 47282 ((t:ℚ)*y/e)) (y/969) := by
  unfold Cut at hc
  have hpay : (((969*(m+n):ℕ):ℚ))/(y*(y/969))=((m:ℚ)+n)/((y/969)*(y/969)) := by
    push_cast
    ring
  rw [hpay] at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/969-k=(y-969*k)/969 := by ring
  have hsmall : (969:ℚ)/max 47282 ((t:ℚ)*y/e) ≤ 1/48 := by
    have hm : (47282:ℚ) ≤ max 47282 ((t:ℚ)*y/e) := le_max_left ..
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
    linarith only [hm]
  rw [show (38:ℚ)*(y-969*k)+78*969*k=38*y+40*969*k by ring] at hd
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

theorem OfferF.slope (he : 0<e) (h : OfferF b u a w l e k y) :
    ∃ κ μ τ : ℚ,47282≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 969=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47282 ((hazard u:ℚ)*y/e)
  have hk : 47282≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,969/κ,y/969,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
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
    (hh : SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.sharpened l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+18) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*Gauge.shiftWidth μ τ k*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hx : 0≤x := by unfold x;positivity
  have hD : 0<D := mul_pos (mul_pos hμ
    (Gauge.shiftWidth_pos μ hτ (by exact_mod_cast hk₀ : (0:ℚ)<k))) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤18000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
    (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
      1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
    <;> ring
  rw [he,mul_div_assoc]
  change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def SuitableF (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ OfferF b u a w l e k y


end Aster71.Swell.Tilt
end

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Tilt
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

end Aster71.Swell.Tilt
end
end TiltTurn

section TiltCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}


def cutTestB (c m n t x y z r : ℕ) : Bool :=
  Nat.ble (969 * (m + n * x) * (y * z) + t * (x * r) + 1) (c * (x * r) * (y * z))

theorem cutTestB_eq (c m n t x y z r : ℕ) :
    cutTestB c m n t x y z r = cutTest c m n t x y z r := by
  unfold cutTestB cutTest
  cases hq : Nat.ble (969 * (m + n * x) * (y * z) + t * (x * r) + 1) (c * (x * r) * (y * z))
  · symm; rw [decide_eq_false_iff_not]; intro hlt
    have := Nat.ble_eq.mpr hlt; rw [hq] at this; exact Bool.false_ne_true this
  · symm; rw [decide_eq_true_eq]; exact Nat.ble_eq.mp hq

def nodeTestPre (c m n cap t1 t2 e k y : ℕ) : Bool :=
  let m₀ := 969 * (m + n)
  let d := y - 969 * k
  Nat.ble (969 * k + 1) y && Nat.ble y cap &&
  cutTestB c m₀ n t1 y d y y &&
  cutTestB c m₀ n t2 y d e y

def nodeTestFPre (c m n cap t1 hm1 e k y : ℕ) : Bool :=
  let m₀ := 969 * (m + n)
  let d := y - 969 * k
  Nat.ble 1 k && Nat.ble (969 * k + 1) y && Nat.ble y cap &&
  cutTestB c m₀ n (39 * t1) y d (38*y + 40*969*k) y &&
  cutTestB c m₀ n (39*969*hm1*y) y d ((38*y + 40*969*k)*e) y

theorem nodeTestPre_eq (b u a w l e k y : ℕ) :
    let m := both b u a w l
    nodeTestPre (fuel b u) m (drift b u l) (969 * l) (969 * m * 47282) (969 * m * hazard u) e k y =
    nodeTest b u a w l e k y := by
  have heq : (Nat.ble (969 * k + 1) y && Nat.ble y (969 * l)) = decide (969 * k < y ∧ y ≤ 969 * l) := by
    by_cases h1 : 969 * k < y <;> by_cases h2 : y ≤ 969 * l
    · rw [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2, decide_eq_true_eq.mpr ⟨h1, h2⟩]; rfl
    · have hb2 : Nat.ble y (969 * l) = false := by cases hq : Nat.ble y (969 * l); rfl; exact absurd (Nat.ble_eq.mp hq) h2
      rw [Nat.ble_eq.mpr h1, hb2, decide_eq_false_iff_not.mpr (fun h => h2 h.2)]; rfl
    · have hb1 : Nat.ble (969 * k + 1) y = false := by cases hq : Nat.ble (969 * k + 1) y; rfl; exact absurd (Nat.ble_eq.mp hq) h1
      rw [hb1, decide_eq_false_iff_not.mpr (fun h => h1 h.1)]; rfl
    · have hb1 : Nat.ble (969 * k + 1) y = false := by cases hq : Nat.ble (969 * k + 1) y; rfl; exact absurd (Nat.ble_eq.mp hq) h1
      rw [hb1, decide_eq_false_iff_not.mpr (fun h => h1 h.1)]; rfl
  dsimp only [nodeTestPre, nodeTest]
  rw [heq, cutTestB_eq, cutTestB_eq]

theorem nodeTestFPre_eq (b u a w l e k y : ℕ) :
    let m := both b u a w l
    nodeTestFPre (fuel b u) m (drift b u l) (969 * l) (969 * m * 47282) (m * hazard u) e k y =
    nodeTestF b u a w l e k y := by
  have heq : (Nat.ble 1 k && Nat.ble (969 * k + 1) y && Nat.ble y (969 * l)) =
      decide (0 < k ∧ 969 * k < y ∧ y ≤ 969 * l) := by
    by_cases h0 : 0 < k <;> by_cases h1 : 969 * k < y <;> by_cases h2 : y ≤ 969 * l
    · rw [Nat.ble_eq.mpr h0, Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2, decide_eq_true_eq.mpr ⟨h0, h1, h2⟩]; rfl
    · have hb2 : Nat.ble y (969 * l) = false := by cases hq : Nat.ble y (969 * l); rfl; exact absurd (Nat.ble_eq.mp hq) h2
      rw [Nat.ble_eq.mpr h0, Nat.ble_eq.mpr h1, hb2, decide_eq_false_iff_not.mpr (fun h => h2 h.2.2)]; rfl
    · have hb1 : Nat.ble (969 * k + 1) y = false := by cases hq : Nat.ble (969 * k + 1) y; rfl; exact absurd (Nat.ble_eq.mp hq) h1
      rw [Nat.ble_eq.mpr h0, hb1, decide_eq_false_iff_not.mpr (fun h => h1 h.2.1)]; rfl
    · have hb1 : Nat.ble (969 * k + 1) y = false := by cases hq : Nat.ble (969 * k + 1) y; rfl; exact absurd (Nat.ble_eq.mp hq) h1
      rw [Nat.ble_eq.mpr h0, hb1, decide_eq_false_iff_not.mpr (fun h => h1 h.2.1)]; rfl
    · have hb0 : Nat.ble 1 k = false := by cases hq : Nat.ble 1 k; rfl; exact absurd (Nat.ble_eq.mp hq) h0
      rw [hb0, decide_eq_false_iff_not.mpr (fun h => h0 h.1)]; rfl
    · have hb0 : Nat.ble 1 k = false := by cases hq : Nat.ble 1 k; rfl; exact absurd (Nat.ble_eq.mp hq) h0
      rw [hb0, decide_eq_false_iff_not.mpr (fun h => h0 h.1)]; rfl
    · have hb0 : Nat.ble 1 k = false := by cases hq : Nat.ble 1 k; rfl; exact absurd (Nat.ble_eq.mp hq) h0
      rw [hb0, decide_eq_false_iff_not.mpr (fun h => h0 h.1)]; rfl
    · have hb0 : Nat.ble 1 k = false := by cases hq : Nat.ble 1 k; rfl; exact absurd (Nat.ble_eq.mp hq) h0
      rw [hb0, decide_eq_false_iff_not.mpr (fun h => h0 h.1)]; rfl
  dsimp only [nodeTestFPre, nodeTestF]
  rw [heq, cutTestB_eq, cutTestB_eq] <;> simp only [Nat.mul_assoc]

def pairTest (b u a w l e i x j y : ℕ) :=
  (nodeTest b u a w l e i x && nodeTest b u a w l e j y) ||
  (nodeTestF b u a w l e i x && nodeTestF b u a w l e j y)

def chainMixLoop (c m n cap t1 t2 hm1 e lim : ℕ) : Bool → Bool → ℕ → ℕ → List Node → Bool
  | ok0, okF0, i, _, [] => Nat.ble lim i && (ok0 || okF0)
  | ok0, okF0, i, x, ⟨j, y⟩ :: xs =>
    let ok1 := nodeTestPre c m n cap t1 t2 e j y
    let okF1 := nodeTestFPre c m n cap t1 hm1 e j y
    Nat.ble (i + 1) j && Nat.ble x y &&
    ((ok0 && ok1) || (okF0 && okF1)) &&
    chainMixLoop c m n cap t1 t2 hm1 e lim ok1 okF1 j y xs

def chainMix (b u a w l e i x : ℕ) (xs : List Node) : Bool :=
  let c := fuel b u
  let m := both b u a w l
  let n := drift b u l
  let cap := 969 * l
  let hm1 := m * hazard u
  let t1 := 969 * m * 47282
  let t2 := 969 * hm1
  let lim := u * w / (6 * radius u)
  let ok0 := nodeTestPre c m n cap t1 t2 e i x
  let okF0 := nodeTestFPre c m n cap t1 hm1 e i x
  chainMixLoop c m n cap t1 t2 hm1 e lim ok0 okF0 i x xs

theorem march_mix (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : chainMix b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a w l e s z ∨ OfferF b u a w l e s z) := by
  unfold chainMix at h
  dsimp only at h
  suffices ∀ (xs : List Node) (i x : ℕ) (ok0 okF0 : Bool),
      (ok0 = true → Offer b u a w l e i x) →
      (okF0 = true → OfferF b u a w l e i x) →
      chainMixLoop (fuel b u) (both b u a w l) (drift b u l) (969 * l)
        (969 * both b u a w l * 47282) (969 * (both b u a w l * hazard u))
        (both b u a w l * hazard u)
        e (u * w / (6 * radius u)) ok0 okF0 i x xs = true →
      ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
        (Offer b u a w l e s z ∨ OfferF b u a w l e s z) from
    this xs i x _ _
      (fun ho => node_sound he ((nodeTestPre_eq b u a w l e i x).symm.trans (by simpa [Nat.mul_assoc] using ho)))
      (fun ho => node_soundF he ((nodeTestFPre_eq b u a w l e i x).symm.trans ho)) h
  intro xs
  induction xs with
  | nil =>
    intro i x ok0 okF0 h0 hF0 hlp
    rw [chainMixLoop, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hlp
    refine ⟨i, x, hk.trans hlp.1, by rw [march]; linarith, hlp.2.imp h0 hF0⟩
  | cons p xs ih =>
    rcases p with ⟨j, y⟩
    intro i x ok0 okF0 h0 hF0 hlp
    unfold chainMixLoop at hlp
    dsimp only at hlp
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hlp
    obtain ⟨⟨⟨hi, hx⟩, hpair⟩, hrest⟩ := hlp
    have h1 : nodeTestPre (fuel b u) (both b u a w l) (drift b u l) (969 * l)
        (969 * both b u a w l * 47282) (969 * (both b u a w l * hazard u)) e j y = true →
        Offer b u a w l e j y :=
      fun ho => node_sound he ((nodeTestPre_eq b u a w l e j y).symm.trans (by simpa [Nat.mul_assoc] using ho))
    have hF1 : nodeTestFPre (fuel b u) (both b u a w l) (drift b u l) (969 * l)
        (969 * both b u a w l * 47282) (both b u a w l * hazard u) e j y = true →
        OfferF b u a w l e j y :=
      fun ho => node_soundF he ((nodeTestFPre_eq b u a w l e j y).symm.trans ho)
    rw [march]
    split
    next hkj =>
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨s, z, hks, hz, ho⟩ := Offer.segment he hi hx hkj (h0 ha) (h1 hb)
        exact ⟨s, z, hks, hz, Or.inl ho⟩
      · obtain ⟨s, z, hks, hz, ho⟩ := OfferF.segment he hi hx hkj (hF0 ha) (hF1 hb)
        exact ⟨s, z, hks, hz, Or.inr ho⟩
    exact ih j y _ _ h1 hF1 hrest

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
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && chainMix b u a w l e i x xs

end Aster71.Swell.Tilt
end


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤fuel b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<18000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix b u a w l e i x xs=true) :
    Basics b u a w l e ∧ chainMix b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

structure CardD (b u a w z p r l e c : ℕ) : Prop extends Basics b u a w l e where
  rule : r=2 ∨ r=3
  supply : OrderedD b a w z p r → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e u t (f t)

theorem cardD (h : pageMix b 6 a w l e i x xs=true)
    (hf₁ : fitD a w z p=true) (hf₂ : fitD (a-b) (w-6) (z-2) (p-r)=true)
    (hr : r=2 ∨ r=3) (hs : (planD b a w z p r cuts).full w 0 i x xs=some c) :
    CardD b 6 a w z p r l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  exact ⟨ha,hr,fun ho => ⟨bdr 6 6 i x xs,bankD (fitD_sound hf₁) hr (fitD_sound hf₂) hs ho,
    fun t ht => bdr_mix ha.positive le_rfl ht hc⟩⟩

end Aster71.Swell.Tilt
end
end TiltCard
end AgMerge_Slateord8_15

section AgMerge_Slateord8_14
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Bevel.Spot
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {K₀ : Type} [Field K₀] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form K₀} {x y : Shape} {α β : K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}

open Banner
variable {k i' h' k' : ℕ}
theorem tilt_down (ha : allowed 131071 j m e) (hl : L≤j) (hh : h≤969) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178353-(131071+h)≤j+178353-131071 by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem tilt_line (hh : h≤969) (hline : OnLine p q 0 h 969) (hi : i=131071*b ∨ 132040*b≤ i) :
    OnLine p q i (max i ((131071+h)*b)) (max i (132040*b)) := by
  rcases hi with hi|hi
  · rw [hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (by decide : 131071≤132040))]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤132040 by omega)).trans hi
    rw [max_eq_left hx,max_eq_left hi]
    exact OnLine.fixed ..

variable {R δ₀ δ₁ : ℕ}

theorem moving (hp : 0<p+q)
    (hj : OnLine p q i j k) (hh : OnLine p q i' h' k')
    (hm : OnLine p q δ₀ δ δ₁)
    (hi : allowed (131071+i') i m e) (hd : allowed (131071+h') j m e)
    (hk : allowed (131071+k') k m e)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₀ c i i') (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₁ c k k') :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hr := ((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
    (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
    (hm.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (Bevel.poles a w z q₀ L₀))
  have hs := (((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
    (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
    (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
  exact hr.below.strict hs hp h₀ h₁

theorem changing (hs : allowed 131071 j m e)
    (hi : i=131071*b ∨ 132040*b≤ i) (hj : max i (132040*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+969*R) c i 0) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132040*b)) 969)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+969*R) c j 0) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 969)
    (hh : h≤969) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(969-h)*R) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hx₀ : OnLine p q (δ+969*R) (δ+(969-h)*R) δ := by
    have hw := ((OnLine.fixed p q 969).sub hq (by decide) hh le_rfl).right R
    simpa only [Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
  have hh₀ := (max_le hl hd)
  have hx := tilt_down hs (hh₀.trans hr) hh
  have hy := tilt_down hs le_rfl hh
  have hA := moving hp (tilt_line hh hq hi) hq hx₀
    (tilt_down hs (hl.trans hr) (by decide)) hx
    (tilt_down hs hj le_rfl) h₀ h₁
  have hB := moving hp (OnLine.fixed p q j) hq hx₀
    (tilt_down hs le_rfl (by decide)) hy
    (tilt_down hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact moving hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (tilt_down hs hr hh) hy hA hB

end Aster71.Bevel.Tilt
end
end
end AgMerge_Slateord8_14

set_option autoImplicit false

section TiltCoverage
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {χ : ℕ}
variable {L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀ : ℕ}

open Banner
variable {g g₀ g₁ : ℕ}

structure Ticket where
  depth : ℕ
  scale : ℕ
  top : ℕ
  charge : ℕ
  trim : ℕ
  slope : ℕ
  weight : ℕ
  refund : ℕ
  bonus : ℕ
  rate : ℕ
  cost : ℕ

def Ticket.check (b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i : ℕ) (x : Ticket) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g₁
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁ ∧ (g₀=g₁ ∨ a-b+(w-u)≤L₀-L₁)) &&
  ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
  decide (d+5*x.rate≤e ∧ (x.rate=0 ∨ (9≤b ∧ b≤14 ∧ (χ=10 ∨ χ=20))) ∧ (i=131071*b ∨ 132040*b≤ i) ∧ max i (132040*b)≤j ∧
    e*(j+178353-131071)+j+131071*(a-b)≤m*178353) &&
    Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+969*x.cost) c i 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132040*b)) 969 &&
    Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+969*x.cost) c j 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 969 &&
    slideTest b u a w z q₀ L₀ t₀ r₀ L₁ m e δ x.slope x.weight x.refund j x.bonus x.rate χ x.cost


def FundsB (b u a w z q₀ t₀ r₀ l d c χ g L h : ℕ) :=
  ∃ L₀ L₁ m e δ ξ,b+g≤L₁ ∧ (b+g=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d+5*ξ≤e ∧ (ξ=0 ∨ (9≤b ∧ b≤14 ∧ (χ=10 ∨ χ=20))) ∧
    allowed (131071+h) L m e ∧ Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c

theorem Ticket.sound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.check b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i=true)
    (hh : h≤969) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsB b u a w z q₀ t₀ r₀ l d c χ g L h := by
  rcases x with ⟨m,e,j,δ,Y₀,M,V,C,B,R,Z₁⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hopt,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178353-(131071+h)≤j+178353-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-Y₀,b+g₁,m,e,δ+(969-h)*Z₁,R,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,hopt,tilt_down ha hr hh,
    slide_sound hm hr hh,hL,hL₀,hL₁,hw,
    by exact (changing (δ:=δ) (R:=Z₁) ha hi hj (Spot.corner_soundB hM hN hF hG h₀)
      (Spot.corner_soundB hM hN hF hG h₁) (Spot.corner_soundB hM hN hF hG h₂)
      (Spot.corner_soundB hM hN hF hG h₃) hh hl hr hd)⟩

end Aster71.Bevel.Tilt
end
end


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {χ : ℕ}
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}

variable {g₀ g₁ g₂ i' : ℕ}

def Coverage (b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁ : ℕ) :=
  ∀ h L g,h≤969 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    FundsB b u a w z q₀ t₀ r₀ l d c χ g L h

private theorem tilt_add (m n : ℕ) : Nat.add m n = m + n := rfl
private theorem tilt_sub (m n : ℕ) : Nat.sub m n = m - n := rfl
private theorem tilt_mul (m n : ℕ) : Nat.mul m n = m * n := rfl

private def tiltChecksFit (a w z p Y₀ m : ℕ) : Bool :=
  Nat.ble (Nat.mul 2 w) a &&
  Nat.ble (Nat.mul 2 Y₀) w &&
  Nat.ble Y₀ (Nat.mul 2 z) &&
  Nat.ble Y₀ p &&
  Nat.ble (Nat.add m Y₀) a &&
  Nat.ble (Nat.add (Nat.add m w) (Nat.mul 3 Y₀)) (Nat.add a (Nat.mul 4 p)) &&
  Nat.ble (Nat.add (Nat.add m w) Y₀) (Nat.add a (Nat.mul 2 (Nat.add z p)))

private theorem tiltChecksFit_eq (a w z p Y₀ m : ℕ) :
    tiltChecksFit a w z p Y₀ m = checksFit a w z p Y₀ m := by
  unfold tiltChecksFit checksFit
  cases hq :
    Nat.ble (Nat.mul 2 w) a &&
    Nat.ble (Nat.mul 2 Y₀) w &&
    Nat.ble Y₀ (Nat.mul 2 z) &&
    Nat.ble Y₀ p &&
    Nat.ble (Nat.add m Y₀) a &&
    Nat.ble (Nat.add (Nat.add m w) (Nat.mul 3 Y₀)) (Nat.add a (Nat.mul 4 p)) &&
    Nat.ble (Nat.add (Nat.add m w) Y₀) (Nat.add a (Nat.mul 2 (Nat.add z p)))
  · symm; rw [decide_eq_false_iff_not]
    intro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have ht :
        (Nat.ble (Nat.mul 2 w) a &&
         Nat.ble (Nat.mul 2 Y₀) w &&
         Nat.ble Y₀ (Nat.mul 2 z) &&
         Nat.ble Y₀ p &&
         Nat.ble (Nat.add m Y₀) a &&
         Nat.ble (Nat.add (Nat.add m w) (Nat.mul 3 Y₀)) (Nat.add a (Nat.mul 4 p)) &&
         Nat.ble (Nat.add (Nat.add m w) Y₀) (Nat.add a (Nat.mul 2 (Nat.add z p)))) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq, tilt_add, tilt_mul]
      exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    rw [hq] at ht; exact Bool.false_ne_true ht
  · symm; rw [decide_eq_true_eq]
    simp only [Bool.and_eq_true, Nat.ble_eq, tilt_add, tilt_mul] at hq
    exact ⟨hq.1.1.1.1.1.1, hq.1.1.1.1.1.2, hq.1.1.1.1.2, hq.1.1.1.2, hq.1.1.2, hq.1.2, hq.2⟩

private structure TiltTrimCache where
  trim : ℕ
  L₀ : ℕ
  L' : ℕ
  aw' : ℕ
  yA : ℕ
  vcA : ℕ
  vdA : ℕ
  vhA : ℕ
  vpA : ℕ
  vcB : ℕ
  vdB : ℕ
  vhB : ℕ
  vpB : ℕ
  fullFlag : Bool
  ok : Bool

private def makeTiltTrimCache (pb : PackBase) (b a w z q₀ χ g₀ g₁ trim : ℕ) : TiltTrimCache :=
  let aw := Nat.add a w
  let L₀ := Nat.sub aw trim
  let L₁ := pb.L₁
  let L' := Nat.sub L₀ L₁
  let aw' := Nat.add pb.a' pb.w'
  let yA := Nat.sub aw L₀
  let yB := Nat.sub aw' L'
  let fullFlag := Nat.ble aw L₀
  let okFit :=
    Nat.ble a L₀ && Nat.ble pb.a' L' && Nat.ble L₁ L₀ &&
    (Nat.beq g₀ g₁ || Nat.ble aw' L') &&
    tiltChecksFit a w z q₀ yA 0 && tiltChecksFit pb.a' pb.w' pb.z' pb.q' yB 0 &&
    (match fullFlag with
     | true => Nat.ble aw' L'
     | false => true)
  match fastRows4 a w yA, fastRows4 pb.a' pb.w' yB with
  | (rAc, rAd, rAh, rAp), (rBc, rBd, rBh, rBp) =>
    ⟨trim, L₀, L', aw', yA,
     Nat.sub pb.bcA rAc, Nat.sub pb.bdA rAd, Nat.sub pb.bhA rAh, Nat.sub pb.bpA rAp,
     Nat.sub pb.bcB rBc, Nat.sub pb.bdB rBd, Nat.sub pb.bhB rBh, Nat.sub pb.bpB rBp,
     fullFlag, okFit⟩

private theorem makeTiltTrimCache_trim (pb : PackBase) (b a w z q₀ χ g₀ g₁ t : ℕ) :
    (makeTiltTrimCache pb b a w z q₀ χ g₀ g₁ t).trim = t := by
  unfold makeTiltTrimCache; dsimp only

private def tiltCornerFast (tc : TiltTrimCache) (l m e δ c L h : ℕ) : Bool :=
  let n := limitAt (Nat.add 131071 h) L m e
  let l1 := Nat.add l 1
  Nat.ble
    (Nat.add (Nat.add (Nat.mul l1 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul n tc.vcB) (Nat.mul 131071 tc.vdA)) (Nat.mul h tc.vhA)) (Nat.mul 262144 δ)) c)) (Nat.mul h tc.vpA)) 1)
    (Nat.add (Nat.mul l1 (Nat.add (Nat.add (Nat.add (Nat.mul n tc.vcA) (Nat.mul L tc.vcB)) (Nat.mul 131071 tc.vdB)) (Nat.mul h tc.vhB))) (Nat.mul h tc.vpB))

private theorem tiltCornerFast_eq (b u a w z q₀ t₀ r₀ l χ g₀ g₁ trim m e δ c L h : ℕ) :
    let pb := makePackBase b u a w z q₀ t₀ r₀ l g₁
    let tc := makeTiltTrimCache pb b a w z q₀ χ g₀ g₁ trim
    tiltCornerFast tc l m e δ c L h = Spot.cornerB b u a w z q₀ (a + w - trim) t₀ r₀ (b + g₁) l m e δ c L h := by
  dsimp only [makePackBase, makeTiltTrimCache, tiltCornerFast, Spot.cornerB]
  simp only [tilt_add, tilt_sub, tilt_mul]
  rw [fastRows4_eq, fastRows4_eq]
  dsimp only
  simp only [valueCount, valueDegree, valueDepth, valuePoles]
  cases hq : Nat.ble
      ((l + 1) * (limitAt (131071 + h) L m e * (baseCount (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 1 0 0 0) + 131071 * (baseDegree a w z q₀ - fastRows a w (a + w - (a + w - trim)) 0 1 0 0) + h * (baseDepth a w z q₀ - fastRows a w (a + w - (a + w - trim)) 0 0 1 0) + 262144 * δ + c) + h * (basePoles a w z q₀ - fastRows a w (a + w - (a + w - trim)) 0 0 0 1) + 1)
      ((l + 1) * (limitAt (131071 + h) L m e * (baseCount a w z q₀ - fastRows a w (a + w - (a + w - trim)) 1 0 0 0) + L * (baseCount (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 1 0 0 0) + 131071 * (baseDegree (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 0 1 0 0) + h * (baseDepth (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 0 0 1 0)) + h * (basePoles (a - b) (w - u) (z - t₀) (q₀ - r₀) - fastRows (a - b) (w - u) (a - b + (w - u) - (a + w - trim - (b + g₁))) 0 0 0 1))
  · symm; rw [decide_eq_false_iff_not]; intro hlt
    have := Nat.ble_eq.mpr hlt; rw [hq] at this; exact Bool.false_ne_true this
  · symm; rw [decide_eq_true_eq]; exact Nat.ble_eq.mp hq

private def adjustedFast (pb : PackBase) (tc : TiltTrimCache) (b u a w z q₀ t₀ r₀ t j c : ℕ) : Bool :=
  let trim := adjust b u a w z q₀ t₀ r₀ pb.L₁ tc.yA t j
  let U := Nat.sub (Nat.add a w) trim
  let UL := Nat.sub U pb.L₁
  let v := Nat.sub tc.aw' UL
  Nat.ble tc.L₀ U && Nat.ble UL tc.aw' && Nat.ble v trim &&
    tiltChecksFit a w z q₀ trim t && tiltChecksFit pb.a' pb.w' pb.z' pb.q' v (Nat.sub t j) &&
    rebateFast pb.bulkP b u a w z q₀ t₀ r₀ trim v t j c

private theorem adjustedFast_sound {b u a w z q₀ t₀ r₀ l χ g₀ g₁ trim0 t j c : ℕ}
    (hbulkS : (makeBulkPre b u a w z q₀ t₀ r₀).staticOK = true)
    (he : adjustedFast (makePackBase b u a w z q₀ t₀ r₀ l g₁)
            (makeTiltTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) b a w z q₀ χ g₀ g₁ trim0)
            b u a w z q₀ t₀ r₀ t j c = true) :
    adjustedTest b u a w z q₀ t₀ r₀ (a + w - trim0) (b + g₁) t j c = true := by
  unfold adjustedFast makeTiltTrimCache makePackBase at he
  dsimp only at he
  simp only [Bool.and_eq_true, Nat.ble_eq, tilt_add, tilt_sub, tilt_mul] at he
  rw [tiltChecksFit_eq, tiltChecksFit_eq] at he
  unfold adjustedTest
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨he.1.1.1.1.1, he.1.1.1.1.2, he.1.1.1.2⟩, he.1.1.2⟩, he.1.2⟩, rebateFast_sound hbulkS he.2⟩

private def checkTiltTicketFast (pb : PackBase) (tc : TiltTrimCache) (b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i : ℕ) (x : Ticket) : Bool :=
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  let M := x.slope
  let B := x.weight
  let C := x.refund
  let V := x.bonus
  let ξ := x.rate
  let Z₁ := x.cost
  let δ0 := Nat.add δ (Nat.mul 969 Z₁)
  let δC := Nat.add δ C
  let i' := max i (Nat.mul 132040 b)
  tc.ok &&
  Nat.ble (Nat.add d (Nat.mul 5 ξ)) e &&
  (Nat.beq ξ 0 || (Nat.ble 9 b && Nat.ble b 14 && (Nat.beq χ 10 || Nat.beq χ 20))) &&
  (Nat.beq i (Nat.mul 131071 b) || Nat.ble (Nat.mul 132040 b) i) && Nat.ble i' j &&
  Nat.ble (Nat.add (Nat.add (Nat.mul e (Nat.sub (Nat.add j 178353) 131071)) j) (Nat.mul 131071 pb.a')) (Nat.mul m 178353) &&
  tiltCornerFast tc l m e δ0 c i 0 && tiltCornerFast tc l m e δ c i' 969 &&
  tiltCornerFast tc l m e δ0 c j 0 && tiltCornerFast tc l m e δ c j 969 &&
  refundTest χ b tc.L' tc.aw' pb.L₁ M B V C j Z₁ &&
  Nat.ble (Nat.mul 5 ξ) e &&
  pb.hotP.eval pb.a' pb.w' m &&
  (match tc.fullFlag with
   | true =>
     allJ (fun k =>
       let pen := Nat.add (Nat.mul B (Nat.sub M k)) (Nat.mul V (Nat.sub 8 k))
       Nat.ble pen δC && pb.bulkP.eval b u a w z q₀ t₀ r₀ (payAt m e ξ k) k (Nat.sub δC pen)) (Nat.add (Nat.add b u) 1)
   | false =>
     allJ (fun k =>
       let pen := Nat.add (Nat.mul B (Nat.sub M k)) (Nat.mul V (Nat.sub 8 k))
       Nat.ble pen δC && meterAt b u a w z q₀ t₀ r₀ tc.L₀ pb.L₁ (payAt m e ξ k) k (Nat.sub δC pen)) (Nat.add (Nat.add b u) 1))

private theorem checkTiltTicketFast_sound {b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i : ℕ} {x : Ticket}
    (hpb : (makePackBase b u a w z q₀ t₀ r₀ l g₁).ok = true)
    (hx : checkTiltTicketFast (makePackBase b u a w z q₀ t₀ r₀ l g₁)
            (makeTiltTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) b a w z q₀ χ g₀ g₁ x.trim)
            b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i x = true) :
    x.check b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i = true := by
  unfold makePackBase at hpb
  dsimp only at hpb
  simp only [Bool.and_eq_true, Nat.ble_eq] at hpb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hal, hba⟩, huw⟩, htz⟩, hrq⟩, hmtA⟩, hmtB⟩, hhotS⟩, hbulkS⟩ := hpb
  unfold checkTiltTicketFast at hx
  dsimp only at hx
  rw [tiltCornerFast_eq, tiltCornerFast_eq, tiltCornerFast_eq, tiltCornerFast_eq] at hx
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, tilt_add, tilt_sub, tilt_mul] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htc, hde⟩, hopt⟩, hi⟩, hij⟩, hlim⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, href⟩, h5ξ⟩, hhotE⟩, hmet⟩ := hx
  unfold makeTiltTrimCache makePackBase at htc href
  dsimp only at htc href
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, tilt_add, tilt_sub, tilt_mul] at htc href
  rw [tiltChecksFit_eq, tiltChecksFit_eq] at htc
  obtain ⟨⟨⟨⟨⟨⟨haL0, ha'L'⟩, hL1L0⟩, hg⟩, hfitA0⟩, hfitB0⟩, hflagOK⟩ := htc
  unfold Ticket.check ready slideTest
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hal, haL0, ha'L', hg⟩, ⟨hmtA, hfitA0⟩⟩, ⟨hmtB, hfitB0⟩⟩,
    ⟨hde, hopt.imp_right (fun ⟨⟨h9, h14⟩, hχ⟩ => ⟨h9, h14, hχ⟩), hi, hij, hlim⟩⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, ?_⟩
  refine ⟨⟨⟨href, ⟨h5ξ, hba, huw, htz, hrq, hL1L0⟩⟩, HotPre.sound hhotS hhotE⟩, ?_⟩
  by_cases hfull : a + w ≤ a + w - x.trim
  · have hff : (makeTiltTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) b a w z q₀ χ g₀ g₁ x.trim).fullFlag = true := by
      unfold makeTiltTrimCache; exact Nat.ble_eq.mpr hfull
    rw [if_pos hfull, Bool.and_eq_true, decide_eq_true_eq]
    rw [Nat.ble_eq.mpr hfull] at hflagOK
    rw [hff] at hmet
    dsimp only [makePackBase] at hmet
    refine ⟨Nat.ble_eq.mp hflagOK, allJ_to_tests (fun k _ hk => ?_) hmet⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, tilt_add, tilt_sub, tilt_mul] at hk ⊢
    exact ⟨hk.1, BulkPre.sound hbulkS hk.2⟩
  · have hnb : Nat.ble (a + w) (a + w - x.trim) = false := by
      cases hq : Nat.ble (a + w) (a + w - x.trim)
      · rfl
      · exact absurd (Nat.ble_eq.mp hq) hfull
    have hff : (makeTiltTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) b a w z q₀ χ g₀ g₁ x.trim).fullFlag = false := by
      unfold makeTiltTrimCache; exact hnb
    rw [if_neg hfull]
    rw [hff] at hmet
    refine allJ_to_tests (fun k _ hk => ?_) hmet
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, tilt_add, tilt_sub, tilt_mul] at hk ⊢
    exact ⟨hk.1, hk.2⟩

private def tiltPackLoop (pb : PackBase) (b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j : ℕ) :
    TiltTrimCache → ℕ → List Ticket → Bool
  | _, i, [] => Nat.ble j i
  | tc, i, x :: xs =>
    let tc' := match Nat.beq x.trim tc.trim with
      | true => tc
      | false => makeTiltTrimCache pb b a w z q₀ χ g₀ g₁ x.trim
    checkTiltTicketFast pb tc' b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i x &&
      tiltPackLoop pb b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j tc' (Nat.add x.top 1) xs

def pack (b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j i : ℕ) (xs : List Ticket) : Bool :=
  match xs with
  | [] => Nat.ble j i
  | x :: _ =>
    let pb := makePackBase b u a w z q₀ t₀ r₀ l g₁
    pb.ok && tiltPackLoop pb b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j (makeTiltTrimCache pb b a w z q₀ χ g₀ g₁ x.trim) i xs

theorem agree {xs : List Ticket}
    (hx : pack b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j i xs=true) :
    Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁ := by
  cases xs with
  | nil =>
    unfold pack at hx
    have hji := Nat.ble_eq.mp hx
    intro h L g hh hd hl hr hg hk
    omega
  | cons x0 xs0 =>
    unfold pack at hx
    dsimp only at hx
    rw [Bool.and_eq_true] at hx
    let pb := makePackBase b u a w z q₀ t₀ r₀ l g₁
    have hpb : pb.ok = true := hx.1
    have ht0 : (makeTiltTrimCache pb b a w z q₀ χ g₀ g₁ x0.trim).trim = x0.trim :=
      makeTiltTrimCache_trim pb b a w z q₀ χ g₀ g₁ x0.trim
    suffices ∀ (xs : List Ticket) (tc : TiltTrimCache) (i : ℕ),
        tc = makeTiltTrimCache pb b a w z q₀ χ g₀ g₁ tc.trim →
        tiltPackLoop pb b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j tc i xs = true →
        Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁ from
      this (x0 :: xs0) _ i (by rw [ht0]) hx.2
    intro xs
    induction xs with
    | nil =>
      intro tc i _ hlp
      unfold tiltPackLoop at hlp
      have hji := Nat.ble_eq.mp hlp
      intro h L g hh hd hl hr hg hk
      omega
    | cons x xs ih =>
      intro tc i htc hlp
      unfold tiltPackLoop at hlp
      dsimp only at hlp
      rw [Bool.and_eq_true] at hlp
      have htc' : (match Nat.beq x.trim tc.trim with
          | true => tc
          | false => makeTiltTrimCache pb b a w z q₀ χ g₀ g₁ x.trim) =
          makeTiltTrimCache pb b a w z q₀ χ g₀ g₁ x.trim := by
        cases hq : Nat.beq x.trim tc.trim
        · rfl
        · rw [Nat.beq_eq] at hq
          rw [hq]
          exact htc
      have hchk : x.check b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i = true :=
        checkTiltTicketFast_sound hpb (htc' ▸ hlp.1)
      have hnext : Coverage b u a w z q₀ t₀ r₀ l d c χ (x.top + 1) j g₀ g₁ := by
        refine ih _ (x.top + 1) ?_ hlp.2
        rw [htc']
        have ht : (makeTiltTrimCache pb b a w z q₀ χ g₀ g₁ x.trim).trim = x.trim :=
          makeTiltTrimCache_trim pb b a w z q₀ χ g₀ g₁ x.trim
        rw [ht]
      intro h L g hh hd hl hr hg hk
      by_cases he : L ≤ x.top
      · exact x.sound hg hk hchk hh hl he hd
      exact hnext h L g hh hd (by omega) hr hg hk

theorem Coverage.join (h₀ : Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁)
    (h₁ : Coverage b u a w z q₀ t₀ r₀ l d c χ j i' g₀ g₁) :
    Coverage b u a w z q₀ t₀ r₀ l d c χ i i' g₀ g₁ := by
  intro h L g hh hd hl hr hg hk
  rcases lt_or_ge L j with he|he
  · exact h₀ h L g hh hd hl he hg hk
  exact h₁ h L g hh hd he hr hg hk

theorem Coverage.stack (h₀ : Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁)
    (h₁ : Coverage b u a w z q₀ t₀ r₀ l d c χ i j (g₁+1) g₂) :
    Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₂ := by
  intro h L g hh hd hl hr hg hk
  rcases le_or_gt g g₁ with he|he
  · exact h₀ h L g hh hd hl hr hg he
  exact h₁ h L g hh hd hl hr he hk

def MapReady (b u a w z q₀ t₀ r₀ l d c χ : ℕ) :=
  Coverage b u a w z q₀ t₀ r₀ l d c χ (131071*b) ((b+u)*178353+1) 0 u

theorem choose_funds (hm : MapReady b u a w z q₀ t₀ r₀ l d c χ)
    (hh : h≤969) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178353) (H : Form k)
    (hb : H.totalDegree=b) (hu : Raw.index H=u) :
    ∃ L₀ L₁ m e δ ξ,topSlope H≤L₁ ∧ (topSlope H=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d+5*ξ≤e ∧ (ξ=0 ∨ (9≤b ∧ b≤14 ∧ (χ=10 ∨ χ=20))) ∧
      allowed (131071+h) L m e ∧ Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c := by
  have ⟨hs,ht⟩ := slope_range H
  rw [hb] at hs
  rw [hb,hu] at ht
  have hx := hm h L (topSlope H-b) hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
  rwa [FundsB,Nat.add_sub_of_le hs] at hx

def firstSlope (χ i : ℕ) := if χ=14 ∧ i≤1700000 then 3 else 0

theorem choose_funds_at (hm : Coverage b u a w z q₀ t₀ r₀ l d c χ L (L+1) (firstSlope χ (L+1)) u)
    (hh : h≤969) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178353) (H : Form k)
    (hb : H.totalDegree=b) (hu : Raw.index H=u) (h14 : χ=14 → b+3 ≤ topSlope H) :
    ∃ L₀ L₁ m e δ ξ,topSlope H≤L₁ ∧ (topSlope H=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d+5*ξ≤e ∧ (ξ=0 ∨ (9≤b ∧ b≤14 ∧ (χ=10 ∨ χ=20))) ∧
      allowed (131071+h) L m e ∧ Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c := by
  have ⟨hs,ht⟩ := slope_range H
  rw [hb] at hs
  rw [hb,hu] at ht
  have hx := hm h L (topSlope H-b) hh hd le_rfl
    (Nat.lt_succ_self L) (by unfold firstSlope;split <;> omega) (by omega)
  rwa [FundsB,Nat.add_sub_of_le hs] at hx

end Aster71.Bevel.Tilt
end
end
end TiltCoverage

section TiltPlans
namespace Aster71.Bevel.Tilt
def PlanD (b u r : ℕ) := ∃ a w z p l d c, Swell.Tilt.CardD b u a w z p r l d c ∧
  MapReady b u a w z p 2 r l d c 0 ∧
  (b=11 → MapReady b u a w z p 2 r l d c 1)
end Aster71.Bevel.Tilt
end TiltPlans

namespace Aster71.Swell

def Affine.Span (b u r χ i j : ℕ) := ∃ a w z p l d c,
    (∀ q cut : Bool, Affine.CardD ((χ,r,if q=true ∧ r=2 then cut else false),q) b u a w z p r l d c) ∧ Bevel.Tilt.Coverage b u a w z p 2 r l d c χ i j (Bevel.Tilt.firstSlope χ j) u

def Affine.Window (b u r χ i j : ℕ) :=
  ∀ L, i≤L → L<j → Affine.Span b u r χ L (L+1)

def Affine.Plan (b u r χ : ℕ) :=
  Affine.Window b u r χ (131071*b) ((b+u)*178353+1)

theorem Affine.Span.window {b u r χ i j : ℕ} (h : Affine.Span b u r χ i j) :
    Affine.Window b u r χ i j := by
  obtain ⟨a,w,z,p,l,d,c,hs,hf⟩ := h
  intro L hlo hhi
  refine ⟨a,w,z,p,l,d,c,hs,?_⟩
  intro h M g hh hd hl hr hg hx
  apply hf h M g hh hd (by omega) (by omega) _ hx
  unfold Bevel.Tilt.firstSlope at hg ⊢
  split_ifs at * <;> omega

theorem Affine.Window.join {b u r χ i j k : ℕ}
    (h : Affine.Window b u r χ i j) (h' : Affine.Window b u r χ j k) :
    Affine.Window b u r χ i k := by
  intro L hlo hhi
  rcases lt_or_ge L j with ht|ht
  · exact h L hlo ht
  exact h' L ht hhi

end Aster71.Swell
