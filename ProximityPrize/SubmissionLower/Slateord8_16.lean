-- TiltRates
import ProximityPrize.SubmissionLower.Slateord7_9
import ProximityPrize.SubmissionLower.BevelCouple
set_option linter.all false
set_option Elab.async false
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
