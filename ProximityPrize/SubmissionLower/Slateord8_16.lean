import ProximityPrize.SubmissionLower.Slateord7_9
import ProximityPrize.SubmissionLower.BevelCouple
set_option Elab.async false
set_option linter.all false
-- TiltRates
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
  decide (262144*(C-(1007-h₀)*Z₁) ≤
    B*(credit χ b (mainOrder M) L₁ x y h₀-J)+V*(credit χ b (bonusOrder M) L₁ x y h₀-J) + extraWeight M*(credit χ b (extraOrder M) L₁ x y h₀-J))

/-- Discrete convexity between a height and the last two heights. -/
def Chord (h a b c : ℕ) := (1007-h)*b ≤ a+(1006-h)*c

theorem Chord.high {h a b c a' b' c' : ℕ} (hx : Chord h a b c)
    (hy : Chord h a' b' c') : Chord h (max a a') (max b b') (max c c') := by
  unfold Chord at *
  rcases le_total b b' with he|he
  · rw [max_eq_right he]
    exact hy.trans (Nat.add_le_add (le_max_right ..) (Nat.mul_le_mul_left _ (le_max_right ..)))
  rw [max_eq_left he]
  exact hx.trans (Nat.add_le_add (le_max_left ..) (Nat.mul_le_mul_left _ (le_max_left ..)))

theorem Chord.line {h : ℕ} (x y : ℕ) (hh : h≤1006) :
    Chord h (x+y*(131071+h)) (x+y*(131071+1006)) (x+y*(131071+1007)) := by
  unfold Chord
  have h₀ : 1007-h = 1006-h+1 := by omega
  rw [h₀]
  have h₁ : h+(1006-h) = 1006 := by omega
  nlinarith only [congrArg (fun v : ℕ => v*y) h₁]

theorem Chord.flat {h : ℕ} (x : ℕ) (hh : h≤1006) : Chord h x x x := by
  simpa using Chord.line x 0 hh

theorem baseCredit_chord (χ b M L₁ x y h : ℕ) (hl : 1≤h) (hh : h≤1006) :
    Chord h (baseCredit χ b M L₁ x y h) (baseCredit χ b M L₁ x y 1006) (baseCredit χ b M L₁ x y 1007) := by
  unfold baseCredit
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
  all_goals rw [min_eq_left (by omega),min_eq_left (by decide),min_eq_left (by decide)]
  all_goals exact Chord.line _ _ hh

theorem credit_chord (χ b M L₁ x y h : ℕ) (hl : 1≤h) (hh : h≤1006) :
    Chord h (credit χ b M L₁ x y h) (credit χ b M L₁ x y 1006) (credit χ b M L₁ x y 1007) := by
  unfold credit
  split
  · exact baseCredit_chord _ _ _ _ _ _ _ hl hh
  apply Chord.high (baseCredit_chord _ _ _ _ _ _ _ hl hh)
  have line (p q : ℕ) : Chord h (p+q*h) (p+q*1006) (p+q*1007) := by
    unfold Chord
    have h₀ : 1007-h=1006-h+1 := by omega
    rw [h₀]
    have h₁ : h+(1006-h)=1006 := by omega
    nlinarith only [congrArg (fun v : ℕ => v*q) h₁]
  exact line _ _

theorem Chord.net {h a b c : ℕ} (hx : Chord h a b c) (hh : h≤1006) (J : ℕ) :
    Chord h (a-J) (b-J) (c-J) := by
  unfold Chord at *
  rw [Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  apply hx.trans
  rw [show 1007-h=1006-h+1 by omega,add_mul,one_mul]
  have hy : (1006-h)*c ≤ (1006-h)*((c-J)+J) := Nat.mul_le_mul_left _ (by omega)
  rw [mul_add] at hy
  omega

def grant (χ b x y L₁ M B V J h : ℕ) :=
  B*(credit χ b (mainOrder M) L₁ x y h-J)+V*(credit χ b (bonusOrder M) L₁ x y h-J) + extraWeight M*(credit χ b (extraOrder M) L₁ x y h-J)

def endCheck (χ b x y L₁ M B V C J Z₁ : ℕ) :=
  let f := grant χ b x y L₁ M B V J
  decide (262144*C ≤ f 1007 ∧ f 1007 ≤ f 1006+262144*Z₁) &&
    atHeight χ b x y L₁ M B V C J Z₁ 0

theorem endCheck_sound {x y : ℕ} (ht : endCheck χ b x y L₁ M B V C J Z₁=true)
    (hs : h₀≤1007) : atHeight χ b x y L₁ M B V C J Z₁ h₀=true := by
  simp only [endCheck,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨ha,hb⟩,hc⟩ := ht
  by_cases hlo : h₀=0
  · rwa [hlo]
  rw [atHeight,decide_eq_true_eq]
  by_cases hhi : h₀=1007
  · rw [hhi,Nat.sub_self,zero_mul,Nat.sub_zero]
    exact ha
  have hh : h₀≤1006 := by omega
  have he (i : ℕ) := (credit_chord χ b i L₁ x y h₀ (by omega) hh).net hh J
  let f := grant χ b x y L₁ M B V J
  have hq : (1007-h₀)*f 1006 ≤ f h₀ + (1006-h₀)*f 1007 := by
    have hm := he (mainOrder M)
    have hn := he (bonusOrder M)
    have ho := he (extraOrder M)
    unfold Chord at hm hn ho
    unfold f grant
    nlinarith only [Nat.mul_le_mul_left B hm,Nat.mul_le_mul_left V hn,Nat.mul_le_mul_left (extraWeight M) ho]
  change f 1007 ≤ f 1006+262144*Z₁ at hb
  change 262144*C ≤ f 1007 at ha
  rw [Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  apply ha.trans
  change f 1007 ≤ f h₀+_
  have hz := Nat.mul_le_mul_left (1007-h₀) hb
  rw [show 1007-h₀=1006-h₀+1 by omega] at hz hq ⊢
  nlinarith only [hz,hq]

def singleRefund (χ b x y L₁ M B V C J Z₁ : ℕ) :=
  if Z₁=0 then atHeight χ b x y L₁ M B V C J Z₁ 0
  else if endCheck χ b x y L₁ M B V C J Z₁=true then true
  else Tests.check (atHeight χ b x y L₁ M B V C J Z₁) 1008

theorem singleRefund_sound {x y : ℕ} (ht : singleRefund χ b x y L₁ M B V C J Z₁=true)
    (hl : L ≤ J) (hs : h₀≤1007) : Pays χ b u L h₀ L₁ x y M B V (C-(1007-h₀)*Z₁) := by
  intro ι _ μ bal
  have hh := bal.1 (mainOrder M)
  have hh' := bal.1 (bonusOrder M)
  have hh₃ := bal.1 (extraOrder M)
  have hpay : atHeight χ b x y L₁ M B V C J Z₁ h₀=true := by
    rw [singleRefund] at ht
    split at ht
    next h =>
      simp only [atHeight,h,mul_zero,tsub_zero,decide_eq_true_eq] at ht ⊢
      exact ht.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (credit_up χ b (mainOrder M) L₁ x y h₀) _)) (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (credit_up χ b (bonusOrder M) L₁ x y h₀) _))) (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (credit_up χ b (extraOrder M) L₁ x y h₀) _)))
    split at ht
    next he => exact endCheck_sound he hs
    exact Tests.checked ht (Nat.lt_succ_of_le hs)
  rw [atHeight,decide_eq_true_eq] at hpay
  exact hpay.trans (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left B (show credit χ b (mainOrder M) L₁ x y h₀-J ≤ ∑ i,(mainOrder M-μ i) by omega))
    (Nat.mul_le_mul_left V (show credit χ b (bonusOrder M) L₁ x y h₀-J ≤ ∑ i,(bonusOrder M-μ i) by omega)))
    (Nat.mul_le_mul_left (extraWeight M) (show credit χ b (extraOrder M) L₁ x y h₀-J ≤ ∑ i,(extraOrder M-μ i) by omega)))

def refundTest (χ b x y L₁ M B V C J Z₁ : ℕ) :=
  singleRefund χ b x y L₁ M B V C J Z₁ || decide (χ=31 ∧ b=11 ∧ M=9 ∧ V=B ∧ Z₁=0 ∧ 262144*C ≤ B*(3145704-J-J))

theorem refund_sound {x y : ℕ} (ht : refundTest χ b x y L₁ M B V C J Z₁=true)
    (hl : L ≤ J) (hs : h₀≤1007) : Pays χ b u L h₀ L₁ x y M B V (C-(1007-h₀)*Z₁) := by
  rw [refundTest,Bool.or_eq_true,decide_eq_true_eq] at ht
  rcases ht with ht|⟨rfl,rfl,rfl,rfl,rfl,hC⟩
  · exact singleRefund_sound ht hl hs
  intro ι _ μ bal
  have hv := bal.2 rfl rfl
  simp only [mul_zero,Nat.sub_zero,show mainOrder 9=9 by decide,show bonusOrder 9=8 by decide,show extraWeight 9=0 by decide,zero_mul,add_zero]
  rw [←Nat.mul_add]
  exact hC.trans (Nat.mul_le_mul_left _ (by omega))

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

def feeAt (b u a w z p t₀ r₀ L₀ L₁ t j c : ℕ) :=
  if a+w≤L₀ then
    decide (a-b+(w-u)≤L₀-L₁) && bulkTest b u a w z p t₀ r₀ t j c
  else meterAt b u a w z p t₀ r₀ L₀ L₁ t j c

theorem feeAt_sound (ha : b≤a) (hw : u≤w)
    (hf : feeAt b u a w z p t₀ r₀ L₀ L₁ m j c=true) :
    ∃ U,L₀≤U ∧ bill a w z p U m ≤
      c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j) := by
  unfold feeAt at hf
  split at hf
  next hz =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at hf
    refine ⟨L₀,le_rfl,?_⟩
    rw [bill_full hz,bill_full hf.1]
    exact bulkTest_sound hf.2
  exact meterAt_sound ha hw hf (by omega)

/-- For each contact order we can enlarge the frame locally. The stock used
for the global dimension and the interpolation step keeps its original caps. -/
def slideTest (b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁ : ℕ) :=
  refundTest χ b (L₀-L₁) (a-b+(w-u)) L₁ M B V C J Z₁ &&
  decide (5*ξ≤e ∧ b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  Tests.check (fun j =>
    let test := fun z' p' t' r' => feeAt b u a w z' p' t' r' L₀ L₁
      (payAt m e ξ j) j (δ+C-(B*(mainOrder M-j)+V*(bonusOrder M-j)+extraWeight M*(extraOrder M-j)))
    decide ((B*(mainOrder M-j)+V*(bonusOrder M-j)+extraWeight M*(extraOrder M-j))≤δ+C) &&
    (test z p t₀ r₀ ||
      (decide (p≤w ∧ r₀≤u) && hotTest (a-b) (w-u) (z-t₀) (w-u) m && test z w t₀ u) ||
      (decide (p≤w ∧ r₀≤u ∧ z≤w ∧ t₀≤u) && hotTest (a-b) (w-u) (w-u) (w-u) m && test w w u u)))
    (b+u+1)

theorem slide_sound {L : ℕ} (h : slideTest b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁=true)
    (hl : L ≤ J) (hheight : h₀≤1007) : Sliding χ ξ b u a w z p L₀ t₀ r₀ L₁ m e (δ+(1007-h₀)*Z₁) L h₀ := by
  unfold slideTest at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨he,hξ,ha,hw,hz,hp,hL⟩,ht⟩,h⟩ := h
  refine ⟨hξ,ha,hw,hz,hp,hL,M,B,V,C-(1007-h₀)*Z₁,refund_sound he hl hheight,fun j hj => ?_⟩
  have hx := Tests.checked h (Nat.lt_succ_of_le hj)
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hx
  rcases hx with ⟨hpay,(h₁|⟨⟨⟨h₁,h₂⟩,hh⟩,h₃⟩)|⟨⟨⟨h₁,h₂,h₃,h₄⟩,hh⟩,h₅⟩⟩
  · obtain ⟨U,hu,hc⟩ := feeAt_sound ha hw h₁
    exact ⟨U,z,p,t₀,r₀,hu,le_rfl,le_rfl,le_rfl,le_rfl,hz,hp,hotTest_sound ht,by omega⟩
  · obtain ⟨U,hu,hc⟩ := feeAt_sound ha hw h₃
    exact ⟨U,z,w,t₀,u,hu,le_rfl,h₁,le_rfl,h₂,hz,hw,hotTest_sound hh,by omega⟩
  · obtain ⟨U,hu,hc⟩ := feeAt_sound ha hw h₅
    exact ⟨U,w,w,u,u,hu,h₃,h₁,h₄,h₂,hw,hw,hotTest_sound hh,by omega⟩

end Aster71.Bevel
end
end
end TiltMeter
