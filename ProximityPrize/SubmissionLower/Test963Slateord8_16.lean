-- TiltRates
import ProximityPrize.SubmissionLower.Test963Slateord7_9
import ProximityPrize.SubmissionLower.Test963BevelCouple

set_option autoImplicit false

section TiltRates
set_option autoImplicit false
set_option Elab.async false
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
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}



variable {M B C J V Z₁ h₀ χ ξ : ℕ}

def refundTest (χ b x y L₁ M B V C J Z₁ : ℕ) :=
  decide (262144*C ≤ B*(M*178373-J) ∨
    (7≤M ∧ M≤8 ∧ b≤M+2 ∧ ((if M=7 then 3 else 3)*B≤262144*Z₁ ∧
    262144*C ≤ B*((if M=7 then 1285078+3*963 else 1463451+3*963)-J))) ∨
    (M=b-3 ∧ 10≤b ∧ b≤13 ∧ b+4≤L₁ ∧ x<y ∧ 262144*C ≤ B*(262144+(b-1)*131071-J)) ∨
    (M=b-2 ∧ 10≤b ∧ b≤11 ∧ b+5≤L₁ ∧ x<y ∧ 262144*C ≤ B*(262144+b*131071-J)) ∨
    (M=9 ∧ b=12 ∧ 15≤L₁ ∧ x<y ∧ 9*B≤262144*Z₁ ∧ 262144*C ≤ B*(1620154+9*963-J)) ∨
    (M=reserveOrder χ ∧ 262144*C ≤ B*(χ-J)) ∨
    (M=9 ∧ b=11 ∧ χ=1 ∧
      262144*C ≤ B*(9*178373-J)+V*(1572854-J) ∧ 262144*C ≤ B*(1678295-J)))

theorem refund_sound {x y : ℕ} (ht : refundTest χ b x y L₁ M B V C J Z₁=true)
    (hl : L ≤ J) : Pays χ b u L h₀ L₁ x y M B V (C-(963-h₀)*Z₁) := by
  intro ι _ μ bal
  rw [Nat.mul_sub]
  have rise {A m e : ℕ} (hm : A+e*h₀ ≤ (∑ i,(m-μ i)) + L)
      (hv : e*B≤262144*Z₁) (ha : 262144*C ≤ B*(A+e*963-J)) :
      262144*C-262144*((963-h₀)*Z₁) ≤ B*(∑ i,(m-μ i)) + V*(∑ i,(8-μ i)) := by
    have hp : A+e*963-J ≤ (∑ i,(m-μ i))+e*(963-h₀) := by
      have h := Nat.mul_le_mul_left e (show 963≤h₀+(963-h₀) by omega)
      rw [mul_add] at h
      omega
    have he := ha.trans (Nat.mul_le_mul_left B hp)
    rw [mul_add,show B*(e*(963-h₀))=e*B*(963-h₀) by ring] at he
    have hh := Nat.mul_le_mul_right (963-h₀) hv
    rw [show 262144*Z₁*(963-h₀)=262144*((963-h₀)*Z₁) by ring] at hh
    omega
  have base {A m : ℕ} (hm : A ≤ (∑ i,(m-μ i)) + L)
      (ha : 262144*C ≤ B*(A-J)) :
      262144*C ≤ B*(∑ i,(m-μ i)) + V*(∑ i,(8-μ i)) :=
    ha.trans ((Nat.mul_le_mul_left B (by omega : A-J ≤ ∑ i,(m-μ i))).trans (Nat.le_add_right ..))
  rw [refundTest,decide_eq_true_eq] at ht
  apply le_trans (b:=262144*C-262144*((963-h₀)*Z₁)) (le_refl _)
  rcases ht with ha | ⟨hm,hn,hb,hz,ha⟩ | ⟨rfl,hb,hb',hs,hxy,ha⟩ | ⟨rfl,hb,hb',hs,hxy,ha⟩ | ⟨rfl,hb,hs,hxy,hz,ha⟩ | ⟨rfl,ha⟩ | ⟨rfl,hb,hχ,ha,he⟩
  · exact (Nat.sub_le ..).trans (base (bal.base M) ha)
  · have hh := bal.floor M hm hn hb
    by_cases hM : M=7
    · simp only [hM,ite_true] at hh hz ha ⊢
      exact rise (A:=1285078) (e:=3) hh hz ha
    simp only [hM,ite_false] at hh hz ha
    exact rise (A:=1463451) (e:=3) hh hz ha
  · exact (Nat.sub_le ..).trans (base (bal.high hb hb' hs hxy) ha)
  · exact (Nat.sub_le ..).trans (base (bal.five hb hb' hs hxy) ha)
  · exact rise (A:=1620154) (e:=9) (bal.pivot hb hs hxy) hz ha
  · exact (Nat.sub_le ..).trans (base bal.reserve ha)
  apply le_trans (Nat.sub_le ..)
  rcases bal.flat hb hχ with h₁|h₂
  · have hx := bal.base 9
    exact ha.trans (Nat.add_le_add
      (Nat.mul_le_mul_left B (by omega : 9*178373-J ≤ ∑ i,(9-μ i)))
      (Nat.mul_le_mul_left V (by omega : 1572854-J ≤ ∑ i,(8-μ i))))
  exact base h₂ he

end Aster71.Bevel
end
end
end TiltRates

section TiltMeter
set_option autoImplicit false
set_option Elab.async false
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
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}

variable {M B C J V ξ χ Z₁ h₀ : ℕ}

def slideTest (b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁ : ℕ) :=
  refundTest χ b (L₀-L₁) (a-b+(w-u)) L₁ M B V C J Z₁ &&
  decide (5*ξ≤e ∧ b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  (if a+w≤L₀ then
     decide (a-b+(w-u)≤L₀-L₁) &&
     Tests.check (fun j => decide ((B*(M-j)+V*(8-j))≤δ+C) &&
       bulkTest b u a w z p t₀ r₀ (payAt m e ξ j) j (δ+C-(B*(M-j)+V*(8-j)))) (b+u+1)
   else
     let y := a+w-L₀
     let v := a-b+(w-u)-(L₀-L₁)
     decide (L₀-L₁≤a-b+(w-u) ∧ v≤y) &&
     checksFit a w z p y m && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v m &&
     Tests.check (fun j => decide ((B*(M-j)+V*(8-j))≤δ+C) &&
       rebateTest b u a w z p t₀ r₀ y v (payAt m e ξ j) j (δ+C-(B*(M-j)+V*(8-j)))) (b+u+1))

theorem slide_sound {L : ℕ} (h : slideTest b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁=true)
    (hl : L ≤ J) : Sliding χ ξ b u a w z p L₀ t₀ r₀ L₁ m e (δ+(963-h₀)*Z₁) L h₀ := by
  unfold slideTest at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨he,hξ,ha,hw,hz,hp,hL⟩,ht⟩,h⟩ := h
  refine ⟨hξ,ha,hw,hz,hp,hL,hotTest_sound ht,M,B,V,C-(963-h₀)*Z₁,refund_sound he hl,fun j hj => ?_⟩
  split at h
  next h₀ =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [bill_full h₀,bill_full h.1]
    have hv := Tests.checked h.2 (Nat.lt_succ_of_le hj)
    rw [Bool.and_eq_true,decide_eq_true_eq] at hv
    have hh := bulkTest_sound hv.2
    omega
  next h₀ =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hv,hy⟩,h₁⟩,h₂⟩,h⟩ := h
    have he := Tests.checked h (Nat.lt_succ_of_le hj)
    rw [Bool.and_eq_true,decide_eq_true_eq] at he
    have hh := rebate_sound (δ:=δ+C-(B*(M-j)+V*(8-j))) (j:=j) hy ((fit_sound h₁).lower (payAt_le hξ m j))
      ((fit_sound h₂).lower ((Nat.sub_le _ _).trans (payAt_le hξ m j)))
      he.2
    rw [Nat.sub_sub_self (le_of_not_ge h₀),Nat.sub_sub_self hv] at hh
    omega

end Aster71.Bevel
end
end
end TiltMeter
