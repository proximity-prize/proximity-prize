import ProximityPrize.SubmissionLower.Slateord7_11
import ProximityPrize.SubmissionLower.BevelCouple
set_option Elab.async false
set_option linter.all false
-- SpotMeter
set_option linter.all false
set_option Elab.async false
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
namespace Aster71.Bevel.Spot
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

variable {M B C J : ℕ}

def slideTest (b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J : ℕ) :=
  decide (262144*C ≤ B*(quota b (threshold b u a w L₀ L₁) M-J)) &&
  decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  (if a+w≤L₀ then
     decide (a-b+(w-u)≤L₀-L₁) &&
     Tests.check (fun j => decide (B*(M-j)≤δ+C) &&
       bulkTest b u a w z p t₀ r₀ (m-e*j) j (δ+C-B*(M-j))) (b+u+1)
   else
     let y := a+w-L₀
     let v := a-b+(w-u)-(L₀-L₁)
     decide (L₀-L₁≤a-b+(w-u) ∧ v≤y) &&
     checksFit a w z p y m && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v m &&
     Tests.check (fun j => decide (B*(M-j)≤δ+C) &&
       rebateTest b u a w z p t₀ r₀ y v (m-e*j) j (δ+C-B*(M-j))) (b+u+1))

theorem slide_sound {L : ℕ} (h : slideTest b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J=true)
    (hl : L ≤ J) : Sliding b u a w z p L₀ t₀ r₀ L₁ m e δ L := by
  unfold slideTest at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨he,ha,hw,hz,hp,hL⟩,ht⟩,h⟩ := h
  refine ⟨ha,hw,hz,hp,hL,hotTest_sound ht,M,B,C,he.trans
    (Nat.mul_le_mul_left B (Nat.sub_le_sub_left hl _)),fun j hj => ?_⟩
  rw [Nat.add_mul,one_mul,Nat.sub_add_eq]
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
    have hh := rebate_sound (δ:=δ+C-B*(M-j)) (j:=j) hy ((fit_sound h₁).lower (Nat.sub_le m (e*j)))
      ((fit_sound h₂).lower ((Nat.sub_le _ _).trans (Nat.sub_le m (e*j))))
      he.2
    rw [Nat.sub_sub_self (le_of_not_ge h₀),Nat.sub_sub_self hv] at hh
    omega

end Aster71.Bevel.Spot
end
end
