import ProximityPrize.SubmissionLower.QuadFineSample
import ProximityPrize.SubmissionLower.QuadFineCompare
import ProximityPrize.SubmissionLower.QuadDualPencil
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 620000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
section
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)


def core {S : Type} [CommRing S] (F : S[X]) (x : S) := F /ₘ (X-C x)


theorem RatioAt.factor {F G : K[X]} {x : K} (h : RatioAt F G x) :
    ∃ B : K[X], G=core F x *B ∧ B.natDegree≤6 ∧ B.eval x≠0 ∧
      ∀ v, r F G v 7= -((core F x).eval v)^8*B.eval x := by
  have hh : F=(X-C x)*core F x := (mul_divByMonic_eq_iff_isRoot.mpr h.center).symm
  obtain ⟨B,hb⟩ := h.divide
  rw [hh,mul_assoc] at hb
  have hg := mul_left_cancel₀ (X_sub_C_ne_zero x) hb
  have hG : G≠0 := fun e => h.unit (by rw [e,eval_zero])
  have hB := (natDegree_le_of_dvd (show B∣G by rw [hg];exact dvd_mul_left ..) hG).trans h.cap
  have hx := h.unit
  rw [hg,eval_mul] at hx
  refine ⟨B,hg,hB,right_ne_zero_of_mul hx,fun v => ?_⟩
  have h₀ := r_factored (core F x) B x v 7 (hB.trans (by decide))
  rw [mul_comm,←hh,←hg] at h₀
  rw [h₀]
  ring

theorem RatioAt.sharp {F G : K[X]} {x : K} (h : RatioAt F G x) (v : K) :
    r F G v 7 *F.derivative.eval x= -((core F x).eval v)^8*G.eval x := by
  obtain ⟨B,hg,-,-,hb⟩ := h.factor
  have hd : F.derivative.eval x=(core F x).eval x := by
    have ht := congrArg derivative (show (X-C x)*core F x=F from
      mul_divByMonic_eq_iff_isRoot.mpr h.center)
    rw [←ht,derivative_mul,derivative_sub,derivative_X,derivative_C]
    simp
  rw [hb,hd,hg,eval_mul]
  ring


end Fine
end
section
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)



def Safe (F G : k[X][X]) (x : k[X]) (ξ : k) :=
  F.map (evalRingHom ξ) ≠ 0 ∧ (G.eval x).eval ξ ≠ 0


end Fine
end
section
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)


def SafeTag (σ : k →+* k) (P Q : Form k) (H : Frm) (z : k) (g : k[X]) (ξ : k) :=
  Safe ((physicalF σ P Q).map (run g z (σ z))) ((physicalG σ P Q H).map (run g z (σ z)))
    g.derivative ξ



end Fine
end
end Aster71.Plane.QuadTaylor.Singular
end
