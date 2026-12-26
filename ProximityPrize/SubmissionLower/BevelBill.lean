import ProximityPrize.SubmissionLower.BevelKind
import ProximityPrize.SubmissionLower.BevelCouple
import ProximityPrize.SubmissionLower.BevelSpan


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

theorem bill_full (h : a+w ≤ L₀) (z p m : ℕ) :
    bill a w z p L₀ m = bulk a w z p m := by
  have ht : tiles a w z p L₀ = Hinge.pool a w z p := by
    ext x
    rw [tile,Hinge.inside,ord_eq]
    omega
  rw [bill,ht,bulk]
  symm
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
  have hh := deg_eq x
  rw [ord_eq] at hw
  by_cases ho : offset L₀ x.degree = 0
  · simp only [charge,Hinge.charge,ho,Nat.sub_zero]
  unfold offset at ho
  let t := offset L₀ x.degree
  let v := w-(x 1+2*x 2+3*x 3)
  have hv : v ≤ x 0-t := by unfold v t offset;omega
  rw [Hinge.charge,charge]
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved]
  rw [gain_tall (show v ≤ x 0 by omega),gain_tall hv]
  generalize Tickets.pairedGain v (x 1) (x 2) v (z-x 3) (p-(x 2+x 3)) = g
  have ha' : t ≤ x 0 := by unfold t offset;omega
  change m-(x 0+_) = m-t-(x 0-t+_)
  omega


def checksFit (a w z p Y₀ m : ℕ) := decide (
    2*w≤a ∧ 2*Y₀≤w ∧ Y₀≤2*z ∧ Y₀≤p ∧
    m+Y₀≤a ∧ m+w+3*Y₀≤a+4*p ∧ m+w+Y₀≤a+2*(z+p))

theorem fit_sound (h : checksFit a w z p Y₀ m=true) : Fits a w z p Y₀ m := by
  simp only [checksFit,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  exact ⟨⟨h₁,h₂,h₃,h₄⟩,h₅,h₆,h₇⟩

theorem Fits.lower (h : Fits a w z p Y₀ m) (hn : n ≤ m) :
    Fits a w z p Y₀ n := by
  have h₁ := h.first
  have h₂ := h.second
  have h₃ := h.last
  exact ⟨h.toFit,by omega,by omega,by omega⟩

def shock (a w z Y₀ m a' w' z' Y₁ m' : ℕ) :=
  extra Y₀ (m'+w'+Y₁-(a'+4*z')) (m'+w'+a+4*z-(m+w+a'+4*z'))

def rebateTest (b u a w z p t₀ r₀ Y₀ Y₁ m j δ : ℕ) :=
  let out := fastLine (a-b) (w-u) Y₁ (m-j) + shock a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
  let income := fastLine a w Y₀ m + δ
  decide (out ≤ income) && bulkTest b u a w z p t₀ r₀ m j (income-out)

theorem rebate_sound (hc : Y₁≤Y₀) (h : Fits a w z p Y₀ m)
    (h' : Fits (a-b) (w-u) (z-t₀) (p-r₀) Y₁ (m-j))
    (he : rebateTest b u a w z p t₀ r₀ Y₀ Y₁ m j δ=true) :
    bill a w z p (a+w-Y₀) m ≤
    δ + bill (a-b) (w-u) (z-t₀) (p-r₀) (a-b+(w-u)-Y₁) (m-j) := by
  simp only [rebateTest,Bool.and_eq_true,decide_eq_true_eq,fastLine_eq] at he
  have hb := bulkTest_sound he.2
  rw [add_comm δ]
  refine compare_bill (d:=m-j+(w-u)+a+4*z-(m+w+(a-b)+4*(z-t₀)))
    (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by omega) (by omega) ?_
  unfold bulk at hb
  unfold shock at he hb
  omega

end Aster71.Bevel
end
end
