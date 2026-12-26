import ProximityPrize.SubmissionLower.BevelDelta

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





variable {Y₀ Y₁ X₀ X₁ : ℕ}


theorem delta_change {x y d : ℕ} (h : x ≤ y+d) :
    delta34 x ≤ delta34 y+((d+2)/3+1) := by
  unfold delta34
  by_cases h₁ : y ≤ x
  · omega
  omega

def extra (Y₀ X₀ d : ℕ) :=
  ((X₀/2+1)*(X₀/2+2)/2)*((X₀+1)*(Y₀/2+1))*((d+2)/3+1)

/-- Compare the capped tails pointwise on the residual board. Only the entries
stamped by a point in the small triangle can contribute to the error. -/
theorem compare_delta {a' w' z' m' : ℕ} (hc : Y₁ ≤ Y₀) (hz : Y₀ ≤ 2*z)
    (h₁ : m'+w'+a+4*z ≤ m+w+a'+4*z'+d) (h₂ : m'+w'+Y₁ ≤ a'+4*z'+X₀) :
    surplus a' w' z' Y₁ m' ≤ surplus a w z Y₀ m + extra Y₀ X₀ d := by
  let S := activeCorner a' w' z' Y₁ m'
  have hm : S ⊆ pocket Y₀ := (filter_subset ..).trans (pocket_mono hc)
  have ha : surplus a' w' z' Y₁ m' = ∑ v ∈ S,delta34 (corner a' w' z' m' v) := by
    refine (sum_subset (filter_subset ..) ?_).symm
    intro v hv hn
    have hn' : corner a' w' z' m' v=0 :=
      Nat.eq_zero_of_not_pos fun ht => hn (mem_filter.mpr ⟨hv,ht⟩)
    rw [hn']
    decide
  rw [ha]
  have hd (v : Quad) (hv : v ∈ S) : corner a' w' z' m' v ≤ corner a w z m v+d := by
    rcases v with ⟨i,j,t,r⟩
    have := mem_pocket.mp (hm hv)
    simp only [corner,height]
    omega
  have he := sum_le_sum (fun v hv => delta_change (hd v hv))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at he
  refine he.trans (Nat.add_le_add (sum_le_sum_of_subset hm) (Nat.mul_le_mul_right _ ?_))
  have ht := active_bound h₂
  exact ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))

theorem compare_bill {a' w' z' m' p' : ℕ} (hc : Y₁ ≤ Y₀)
    (h : Fits a w z p Y₀ m) (h' : Fits a' w' z' p' Y₁ m')
    (h₁ : m'+w'+a+4*z ≤ m+w+a'+4*z'+d) (h₂ : m'+w'+Y₁ ≤ a'+4*z'+X₀)
    (hr : (∑ x ∈ Hinge.pool a w z p,Hinge.charge w z p m x) + baseLine a' w' Y₁ m' +
         extra Y₀ X₀ d ≤
      (∑ x ∈ Hinge.pool a' w' z' p',Hinge.charge w' z' p' m' x) + baseLine a w Y₀ m + r) :
    bill a w z p (a+w-Y₀) m ≤ bill a' w' z' p' (a'+w'-Y₁) m' + r := by
  have ht := compare_delta hc h.third h₁ h₂
  rw [charge_sum h,charge_sum h',split_gain,split_gain] at hr
  omega

end Aster71.Bevel
end
end
