import ProximityPrize.SubmissionLower.Arc021
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.UpperCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Above degree t, keep only terms with at most q factors in the last three coordinates. -/
def supportSet (a w t q : ℕ) := (entries a w w).filter fun x =>
  x.degree ≤ t ∨ x 1+x 2+x 3 ≤ q

def skipped (a w t q : ℕ) := entries a w w \ supportSet a w t q

theorem skipped_iff : x ∈ skipped a w t q ↔
    x.degree ≤ a ∧ ord x ≤ w ∧ t < x.degree ∧ q < x 1+x 2+x 3 := by
  simp only [skipped,mem_sdiff,supportSet,mem_filter,entry,ord_eq]
  omega

/-- Compress the unused index into the third coordinate, keeping the remainder separately.
The weight of the new vector is strictly below the drop in the cap. -/
def pack (w : ℕ) (x : Shape) : ℕ × Shape :=
  let s := w - ord x
  (s%3,vec (x.degree-(x 2+x 3+s/3)) (x 2) (x 3) (s/3))

theorem pack_degree (hx : x ∈ skipped a w t q) (hw : w ≤ t) :
    (pack w x).2.degree = x.degree := by
  obtain ⟨_,_,ht,_⟩ := skipped_iff.mp hx
  have hs : x 2+x 3+(w-ord x)/3 ≤ x.degree := by rw [deg_eq,ord_eq] at *;omega
  rw [deg_eq]
  change x.degree-(x 2+x 3+(w-ord x)/3)+x 2+x 3+(w-ord x)/3=x.degree
  omega

theorem pack_injective (hw : w ≤ t) :
    Set.InjOn (pack w) ↑(skipped a w t q) := by
  intro x hx y hy he
  have hd : x.degree=y.degree := (pack_degree hx hw).symm.trans
    ((congrArg (fun p : ℕ × Shape => p.2.degree) he).trans (pack_degree hy hw))
  have h₀ : (w-ord x)%3=(w-ord y)%3 := congrArg Prod.fst he
  have h₁ : x 2=y 2 := congrArg (fun p : ℕ × Shape => p.2 1) he
  have h₂ : x 3=y 3 := congrArg (fun p : ℕ × Shape => p.2 2) he
  have h₃ : (w-ord x)/3=(w-ord y)/3 := congrArg (fun p : ℕ × Shape => p.2 3) he
  have h₄ := (skipped_iff.mp hx).2.1
  have h₅ := (skipped_iff.mp hy).2.1
  simp only [deg_eq,ord_eq] at h₀ h₃ h₄ h₅ hd
  ext j
  fin_cases j
  · change x 0=y 0
    omega
  · change x 1=y 1
    omega
  · exact h₁
  · exact h₂

theorem pack_subset (hw : w ≤ t) (hv : q+v+1=w) :
    (skipped a w t q).image (pack w) ⊆ range 3 ×ˢ (entries a v v \ entries t v v) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [mem_product,mem_range,mem_sdiff,entry,entry,pack_degree hx hw,ord_eq]
  obtain ⟨ha,ho,ht,hq⟩ := skipped_iff.mp hx
  change (w-ord x)%3 < 3 ∧ (x.degree ≤ a ∧ x 2+2*x 3+3*((w-ord x)/3) ≤ v ∧
    (w-ord x)/3 ≤ v) ∧ ¬(x.degree ≤ t ∧ _)
  rw [ord_eq] at *
  omega

theorem lost_bound (hw : w ≤ t) (ht : t ≤ a) (hv : q+v+1=w) (d n : ℕ) :
    (∑ x ∈ skipped a w t q, (n-d*x.degree)) + 3*columns t v v d n ≤
      3*columns a v v d n := by
  let fee : ℕ × Shape → ℕ := fun z => n-d*z.2.degree
  have h := sum_le_sum_of_subset_of_nonneg (f:=fee)
    (pack_subset (a:=a) hw hv) (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (pack_injective hw),sum_product] at h
  have he : (∑ x ∈ skipped a w t q, fee (pack w x)) =
      ∑ x ∈ skipped a w t q, (n-d*x.degree) :=
    sum_congr rfl fun x hx => by simp only [fee,pack_degree hx hw]
  rw [he] at h
  simp only [fee,sum_const,card_range,smul_eq_mul] at h
  refine (Nat.add_le_add_right h _).trans_eq ?_
  have hi : entries t v v ⊆ entries a v v := fun x hx =>
    entry.mpr ⟨(entry.mp hx).1.trans ht,(entry.mp hx).2⟩
  rw [columns,columns,←Nat.mul_add,sum_sdiff hi]

end Aster71.Contact.UpperCut
end
