import ProximityPrize.SubmissionLower.LegacyPart031
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Vandermonde
set_option linter.all false

set_option Elab.async false

section GroupLegacyPart069
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Loom
open Finset
open scoped Classical
variable {a b c d e s i j k m n r u v t w : ℕ}
open MvPolynomial Geometry
variable {σ F : Type*} [Field F] {wt : σ → ℕ} {P Q : MvPolynomial σ F}
theorem cap_equiv : weightedTotalDegree wt P ≤ n ↔ WeightCap wt n P := Finset.sup_le_iff
theorem highest (wt : σ → ℕ) (P : MvPolynomial σ F) :
    WeightCap wt (weightedTotalDegree wt P) P := cap_equiv.mp le_rfl
abbrev crest (wt : σ → ℕ) (P : MvPolynomial σ F) :=
  weightedHomogeneousComponent wt (weightedTotalDegree wt P) P
theorem crest_ne (wt : σ → ℕ) (h : P≠0) : crest wt P ≠ 0 := by
  obtain ⟨e,he,hg⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr h) (Finsupp.weight wt)
  have hh : Finsupp.weight wt e=weightedTotalDegree wt P := hg.symm
  have hx : e ∈ (crest wt P).support := by
    rwa [mem_support_iff,crest,coeff_weightedHomogeneousComponent,ite_eq_left hh,←mem_support_iff]
  exact support_nonempty.mp ⟨e,hx⟩
theorem crest_coeff {e : σ →₀ ℕ}
    (h : Finsupp.weight wt e = weightedTotalDegree wt P + weightedTotalDegree wt Q) :
    (P*Q).coeff e=(crest wt P*crest wt Q).coeff e := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨x,y⟩ hxy
  simp only [crest,coeff_weightedHomogeneousComponent]
  replace hxy : x+y=e := mem_antidiagonal.mp hxy
  rw [← hxy,map_add] at h
  by_cases hp : P.coeff x=0
  · simp [hp]
  by_cases hq : Q.coeff y=0
  · simp [hq]
  have h₁ := le_weightedTotalDegree wt (mem_support_iff.mpr hp)
  have h₂ := le_weightedTotalDegree wt (mem_support_iff.mpr hq)
  rw [ite_eq_left (by omega : Finsupp.weight wt x=weightedTotalDegree wt P),
      ite_eq_left (by omega : Finsupp.weight wt y=weightedTotalDegree wt Q)]
theorem weight_mul (wt : σ → ℕ) (hp : P≠0) (hq : Q≠0) :
    weightedTotalDegree wt (P*Q)=weightedTotalDegree wt P+weightedTotalDegree wt Q := by
  refine le_antisymm (cap_equiv.mpr ((highest wt P).mul (highest wt Q))) ?_
  obtain ⟨e,he⟩ := support_nonempty.mpr (mul_ne_zero (crest_ne wt hp) (crest_ne wt hq))
  have h₁ : IsWeightedHomogeneous wt (crest wt P) (weightedTotalDegree wt P) :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have h₂ : IsWeightedHomogeneous wt (crest wt Q) (weightedTotalDegree wt Q) :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have hh := h₁.mul h₂ (mem_support_iff.mp he)
  have hd : e ∈ (P*Q).support := by rwa [mem_support_iff,crest_coeff hh,←mem_support_iff]
  exact hh ▸ le_weightedTotalDegree wt hd
end Koala73.Loom
end
end

end GroupLegacyPart069

section GroupLegacyPart070
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
local notation "R" => MvPolynomial σ k
variable {T : Finset ι} {v c : ι → k}
def dual (T : Finset ι) (v : ι → k) (x : ι) : k :=
  (∏ y ∈ T.erase x, (v x - v y))⁻¹
theorem dual_ne (hv : Function.Injective v) {x : ι} (_hx : x ∈ T) : dual T v x ≠ 0 := by
  apply inv_ne_zero
  exact prod_ne_zero_iff.mpr fun y hy ↦ sub_ne_zero.mpr
    (fun h ↦ (mem_erase.mp hy).1 (hv h).symm)
theorem zero_moment (hv : Function.Injective v) (hn : n+1 < T.card) :
    ∑ x ∈ T, dual T v x * v x^n = 0 := by
  have he := Lagrange.coeff_eq_sum (hv.injOn (s:=↑T)) (P:=Polynomial.X ^ n)
    (by rw [Polynomial.degree_X_pow];exact_mod_cast (by omega : n < T.card))
  rw [Polynomial.coeff_X_pow,ite_eq_right (by omega)] at he
  rw [he]
  apply sum_congr rfl
  intro x hx
  rw [Polynomial.eval_pow,Polynomial.eval_X,div_eq_mul_inv,mul_comm,dual]
def moment (T : Finset ι) (v : ι → k) (i j : ℕ) : k :=
  ∑ x ∈ T, dual T v x * (v x)⁻¹ ^ (i+1) * v x^j
theorem moment_zero (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (i j : ℕ) (hj : j ≤ T.card-1) (hi : i < j) : moment T v i j = 0 := by
  have ht : j - (i+1) + 1 < T.card := by omega
  rw [←zero_moment hv ht]
  unfold moment
  refine sum_congr rfl fun x hx => ?_
  rw [mul_assoc,inv_pow,mul_comm ((v x^(i+1))⁻¹),
    ←pow_sub₀ _ (hn x hx) (by omega : i+1 ≤ j)]
end Koala73.Window
end
end
end GroupLegacyPart070

section GroupLegacyPart071
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
local notation "R" => MvPolynomial σ k
variable {T : Finset ι} {v c : ι → k}
theorem decompose {α A : Type*} [Fintype α] [DecidableEq α] [CommRing A]
    (T : Finset ι) (U V : ι → α → A) :
    (Matrix.of fun i j ↦ ∑ x ∈ T, U x i * V x j).det =
      ∑ f ∈ Fintype.piFinset (fun _ : α ↦ T),
        (Matrix.of fun i j ↦ U (f j) i).det * ∏ j, V (f j) j := by
  simp only [det_apply', of_apply]
  simp_rw [prod_univ_sum (fun _ : α ↦ T) (fun j x ↦ U x _ * V x j), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [prod_mul_distrib,mul_assoc]
end Koala73.Window
end
end
end GroupLegacyPart071

noncomputable section
namespace Koala73.Filtration
variable {F : Type*} [Field F]
def jets (d : ℕ) (a : F) (f : Polynomial F) : Fin (d+1) → F :=
  fun i => (Polynomial.hasseDeriv i.val f).eval a
end Koala73.Filtration
end
