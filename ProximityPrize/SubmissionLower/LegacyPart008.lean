-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart007
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {p q : MvPolynomial σ k} {x c : σ → k} {w : σ → ℕ} {n : ℕ}
theorem partial_around (i : σ) (p : R) (x : σ → k) :
    pderiv i (around x p) = around x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [around]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,pderiv_mul,hp,pderiv_mul,map_add,map_mul,map_mul]
    by_cases h : j = i
    · subst j; simp [around]
    · simp [around,pderiv_X_of_ne h]
theorem partial_thick (i : σ) (hp : p ∈ thick x (n+1)) :
    pderiv i p ∈ thick x n := by
  rw [in_thick]
  intro a ha
  rw [←partial_around,coeff_pderiv,in_thick.mp hp _ (by
    rw [map_add,Finsupp.degree_single]; omega),zero_mul]
theorem partial_degree (i : σ) (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  obtain ⟨a,ha⟩ := support_nonempty.mpr hp
  have hb (a) (ha : a ∈ (pderiv i p).support) : Finsupp.degree a + 1 ≤ p.totalDegree := by
    have he : a + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff]
      exact left_ne_zero_of_mul (by rw [←coeff_pderiv]; exact mem_support_iff.mp ha)
    have he' : Finsupp.degree (a + Finsupp.single i 1) ≤ p.totalDegree := le_totalDegree he
    rwa [map_add,Finsupp.degree_single] at he'
  have hh : (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
    rw [totalDegree,Finset.sup_le_iff]
    intro u hu
    change Finsupp.degree u ≤ _
    have := hb u hu
    omega
  have := hb a ha
  omega
theorem pow_degree (hp : p ≠ 0) (n : ℕ) : (p^n).totalDegree = n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ hp) hp,ih,Nat.succ_mul]
end Koala73.Geometry
end
end
