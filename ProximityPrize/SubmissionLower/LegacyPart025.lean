-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart024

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
variable {A B : Type*} [CommRing A] [CommRing B] {τ : Type*}
  {w : σ → ℕ} {v : τ → ℕ} {n m : ℕ} {p : MvPolynomial σ A}
theorem WeightCap.decrease (h : WeightCap w n p) (v : σ → ℕ) (hv : ∀ i, v i ≤ w i)
    [Fintype σ] : WeightCap v n p := by
  intro a ha
  refine le_trans ?_ (h a ha)
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hv i)
theorem WeightCap.scale (h : WeightCap w n p) (c : ℕ)
    [Fintype σ] : WeightCap (fun i => c * w i) (c*n) p := by
  intro a ha
  refine le_trans ?_ (Nat.mul_le_mul_left c (h a ha))
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,mul_sum]
  exact sum_le_sum fun i _ => by simp only [smul_eq_mul]; exact le_of_eq (by ring)
theorem WeightCap.of_total {p : MvPolynomial σ A} (h : p.totalDegree ≤ n) :
    WeightCap (fun _ => 1) n p := by
  intro a ha
  rw [←Finsupp.degree_eq_weight_one]
  exact (le_totalDegree ha).trans h
theorem WeightCap.prod {f : τ → MvPolynomial σ A} {g : τ → ℕ} {S : Finset τ}
    (h : ∀ i ∈ S, WeightCap w (g i) (f i)) :
    WeightCap w (∑ i ∈ S, g i) (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; exact one
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
theorem WeightCap.term [Fintype σ]
    (φ : MvPolynomial σ A →+* MvPolynomial τ B) {a : σ →₀ ℕ} {c : A}
    (hc : WeightCap v n (φ (C c))) (hvar : ∀ i, WeightCap v (w i) (φ (X i))) :
    WeightCap v (n + Finsupp.weight w a) (φ (monomial a c)) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,Finsupp.weight_eq_sum]
  refine hc.mul (WeightCap.prod (fun i _ => ?_))
  rw [map_pow]
  exact (hvar i).pow _
theorem WeightCap.substitute [Fintype σ]
    (h : WeightCap w n p) (φ : MvPolynomial σ A →+* MvPolynomial τ B)
    (hc : ∀ c, WeightCap v 0 (φ (C c))) (hvar : ∀ i, WeightCap v (w i) (φ (X i))) :
    WeightCap v n (φ p) := by
  rw [as_sum p,map_sum]
  refine WeightCap.sum fun i hi => (WeightCap.term _ (hc _) hvar).mono ?_
  rw [zero_add]
  exact h i hi
theorem WeightCap.power [Fintype σ] {a t : σ → ℕ} {p : R}
    (h : WeightCap (fun i => t i * a i) n p) (c : σ → k) :
    WeightCap a n (pull t c p) := by
  refine h.substitute (pull t c).toRingHom (fun r => ?_) (fun i => ?_)
  · change WeightCap a 0 (pull t c (C r))
    rw [show pull t c (C r) = C r from (pull t c).commutes _]
    exact WeightCap.const _
  · change WeightCap a _ (pull t c (X i))
    rw [pull,aeval_X]
    exact ((WeightCap.const _).mono (Nat.zero_le _)).add ((WeightCap.var _).pow _)
end Koala73.Geometry
end
end
