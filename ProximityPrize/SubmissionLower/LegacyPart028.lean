-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart027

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
open scoped Polynomial
local notation "Poly" => MvPolynomial σ (Polynomial k)
variable [Fintype σ] {w : σ → ℕ} {n m j : ℕ}
structure Motion (w : σ → ℕ) (n : ℕ) (k : Type*) [Field k] where
  base : MvPolynomial σ (Polynomial k)
  drift : MvPolynomial σ (Polynomial k)
  vector : σ → MvPolynomial σ (Polynomial k)
  low : WeightCap w n base
  low' : WeightCap w n drift
  steps : ∀ i, WeightCap w (w i+n) (vector i)
namespace Motion
variable (V : Motion w n k) {x : σ → (Polynomial k)}
structure Path (x : σ → (Polynomial k)) : Prop where
  deriv : eval x V.drift = Polynomial.derivative (eval x V.base)
  track : ∀ i, eval x (V.vector i) = eval x V.base * Polynomial.derivative (x i)
def run (p : Poly) : Poly := dotC p * V.base + ∑ i, pderiv i p * V.vector i
theorem run_bound {p : Poly} (hp : WeightCap w m p) :
    WeightCap w (m+n) (V.run p) :=
  ((hp.via (dotC_support p)).mul V.low).add
    (WeightCap.sum (fun i _ => hp.pd_mul i (V.steps i)))
theorem run_apply (hx : V.Path x) (p : Poly) :
    eval x (V.run p) = eval x V.base * Polynomial.derivative (eval x p) := by
  let v := fun i => (C (Polynomial.derivative (x i)) : Poly)
  have he := along_eval v x (by simp [v]) p
  rw [←he,run,along,map_add,map_add,map_mul,mul_add,mul_comm _ (eval x (dotC p)),
    map_sum,map_sum,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_mul,hx.track]
  simp only [v,eval_C]
  ring
def follow (p : Poly) : ℕ → Poly
  | 0 => p
  | j+1 => V.run (follow p j) - C (j : (Polynomial k)) * V.drift * follow p j
theorem follow_bound {p : Poly} (hp : WeightCap w m p) (j : ℕ) :
    WeightCap w (m+j*n) (V.follow p j) := by
  induction j with
  | zero => simpa [follow] using hp
  | succ j ih =>
    rw [follow,Nat.succ_mul j,←add_assoc]
    exact (V.run_bound ih).sub (((V.low'.scal _).mul ih).mono (by omega))
theorem remove_power (b y : (Polynomial k)) (j : ℕ) :
    b * Polynomial.derivative (b^j * y) - j * Polynomial.derivative b * (b^j * y) =
      b^(j+1) * Polynomial.derivative y := by
  rw [Polynomial.derivative_mul,Polynomial.derivative_pow]
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one, map_natCast, pow_succ _ (j+1),pow_succ _ j]
    ring
theorem follow_apply (hx : V.Path x) (p : Poly) (j : ℕ) :
    eval x (V.follow p j) = eval x V.base ^ j * Polynomial.derivative^[j] (eval x p) := by
  induction j with
  | zero => simp [follow]
  | succ j ih =>
    rw [follow,map_sub,map_mul,map_mul,eval_C,hx.deriv,V.run_apply hx,ih,
      Function.iterate_succ_apply',remove_power]
end Motion
end Koala73.Geometry
end
end
