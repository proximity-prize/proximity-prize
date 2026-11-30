import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.Nat.Choose.Basic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

def triangle (n : ℕ) : ℕ := n*(n+1)/2

theorem two_triangle (n : ℕ) : 2*triangle n=n*(n+1) := by
  unfold triangle
  have even : 2∣n*(n+1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
  rw [mul_comm 2,Nat.div_mul_cancel even]



/-- Determinant part of a prefix-cluster budget. The matrices B and C are
bases of the constrained source and target lattices. The identity with an
integral matrix D records that the coefficient map sends source to target.
The source basis determinant needs only a unit factor after removing its
specified power of the uniformizer. -/
theorem lattice_budget_indices {R V : Type*} [CommRing R] [IsDomain R]
    [Fintype V] [DecidableEq V] (π : R) (pn : π≠0) (a b : ℕ)
    (S B C D : Matrix V V R) (u v : R) (hu : IsUnit u)
    (source : B.det=π^(a)*u)
    (target : C.det=π^(a+b)*v)
    (integral : S*B=C*D) :
    π^(b)∣S.det := by
  have eq := congrArg Matrix.det integral
  rw [Matrix.det_mul,Matrix.det_mul,source,target,pow_add] at eq
  have normalized : π^a*(S.det*u)=π^a*(π^b*(v*D.det)) := by
    calc
      _ = S.det*(π^a*u) := by ring
      _ = (π^a*π^b*v)*D.det := eq
      _ = _ := by ring
  have core := mul_left_cancel₀ (pow_ne_zero _ pn) normalized
  obtain ⟨unit,rfl⟩ := hu
  refine ⟨v*D.det*↑unit⁻¹,?_⟩
  calc
    S.det = (S.det*↑unit)*↑unit⁻¹ := by rw [mul_assoc,Units.mul_inv,mul_one]
    _ = _ := by rw [core]; ring



end ProximityPrize.SubmissionBinaryLower.B6407Prefix
