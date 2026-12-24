-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart202

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {D : F[X]} {α β : Polynomial (Polynomial F)} {v : Source F M E d H}
theorem gate_drop {R : Type*} [CommRing R] {A B v r U P : R[X]}
    (hb : B = U * P) (hu : IsUnit U) (hp : P.Monic) (hd : P.natDegree = w)
    (ha : IsCoprime P A) (hc : ∀ j, k*w ≤ j → v.coeff j = 0)
    (h : A^k*v = (-1:R[X])^k * (B^k*r)) : r = 0 := by
  rw [hb,mul_pow,mul_assoc (U^k)] at h
  have hi : P^k ∣ v := by
    apply (show IsCoprime (P^k) (A^k) from ha.pow).dvd_of_dvd_mul_left
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  have he : v = 0 := by
    by_contra hn
    obtain ⟨q,hq⟩ := hi
    have hnq : q ≠ 0 := by rintro rfl; simp [hq] at hn
    apply leadingCoeff_ne_zero.mpr hn
    rw [← coeff_natDegree]
    apply hc
    rw [hq,(hp.pow _).natDegree_mul' hnq,hp.natDegree_pow,hd]
    omega
  rw [he,mul_zero] at h
  have hh : P^k * r = 0 :=
    (hu.pow _).mul_right_eq_zero.mp (((isUnit_one.neg).pow _).mul_right_eq_zero.mp h.symm)
  by_contra hr
  exact (hp.pow _).mul_left_ne_zero hr (by rw [mul_comm];exact hh)
theorem gate_zero {R : Type*} [CommRing R] (φ : Bi →+* R[X]) {U P : R[X]}
    (hb : φ β = U * P) (hu : IsUnit U) (hp : P.Monic) (hd : P.natDegree = w)
    (ha : IsCoprime P (φ α))
    (hc : ∀ j, k*w ≤ j → (φ (rim v α β k)).coeff j = 0)
    (h : ∀ j < k, φ (mark v α β j) = 0) : φ (mark v α β k) = 0 :=
  gate_drop hb hu hp hd ha hc (mix_zero φ h)
end Koala73.Polar
end
end
