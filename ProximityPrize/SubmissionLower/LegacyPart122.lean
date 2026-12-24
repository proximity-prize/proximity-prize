-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart121

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Square
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
variable {a d e H n : ℕ} {s : Finset F}
local notation "Bi" => Polynomial (Polynomial F)
variable {R S : Polynomial (Polynomial F)}
theorem transpose (R : Bi) (i j : ℕ) :
    ((Bivariate.swap R).coeff j).coeff i = (R.coeff i).coeff j := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
  | monomial n f =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow]
    by_cases h : i = n
    · simp [h]
    · simp [h,coeff_monomial_of_ne]
theorem narrow_iff : narrow R H ↔ (Bivariate.swap R).natDegree ≤ H := by
  simp only [narrow,natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j hj
    ext i
    rw [transpose,coeff_zero,h i j hj]
  intro h i j hj
  rw [← transpose,h j hj,coeff_zero]
theorem narrow.factor (hn : R ≠ 0) (h : narrow R H) (hd : S ∣ R) : narrow S H := by
  rw [narrow_iff] at h ⊢
  apply le_trans _ h
  apply natDegree_le_of_dvd (map_dvd Bivariate.swap hd)
  exact (map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr hn
theorem narrow.pow (h : narrow R H) (m : ℕ) : narrow (R^m) (m*H) := by
  rw [narrow_iff] at h ⊢
  rw [map_pow,natDegree_pow]
  exact Nat.mul_le_mul_left _ h
theorem narrow.mono (hR : narrow R H) (h : H ≤ n) : narrow R n :=
  fun i => (hR i).trans h
theorem narrow.const (f : F[X]) (h : f.natDegree ≤ H) : narrow (C f) H := by
  rw [narrow_iff,Bivariate.swap_C]
  exact natDegree_map_le.trans h
theorem narrow.few (hn : R ≠ 0) (h : narrow R H) (s : Finset F) :
    (s.filter fun z => R.map (evalRingHom z) = 0).card ≤ H :=
  le_of_not_gt fun hc => hn (h.zero hc fun z hz => (mem_filter.mp hz).2)
end Koala73.Square
end
end
