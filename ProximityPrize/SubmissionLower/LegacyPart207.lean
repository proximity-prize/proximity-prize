-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart206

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
abbrev SliceRing (D : F[X]) := F[X] ⧸ Ideal.span {D}
def trimBy (D : F[X]) : Bi →+* (SliceRing D)[X] :=
  (Polynomial.mapRingHom (Ideal.Quotient.mk (Ideal.span {D}))).comp Bivariate.swap.toRingEquiv.toRingHom
theorem trimBy_at {i : ℕ} :
    (trimBy D α).coeff i = 0 ↔ D ∣ (Bivariate.swap α).coeff i := by
  change ((Bivariate.swap α).map _).coeff i = 0 ↔ _
  rw [coeff_map,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
theorem trimBy_iff :
    trimBy D α = 0 ↔ D.map C ∣ α := by
  constructor
  · intro h
    have hh : C D ∣ Bivariate.swap α := by
      rw [C_dvd_iff_dvd_coeff]
      intro j
      apply trimBy_at.mp
      rw [h,coeff_zero]
    have hu := _root_.map_dvd Bivariate.swap hh
    rw [Bivariate.swap_C] at hu
    exact (Bivariate.swap.symm_apply_apply α) ▸ hu
  intro h
  rw [← Bivariate.swap_C] at h
  have hd := _root_.map_dvd Bivariate.swap.symm h
  rw [AlgEquiv.symm_apply_apply] at hd
  apply Polynomial.ext_iff.mpr
  intro j
  rw [coeff_zero,trimBy_at]
  rw [C_dvd_iff_dvd_coeff] at hd
  exact hd j
theorem trimBy_wire (h A B : F[X]) (w : ℕ) :
    trimBy h (wire w A B) =
      C (Ideal.Quotient.mk (Ideal.span {h}) A) + Polynomial.X^w*C (Ideal.Quotient.mk (Ideal.span {h}) B) := by
  change (Bivariate.swap (wire w A B)).map _ = _
  rw [wire,← Bivariate.swap_C,← Bivariate.swap_C,map_add,map_mul,
    Bivariate.swap_C (Polynomial.X^w)]
  simp only [Polynomial.map_pow, Polynomial.map_add,Polynomial.map_mul,map_X,map_C,
    show ∀ q : Bi, Bivariate.swap (Bivariate.swap q) = q from fun q =>
      Bivariate.swap.symm_apply_apply q]
theorem trimBy_unit {V : F[X]} (h : IsCoprime D V) (r : ℕ) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {D^r}) V) := by
  have hi := (show IsCoprime (D^r) V from h.pow_left).map (Ideal.Quotient.mk (Ideal.span {D^r}))
  rwa [Ideal.Quotient.mk_singleton_self,isCoprime_zero_left] at hi
end Koala73.Polar
end
end
