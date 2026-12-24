-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart083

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
universe u
open IsLocalRing
variable {F K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra.EssFiniteType ℤ F[X]] {p : ℕ}
local notation "ρ" => algebraMap F[X] L
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra F[X] A] [Algebra A L] [IsFractionRing A L] [IsScalarTower F[X] A L]
    [Algebra.EssFiniteType ℤ A]
local notation "φ" => algebraMap F[X] A
local notation "ι" => algebraMap A L
variable {D R : Derivation ℤ L L} {S : Finset F} {U G : F[X]}
def form {M : Type*} [CommRing M] (x y z : M) := C x + C y * X + C z * X^2
structure Frame (F : Type u) [Field F] [Algebra F[X] L] (D R : Derivation ℤ L L) : Prop where
  base : ∀ c : F, D ((algebraMap F[X] L) (C c)) = 0
  reg : ∀ c : F, ∃ c' : F, R ((algebraMap F[X] L) (C c)) = (algebraMap F[X] L) (C c')
  dx : D ((algebraMap F[X] L) X) = 1
  rx : R ((algebraMap F[X] L) X) = 0
def low (S : Finset F) (U : F[X]) (y a b : L) : L[X] :=
  form ((y - ρ U) * a) (ρ (nodes S) * b) (ρ (nodes S) * a)
def high (S : Finset F) (U : F[X]) (y a b c : L) : L[X] :=
  low S U y a b + C c * X^3
include K in
theorem branch [CharP F p] (h : SmallSplit K L p)
    (hn : G ≠ 0) (hd : G.natDegree < p) (he : residue A (φ G) = 0)
    (fr : Frame F D R) (hs : fixedSites R S U)
    (y a b c : L) (hb : b + a * D y = 0) (hc : c + a * R y = 0) :
    dominates A (low S U y a b) (high S U y a b c) := by
  letI : Algebra F A := ((φ).comp C).toAlgebra
  have : IsScalarTower F F[X] A := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨i,r,hi,hr,⟨s,hsx⟩,⟨t,hst⟩⟩ := pick_center (A:=A) hs
  have hdx : D (ρ X - ρ (C i)) = 1 := by rw [map_sub,fr.base,fr.dx,sub_zero]
  have hrx : R (ρ X - ρ (C i)) = 0 := by rw [map_sub,fr.rx,hi,sub_zero]
  obtain ⟨u,v,huv⟩ := local_gradient h hn hd he fr.base fr.reg fr.dx _ (y-ρ (C r)) hdx hrx
  rw [map_sub,hr,sub_zero,map_sub,fr.base,sub_zero] at huv
  have h1 : ρ X - ρ (C i) = ρ (nodes S) * ι s := by
    rw [← map_sub,IsScalarTower.algebraMap_apply F[X] A L,hsx,map_mul,
      ← IsScalarTower.algebraMap_apply]
  have h2 : y - ρ (C r) = y - ρ U + ρ (nodes S) * ι t := by
    rw [IsScalarTower.algebraMap_apply F[X] A L (nodes S),← map_mul,← hst,← IsScalarTower.algebraMap_apply,map_sub]
    ring
  rw [h1,h2] at huv
  apply triple (a := -u) (b := s*v) (d := -(t*u))
  rw [eq_neg_of_add_eq_zero_left hc,eq_neg_of_add_eq_zero_left hb,huv,
    map_neg,map_neg,map_mul,map_mul]
  ring
end Koala73.Polar
end
end
