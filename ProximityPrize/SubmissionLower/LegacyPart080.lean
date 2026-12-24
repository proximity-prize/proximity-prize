-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart079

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
variable {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] {p : ℕ}
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra F[X] A] [Algebra A L] [IsFractionRing A L] [IsScalarTower F[X] A L]
    [Algebra F A] [IsScalarTower F F[X] A] [Algebra F (IsLocalRing.ResidueField A)]
    [IsScalarTower F A (IsLocalRing.ResidueField A)]
open IsLocalRing
variable {G : F[X]} [CharP F p]
include K L in
theorem simple_point (h : SmallSplit K L p)
    (hn : G ≠ 0) (hd : G.natDegree < p)
    (he : residue A (algebraMap F[X] A G) = 0) : residueSimple F A := by
  have : Algebra.IsSeparable F (ResidueField A) :=
    split_safe (ground_safe K L hn hd he) h
  exact simple_of_sep
variable [Algebra.EssFiniteType ℤ A]
variable {D R : Derivation ℤ L L}
local notation "ι" => algebraMap A L
local notation "ι₁" => algebraMap F[X] L
include K in
theorem local_gradient (h : SmallSplit K L p)
    (hn : G ≠ 0) (hd : G.natDegree < p)
    (he : residue A (algebraMap F[X] A G) = 0)
    (hbase : ∀ c : F, D (ι₁ (C c)) = 0)
    (hreg : ∀ c : F, ∃ c' : F, R (ι₁ (C c)) = ι₁ (C c'))
    (hx : D (ι₁ X) = 1) (x y : L) (hdx : D x = 1) (hz : R x = 0) :
    ∃ u v : A, R y = y * ι u + x * D y * ι v := by
  have eq (c : F) : ι (algebraMap F A c) = ι₁ (C c) := by
    rw [IsScalarTower.algebraMap_apply F F[X] A,
        IsScalarTower.algebraMap_apply F[X] A L]
    rfl
  have hc (c : F) : D (ι (algebraMap F A c)) = 0 := by rw [eq,hbase]
  have hr (c : F) : R (ι (algebraMap F A c)) ∈ (ι).range := by
    obtain ⟨e,h'⟩ := hreg c
    rw [eq,h',← eq]
    exact RingHom.mem_range.mpr ⟨_,rfl⟩
  rw [IsScalarTower.algebraMap_apply F[X] A L] at hx
  exact tangent hc hr (simple_point h hn hd he) hx x y hdx hz
end Koala73.Polar
end
end
