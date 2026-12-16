import ProximityPrize.SubmissionLower.ThinDef
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2

noncomputable section

open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock otherBlock
  seedWeight)
open K1_14_1_7 (Seed SeedFrac Exponent residue SimplePoles Parameter GenericField
  specialPoint genericPoint liftAt RegularDeformation SeedWindow seedWindow_read
  specialization_rank_le)
open P0_10_1_1 (regular_deformation)
open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (canonical_C canonical_X canonical_support probe grade_probe_iff)
open scoped Polynomial BigOperators
open Oct86
namespace Thin
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]

def lift (φ : JetPolys2 (SeedFrac F) →ₐ[F] R) : SeedFrac F →+* R :=
  φ.toRingHom.comp (MvPolynomial.C.comp Polynomial.C)

def tau (φ : JetPolys2 (SeedFrac F) →ₐ[F] R) : R :=
  φ (MvPolynomial.C Polynomial.X)

def coord0 (F : Type) [Field F] (side : Fin 2) : SeedFrac F :=
  algebraMap (Seed F) (SeedFrac F) (MvPolynomial.X side)

def coord (φ : JetPolys2 (SeedFrac F) →ₐ[F] R) (side : Fin 2) : R :=
  lift φ (coord0 F side)

theorem lift_alg (φ : JetPolys2 (SeedFrac F) →ₐ[F] R) (a : F) :
    lift φ (algebraMap F (SeedFrac F) a) = algebraMap F R a := φ.commutes a

theorem mono_seed (α : F) (z : SeedFrac F) (f : Seed F) :
    canonical (Polynomial.X : Polynomial (SeedFrac F)) (centered2 α z
       (MvPolynomial.C (Polynomial.C f))) =
      MvPolynomial.C (Polynomial.C (algebraMap (Seed F) (SeedFrac F) f)) := by
  simp only [centered2, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    Polynomial.coe_mapRingHom, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, Polynomial.taylorAlgHom_apply, Polynomial.taylor_C, canonical_C]

def norm (φ : JetPolys2 (SeedFrac F) →ₐ[F] R) (α : F) (z : SeedFrac F) :
    TrueSource2 F →ₐ[F] R where
  toRingHom := (φ.toRingHom.comp (canonical Polynomial.X)).comp (centered2 α z)
  commutes' a := by
    change φ (canonical _ (centered2 α z
      (MvPolynomial.C (Polynomial.C (MvPolynomial.C a))))) = _
    rw [mono_seed, ← lift_alg φ a,
        IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F) a]
    rfl

variable (φ : JetPolys2 (SeedFrac F) →ₐ[F] R) (α : F) (z : SeedFrac F)

theorem norm_seed (s : Fin 2) :
    norm φ α z (MvPolynomial.C (Polynomial.C (MvPolynomial.X s))) = coord φ s := by
  change φ (canonical _ (centered2 α z _)) = _
  rw [mono_seed]
  rfl

theorem norm_time :
    norm φ α z (MvPolynomial.C Polynomial.X) = tau φ + algebraMap F R α := by
  change φ (canonical _ (centered2 α z _)) = _
  simp only [centered2, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    Polynomial.coe_mapRingHom, Polynomial.map_X, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, Polynomial.taylorAlgHom_apply, Polynomial.taylor_X, canonical_C,
    map_add]
  rw [← lift_alg φ α]
  rfl

theorem norm_zero :
    norm φ α z (MvPolynomial.X 0) = lift φ z + tau φ * φ (MvPolynomial.X 0) := by
  change φ (canonical _ (centered2 α z _)) = _
  rw [centered2, MvPolynomial.eval₂Hom_X']
  change φ (canonical _ (MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C z))) = _
  rw [map_add, canonical_X, canonical_C,
    show canonicalJet (Polynomial.X : Polynomial (SeedFrac F)) 0 =
     MvPolynomial.C Polynomial.X * MvPolynomial.X 0 from rfl, map_add, map_mul, add_comm]
  rfl

theorem norm_one :
    norm φ α z (MvPolynomial.X 1) = φ (MvPolynomial.X 0) + tau φ * φ (MvPolynomial.X 1) := by
  change φ (canonical _ (centered2 α z _)) = _
  rw [centered2, MvPolynomial.eval₂Hom_X']
  change φ (canonical _ (MvPolynomial.X 1)) = _
  rw [canonical_X]
  change φ (MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1) = _
  rw [map_add, map_mul]
  rfl

theorem norm_two :
    norm φ α z (MvPolynomial.X 2) = φ (MvPolynomial.X 1) + tau φ * φ (MvPolynomial.X 2) := by
  change φ (canonical _ (centered2 α z _)) = _
  rw [centered2, MvPolynomial.eval₂Hom_X']
  change φ (canonical _ (MvPolynomial.X 2)) = _
  rw [canonical_X]
  change φ (MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2) = _
  rw [map_add, map_mul]
  rfl

end Thin
end
end Koala6971.Order2
