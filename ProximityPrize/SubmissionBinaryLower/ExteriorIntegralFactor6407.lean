import ProximityPrize.SubmissionBinaryLower.MixedRegularTests6407
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative

open Polynomial B6401ContactKerD B6407MixedRegular
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
variable {K : Type} [Field K]

private theorem common_degree_zero {R : Type*} [CommRing R] [IsDomain R]
    (p q d : R[X]) (m n : ℕ) (hp : p.natDegree≤m) (hq : q.natDegree≤n)
    (pos : m≠0 ∨ n≠0) (rn : resultant p q m n≠0) (dp : d∣p) (dq : d∣q) :
    d.natDegree=0 := by
  obtain ⟨u,v,_,_,b⟩ := exists_mul_add_mul_eq_C_resultant p q hp hq pos
  have h : d∣C (resultant p q m n) := by
    rw [←b]
    exact dvd_add (dvd_mul_of_dvd_left dp _) (dvd_mul_of_dvd_left dq _)
  have e := natDegree_le_of_dvd h (C_ne_zero.mpr rn)
  simpa using e

private theorem map_resultant_nonzero {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (inj : Function.Injective f) (p q : R[X]) (m n : ℕ)
    (v : resultant p q m n≠0) : resultant (p.map f) (q.map f) m n≠0 := by
  rw [resultant_map_map]
  exact fun h => v (inj (h.trans (map_zero f).symm))

/-- The slope-linear factor remains irreducible in the algebraic closure.
A possible common spatial root of its coefficients would give a common
minimal polynomial divisor over the original field. -/
theorem extension_irreducible {L : Type} [Field L] [Algebra K L] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L] (F : ContactPoly K) (native : Irreducible F)
    (slope : F.natDegree=1) (f0 : (F.coeff 0).natDegree≤5) (f1 : (F.coeff 1).natDegree≤4)
    (res : resultant (F.coeff 0) (F.coeff 1) 5 4≠0) :
    Irreducible (mapCPoly (algebraMap K L) F) := by
  let ι : K→+*L := algebraMap K L
  let G := mapCPoly ι F
  have ιinj : Function.Injective ι := ι.injective
  have gs : G.natDegree=1 := (mapCPoly_slope ι ιinj F).trans slope
  have g0 : (G.coeff 0).natDegree≤5 := (mapCPoly_coeff_degree ι ιinj F 0).le.trans f0
  have g1 : (G.coeff 1).natDegree≤4 := (mapCPoly_coeff_degree ι ιinj F 1).le.trans f1
  let R := resultant (G.coeff 0) (G.coeff 1) 5 4
  have gm (j : ℕ) : G.coeff j=(F.coeff j).map (mapRingHom ι) := by
    simp [G,mapCPoly,coeff_map]
  have rn : R≠0 := by
    change resultant (G.coeff 0) (G.coeff 1) 5 4≠0
    rw [gm,gm]
    exact map_resultant_nonzero (mapRingHom ι) (Polynomial.map_injective ι ιinj) _ _ 5 4 res
  have Gp : G.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro d hd
    have all := (C_dvd_iff_dvd_coeff d G).mp hd
    have d0 : d.natDegree=0 :=
      common_degree_zero (G.coeff 0) (G.coeff 1) d 5 4 g0 g1 (by decide) rn (all 0) (all 1)
    let e := d.coeff 0
    have de : d=C e := eq_C_of_natDegree_eq_zero d0
    rw [de]
    apply isUnit_C.mpr
    by_contra en
    have pos : e.degree≠0 := by
      intro dz
      have hz : e.natDegree=0 := natDegree_eq_of_degree_eq_some dz
      have ne : e≠0 := by
        intro z
        rw [z,degree_zero] at dz
        exact (by decide : (⊥:WithBot ℕ)≠0) dz
      have v : e.coeff 0≠0 := by
        intro q
        exact ne ((eq_C_of_natDegree_eq_zero hz).trans (q ▸ C_0))
      exact en ((eq_C_of_natDegree_eq_zero hz).symm ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr v))
    obtain ⟨ξ,root⟩ := IsAlgClosed.exists_root e pos
    have hev (j k : ℕ) : (((F.coeff j).coeff k).map ι).eval ξ=0 := by
      have h := all j
      rw [de,C_dvd_iff_dvd_coeff,gm] at h
      have hk := h k
      rw [coeff_map] at hk
      obtain ⟨q,equal⟩ := hk
      change (((F.coeff j).coeff k).map ι)=e*q at equal
      rw [equal,eval_mul,show e.eval ξ=0 from root,zero_mul]
    let p := minpoly K ξ
    have pn : ¬IsUnit p := (minpoly.irreducible (Algebra.IsIntegral.isIntegral ξ)).not_isUnit
    have pd : C (C p : BiPoly K)∣F := by
      rw [C_dvd_iff_dvd_coeff]
      intro j
      rw [C_dvd_iff_dvd_coeff]
      intro k
      apply minpoly.dvd K ξ
      simpa only [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map] using hev j k
    have unit := isPrimitive_iff_isUnit_of_C_dvd.mp (native.isPrimitive (by omega)) _ pd
    exact pn (isUnit_C.mp unit)
  let φ : BiPoly L→+*FractionRing (BiPoly L) := algebraMap _ _
  have gd : (G.map φ).natDegree=1 :=
    (natDegree_map_eq_of_injective (IsFractionRing.injective _ _) _).trans gs
  have gi : Irreducible (G.map φ) := by
    apply irreducible_of_degree_eq_one
    have nz : G.map φ≠0 := by
      intro h
      rw [h,natDegree_zero] at gd
      exact (by decide : (0:ℕ)≠1) gd
    rw [degree_eq_natDegree nz,gd]
    rfl
  exact Gp.irreducible_iff_irreducible_map_fraction_map.mpr gi

theorem closure_irreducible (F : ContactPoly K) (native : Irreducible F)
    (slope : F.natDegree=1) (f0 : (F.coeff 0).natDegree≤5) (f1 : (F.coeff 1).natDegree≤4)
    (res : resultant (F.coeff 0) (F.coeff 1) 5 4≠0) :
    Irreducible (mapCPoly (algebraMap K (AlgebraicClosure K)) F) :=
  extension_irreducible F native slope f0 f1 res

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
