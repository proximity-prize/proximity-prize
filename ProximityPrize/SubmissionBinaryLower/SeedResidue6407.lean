import ProximityPrize.SubmissionBinaryLower.GroupOfPrimaryContact
import Mathlib.Data.Finsupp.Basic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SeedResidue
open Polynomial
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type*} [Field K]

/-- Keep the seed monomials in one residue class, retaining their exponents. -/
def residue (m r : ℕ) (p : K[X]) : K[X] :=
  AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n => n % m=r))

@[simp] theorem coeff_residue (m r : ℕ) (p : K[X]) (j : ℕ) :
    (residue m r p).coeff j=if j%m=r then p.coeff j else 0 := by
  rw [residue,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]

@[simp] theorem residue_zero (m r : ℕ) : residue m r (0 : K[X])=0 := by
  ext j
  simp

@[simp] theorem residue_add (m r : ℕ) (p q : K[X]) :
    residue m r (p+q)=residue m r p+residue m r q := by
  ext j
  simp only [coeff_residue,coeff_add]
  split_ifs <;> simp



def Sparse (m : ℕ) (p : K[X]) : Prop :=
  ∀ j, j%m≠0 → p.coeff j=0



/-- Apply an additive coefficient map to a polynomial without substituting its variable. -/
noncomputable def onCoeffs {R : Type*} [Semiring R] (f : R→+R) (p : R[X]) : R[X] :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f (map_zero f) p.coeff)

@[simp] theorem coeff_onCoeffs {R : Type*} [Semiring R] (f : R→+R) (p : R[X]) (j : ℕ) :
    (onCoeffs f p).coeff j=f (p.coeff j) := by
  rw [onCoeffs,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.mapRange_apply]

@[simp] theorem onCoeffs_add {R : Type*} [Semiring R] (f : R→+R) (p q : R[X]) :
    onCoeffs f (p+q)=onCoeffs f p+onCoeffs f q := by
  ext j
  simp

@[simp] theorem onCoeffs_monomial {R : Type*} [Semiring R] (f : R→+R) (j : ℕ) (p : R) :
    onCoeffs f (monomial j p)=monomial j (f p) := by
  ext i
  by_cases h : j=i <;> simp [coeff_monomial,h]

noncomputable def seedMap (m r : ℕ) : K[X]→+K[X] :=
  { toFun:=residue m r, map_zero':=residue_zero m r, map_add':=residue_add m r }

noncomputable def spatial (m r : ℕ) (p : Polynomial K[X]) : Polynomial K[X] :=
  onCoeffs (seedMap m r) p

@[simp] theorem coeff_spatial (m r : ℕ) (p : Polynomial K[X]) (j : ℕ) :
    (spatial m r p).coeff j=residue m r (p.coeff j) := coeff_onCoeffs (seedMap m r) p j

@[simp] theorem spatial_add (m r : ℕ) (p q : Polynomial K[X]) :
    spatial m r (p+q)=spatial m r p+spatial m r q := onCoeffs_add _ _ _

@[simp] theorem spatial_monomial (m r j : ℕ) (p : K[X]) :
    spatial m r (monomial j p)=monomial j (residue m r p) := onCoeffs_monomial (seedMap m r) j p




end ProximityPrize.SubmissionBinaryLower.B6407SeedResidue
