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

theorem residue_sum {J : Type*} (m r : ℕ) (s : Finset J) (f : J → K[X]) :
    residue m r (∑ i∈s,f i)=∑ i∈s,residue m r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,residue_add,ih,Finset.sum_insert hi]

theorem residue_natDegree (m r : ℕ) (p : K[X]) : (residue m r p).natDegree≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [coeff_eq_zero_of_natDegree_lt hi]

def Sparse (m : ℕ) (p : K[X]) : Prop :=
  ∀ j, j%m≠0 → p.coeff j=0

theorem sparse_mul (m : ℕ) {p q : K[X]} (hp : Sparse m p) (hq : Sparse m q) :
    Sparse m (p*q) := by
  intro j hj
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have eq := Finset.mem_antidiagonal.mp hab
  by_cases ha : ab.1%m=0
  · have hb : ab.2%m≠0 := by
      intro e
      apply hj
      rw [←eq,Nat.add_mod,ha,e]
      simp
    rw [hq _ hb,mul_zero]
  · rw [hp _ ha,zero_mul]

theorem residue_mul_sparse (m r : ℕ) {p : K[X]} (hp : Sparse m p) (q : K[X]) :
    residue m r (p*q)=p*residue m r q := by
  ext j
  rw [coeff_residue,coeff_mul,coeff_mul]
  by_cases hj : j%m=r
  · rw [if_pos hj]
    apply Finset.sum_congr rfl
    intro ab hab
    have eq := Finset.mem_antidiagonal.mp hab
    by_cases ha : ab.1%m=0
    · have hb : ab.2%m=r := by
        rw [←eq,Nat.add_mod,ha,zero_add,Nat.mod_mod] at hj
        exact hj
      rw [coeff_residue,if_pos hb]
    · rw [hp _ ha,zero_mul,zero_mul]
  · rw [if_neg hj]
    symm
    apply Finset.sum_eq_zero
    intro ab hab
    have eq := Finset.mem_antidiagonal.mp hab
    by_cases ha : ab.1%m=0
    · have hb : ab.2%m≠r := by
        intro e
        apply hj
        rw [←eq,Nat.add_mod,ha,zero_add,Nat.mod_mod,e]
      rw [coeff_residue,if_neg hb,mul_zero]
    · rw [hp _ ha,zero_mul]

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

theorem spatial_multiply (m r : ℕ) {p : Polynomial K[X]}
    (hp : ∀ j,Sparse m (p.coeff j)) (q : Polynomial K[X]) :
    spatial m r (p*q)=p*spatial m r q := by
  apply Polynomial.ext
  intro j
  simp only [coeff_spatial,coeff_mul,residue_sum]
  apply Finset.sum_congr rfl
  intro ab _
  exact residue_mul_sparse m r (hp _) _

theorem spatial_C_mul (m r : ℕ) {p : K[X]} (hp : Sparse m p) (q : Polynomial K[X]) :
    spatial m r (C p*q)=C p*spatial m r q := by
  apply Polynomial.ext
  intro j
  simp only [coeff_spatial,coeff_C_mul]
  exact residue_mul_sparse m r hp _

theorem spatial_translate (m r : ℕ) (x : K) (p : Polynomial K[X]) :
    spatial m r (p.comp (X+C (C x))) = (spatial m r p).comp (X+C (C x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp,hp,hq]
  | monomial j a =>
    rw [monomial_comp,spatial_monomial,monomial_comp,mul_comm (C a)]
    have eq : (X+C (C x) : Polynomial K[X])^j = ((X+C x : K[X])^j).map (C : K→+*K[X]) := by simp
    rw [spatial_multiply]
    · rw [show spatial m r (C a)=C (residue m r a) by simpa only [monomial_zero_left] using spatial_monomial m r 0 a]
      exact mul_comm _ _
    · rw [eq]
      intro i l hl
      rw [coeff_map]
      have hn : l≠0 := by intro h; exact hl (by simp [h])
      exact coeff_C_ne_zero hn

end ProximityPrize.SubmissionBinaryLower.B6407SeedResidue
