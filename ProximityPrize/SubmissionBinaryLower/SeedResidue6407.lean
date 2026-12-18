import ProximityPrize.SubmissionBinaryLower.GroupOfPrimaryContact
import Mathlib.Data.Finsupp.Basic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407SeedResidue
open Polynomial
open scoped BigOperators
set_option maxHeartbeats 800000
variable {K:Type*} [Field K]
/-- Keep the seed monomials in one residue class, retaining their exponents. -/
def residue (m r:ℕ) (p:K[X]):K[X]:=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n=> n % m=r))
@[simp] theorem coeff_residue (m r:ℕ) (p:K[X]) (j:ℕ):
  (residue m r p).coeff j=if j%m=r then p.coeff j else 0:=by
 rw [residue,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
@[simp] theorem residue_add (m r:ℕ) (p q:K[X]):
  residue m r (p+q)=residue m r p+residue m r q:=by
 ext j
 simp only [coeff_residue,coeff_add]
 split_ifs <;> simp
end ProximityPrize.SubmissionBinaryLower.B6407SeedResidue
