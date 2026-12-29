import Mathlib.Data.Finsupp.Basic
import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedTailInterpolation6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uoI
open Polynomial
open scoped BigOperators
set_option maxHeartbeats 800000
variable {K:Type*} [Field K]
def residue (m r:ℕ) (p:K[X]):K[X]:=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n=> n % m=r))
@[simp] theorem coeff_residue (m r:ℕ) (p:K[X]) (j:ℕ):
  (residue m r p).coeff j=if j%m=r then p.coeff j else 0:=by
 rw[residue,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
@[simp] theorem residue_add (m r:ℕ) (p q:K[X]):
  residue m r (p+q)=residue m r p+residue m r q:=by
 ext j
 simp only[coeff_residue,coeff_add]
 split_ifs<;>simp
end ProximityPrize.SubmissionBinaryLower.uoI
section
namespace ProximityPrize.SubmissionBinaryLower.ucF
section
open Polynomial ubi ubw
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
local notation "PP" R => Polynomial (Polynomial R)
variable {K:Type*} [Field K] [CharP K 2]
end
section
open Polynomial ubi ubw ucq
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end
end ProximityPrize.SubmissionBinaryLower.ucF
namespace ProximityPrize.SubmissionBinaryLower.uBQw
section
open Polynomial ubi ubw ucq uoI ucV
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {K:Type*} [Field K] [CharP K 2]
local notation (priority := high) "X" => Polynomial.X
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubi ubw
open uoI BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 800000
variable {K:Type*} [Field K]
local notation (priority := high) "X" => Polynomial.X
local notation "F" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
end
section
open Polynomial ubi ucq uoI ucV BCHKSSubstitutionVanish
set_option maxHeartbeats 1000000
variable {K:Type*} [Field K] [CharP K 2]
local notation (priority := high) "X" => Polynomial.X
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubi ubw ucq ucz
open ubY uoI ucV BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end
end ProximityPrize.SubmissionBinaryLower.uBQw
namespace ProximityPrize.SubmissionBinaryLower.uc1
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ucK ucZ
open ubx (A ufs linePow udz)
open ueK uwO
open ujb
open scoped BigOperators Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def exceptions {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2/\exceptional f i
noncomputable def forced {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=3
noncomputable def charge {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 (exceptions f).card+3*(forced f).card
end ProximityPrize.SubmissionBinaryLower.uc1
section
namespace ProximityPrize.SubmissionBinaryLower.ucg
open utQ uwO
open scoped BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5600
end ProximityPrize.SubmissionBinaryLower.ucg
end
section
namespace ProximityPrize.SubmissionBinaryLower.ujF
open utQ
open scoped BigOperators
set_option maxHeartbeats 1500000
end ProximityPrize.SubmissionBinaryLower.ujF
end
end
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ucF ucq
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
variable {R F:Type*} [CommRing R] [IsDomain R]
 [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
private noncomputable abbrev loc:R→+*F:=algebraMap R F
noncomputable def changedOrdinate (r:F) (P:PP R):PP F:=
 Polynomial.Bivariate.swap (shift r (baseChange P))
private theorem uBOs {R:Type*} [CommRing R] (P:Polynomial (Polynomial R)) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
theorem u97 (r:F) (P:PP R) (J:ℕ):
  (changedOrdinate r P).natDegree<= J↔∀ k,((shift r (baseChange (F:=F) P)).coeff k).natDegree<= J:=by
 change (Polynomial.Bivariate.swap (shift r (baseChange (F:=F) P))).natDegree<= J↔_
 constructor
 .intro wt k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw[<-uBOs,coeff_eq_zero_of_natDegree_lt (wt.trans_lt hj),coeff_zero]
 .intro wt
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro k
  rw[uBOs,coeff_eq_zero_of_natDegree_lt ((wt k).trans_lt hj),coeff_zero]
private theorem uA3y:Function.Injective (loc (F:=F) (R:=R)):=IsFractionRing.injective _ _
theorem baseCoeff (P:PP R) (j:ℕ):(baseChange (F:=F) P).coeff j=(P.coeff j).map loc:=by
 simp[baseChange,coeff_map]
theorem uASA (P:PP R):(baseChange (F:=F) P).natDegree=P.natDegree:=
 natDegree_map_eq_of_injective (Polynomial.map_injective _ uA3y) _
theorem uAGo (r:F) (P G:PP R) (s J:ℕ)
  (lin:P.natDegree=1) (slG:G.natDegree<= s)
  (capF:(changedOrdinate r P).natDegree<=4) (capG:(changedOrdinate r G).natDegree<= J):
  (resultant P G 1 s).natDegree<= J+4*s:=by
 let f:=shift r (baseChange (F:=F) P)
 let g:=shift r (baseChange (F:=F) G)
 have fD:=(u97 r P 4).mp capF
 have gD:=(u97 r G J).mp capG
 have bound:(resultant f g 1 s).natDegree<= J+4*s:=by
  rw[unr]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have z:j<= s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a:=natDegree_pow_le_of_le j (fD 0)
  have b:=natDegree_pow_le_of_le (s-j) (fD 1)
  have c:=natDegree_mul_le (p:=g.coeff j) (q:=f.coeff 0^j)
  have d:=gD j
  change (f.coeff 0^j).natDegree<=_ at a
  change (f.coeff 1^(s-j)).natDegree<=_ at b
  change (g.coeff j).natDegree<=_ at d
  exact natDegree_mul_le.trans (by omega)
 have e:resultant f g 1 s=(resultant P G 1 s).map loc:=by
  change resultant (taylor (C r*X) (baseChange (F:=F) P)) (taylor (C r*X) (baseChange (F:=F) G)) 1 s=_
  rw[uAYR.uBNz _ _ _ _ _
   ((uASA (F:=F) P).trans lin) ((uASA (F:=F) G).le.trans slG)]
  exact resultant_map_map _ _ _ _ _
 rwa [e,natDegree_map_eq_of_injective uA3y] at bound
