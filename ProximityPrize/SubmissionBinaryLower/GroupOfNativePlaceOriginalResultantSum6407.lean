import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralPolarMassLocal6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.P0Profile6407

-- Source unit NativePlaceGeneralPoleDegree6407.lean
section UnitOfNativePlaceGeneralPoleDegree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407Table4NonK B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7400

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X

private noncomputable def polarSupport41 (u : FractionRing L[X]) : Finset L :=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset

private theorem polarSupport41_sum (u : FractionRing L[X]) (A : Finset L) (h : polarSupport41 u⊆A) :
    (∑ x∈A,ord x u)=spatialDegree u :=
  sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun e => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))

/-- Signed-degree version of the polynomiality of the low-site locator
to the fourth power times D_s·E/q. -/
theorem native_differentiated_pole_degree {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (Ds : nativeDifferentiatedProduct D q≠0) (cap : ∀ i,D.k i≤3)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000) :
    1048576+(D.n3:ℤ)+spatialDegree (rationalOdd (nativeBetaCoefficient D))≤
      spatialDegree (planeMap q*nativeShiftedQuotient S q r)+
        spatialDegree (nativeDifferentiatedProduct D q)+4*((D.n0+D.n1:ℕ):ℤ) := by
  let f := nativeDifferentiatedProduct D q
  let u := nativeShiftedQuotient S q r
  let w := f*u
  let g := ext w
  have un : u≠0 := native_shifted_quotient_nonzero S p0 q r q2 r2
  have wn : w≠0 := mul_ne_zero Ds un
  have On : rationalOdd (nativeBetaCoefficient D)≠0 :=
    fun z => Ds (by unfold nativeDifferentiatedProduct; rw [z,mul_zero,general_derivative_zero])
  let A := polarSupport41 g ∪ threePolarNodes D
  have row (x : L) (_ : x∈A) :
      threeSiteIndicator D x ≤ ord x g + 4*squarePolarAllowance D x := by
    have nn : 0≤ squarePolarAllowance D x := by
      unfold squarePolarAllowance
      split <;> omega
    unfold threeSiteIndicator
    by_cases hx : x∈threePolarNodes D
    · rw [if_pos hx]
      obtain ⟨i,hi,ix'⟩ := Finset.mem_map.mp hx
      have hk : D.k i=3 := (Finset.mem_filter.mp hi).2
      have ix : x=jK (BinaryIRSProfile.domain i) := ix'.symm
      have h := native_general_differentiated_place_three41 S p0 bn p q r qn p2 q2 r2 R T norm Ds i hk x ix
      change 1≤ ord x g at h
      omega
    · rw [if_neg hx]
      have h := native_general_differentiated_place S p0 bn p q r qn p2 q2 r2 R T norm Ds cap x
      change -4*squarePolarAllowance D x≤ ord x g at h
      omega
  have res := Finset.sum_le_sum row
  rw [sum_threeSiteIndicator_eq D cap A Finset.subset_union_right,
    Finset.sum_add_distrib,←Finset.mul_sum,polarSupport41_sum g A Finset.subset_union_left] at res
  have lo := sum_allowance_le D A
  rw [spatialDegree_extend jK _ wn] at res
  have deg : (D.n3:ℤ)≤ spatialDegree w+4*((D.n0+D.n1:ℕ):ℤ) := by omega
  have qDegree := native_nonsquare_q_degree bn q qn q2 width On
  rw [show spatialDegree w=spatialDegree f+spatialDegree u from spatialDegree_mul Ds un] at deg
  change 1048576+(D.n3:ℤ)+spatialDegree (rationalOdd (nativeBetaCoefficient D))≤
    spatialDegree (planeMap q*u)+spatialDegree f+4*((D.n0+D.n1:ℕ):ℤ)
  rw [spatialDegree_mul (nz _ qn) un,spatialDegree_algebraMap]
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceGeneralPoleDegree6407

-- Source unit NativePlaceOriginalResultantSum6407.lean
section UnitOfNativePlaceOriginalResultantSum6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open B6407Table4Common B6407Table4Common.KerD45Syzygy B6407Table4Common.KerD45Data B6407P0Profile
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 1000000

local notation "I" => BinaryIRSProfile.Index



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceOriginalResultantSum6407
