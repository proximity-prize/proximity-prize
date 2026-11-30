import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleNative6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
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
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774) :
    1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))≤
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
  let T₀ := (ratModel g).denom.roots.toFinset
  have est (x : L) (_ : x∈T₀) :
      ((-ord x g).toNat:ℤ)≤4*squarePolarAllowance D x := by
    have h := native_general_differentiated_place S p0 bn p q r qn p2 q2 r2 R T norm Ds cap x
    change -4*squarePolarAllowance D x≤ord x g at h
    have nn : 0≤squarePolarAllowance D x := by
      unfold squarePolarAllowance
      split <;> omega
    omega
  have d := Finset.sum_le_sum (s:=T₀) est
  rw [←Nat.cast_sum,sum_neg_ord_eq_denom_degree g T₀ Finset.Subset.rfl,←Finset.mul_sum] at d
  have s := sum_allowance_le D T₀
  have deg : -4*((D.n0+D.n1:ℕ):ℤ)≤spatialDegree w := by
    rw [←spatialDegree_extend jK w wn]
    change _≤((ratModel g).num.natDegree:ℤ)-(ratModel g).denom.natDegree
    have nonneg : 0≤((ratModel g).num.natDegree:ℤ) := by positivity
    omega
  have qDegree := native_nonsquare_q_degree bn q qn q2 width On
  rw [show spatialDegree w=spatialDegree f+spatialDegree u from spatialDegree_mul Ds un] at deg
  change 1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))≤
    spatialDegree (planeMap q*u)+spatialDegree f+4*((D.n0+D.n1:ℕ):ℤ)
  rw [spatialDegree_mul (nz _ qn) un,spatialDegree_algebraMap]
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
