import ProximityPrize.SubmissionBinaryLower.BetaRegularPriceFailure6407
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelPureRegularPhysical
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6407NativeLabelAssembly B6407NativePlace
open B6407Table4Common B6407Table4K B6407GradedShear B6407ScaledShearPullback
open B6407GateOrdinary (count same_counts)
open B6401FactorBound (G_val)
open BetaKernel.Table BetaKernel.Table.pureRegular
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "Frc" => FractionRing K[X]

private theorem scalar_coord {D : KerD45Data} (s : KerD45Syzygy D) (kd : KerD45KData s)
    (q : K[X]) (rootK : Frc) (n : ℕ) (left : n≠0) (right : n<14) :
    physical s kd q rootK n=pureSquare.physicalBase D q rootK ∅ n := by
  have nope : ¬ ∃ i : Fin 49, tableSlot i=n := by
    rintro ⟨i,h⟩
    unfold tableSlot at h
    omega
  simp only [physical,withTableB,overlay,ite_eq_right left,dite_eq_right nope]

private theorem pure_unpaid_impossible {u₀ u₁ : I→K} {seed : ℕ} {f : Model u₀ u₁ seed}
    (window : ResidualWindow f) (gates : B6407SmallGateOrdinary.Geometry f)
    (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (tau : ℕ) (stable : (denominator (d.D.gj 2)).natDegree=tau)
    (s : KerD45Syzygy d.D) (p0 : s.P0=0) (bn : d.D.gj 1≠0)
    (pure : rationalDerivative (nativeBetaCoefficient d.D)=0)
    (totalUnpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D))
    (shearUnpaid : ¬AffinePassFor f tau false) : False := by
  obtain ⟨p,q,r,data,qn,m21,p2,q2,r2,_,_⟩ := low_representative_pure_square_rows d low gates s p0 bn pure
  let kd := mkKerD45KData s p0 m21
  let x := physical s kd q data.rootK
  have coord (n : ℕ) (a : n≠0) (b : n<14) :
      x n=pureSquare.physicalBase d.D q data.rootK ∅ n := scalar_coord _ _ _ _ _ a b
  have a : x 1=(d.D.W_F:ℚ) := by rw [coord 1 (by decide) (by decide),pureSquare.physicalBase]
  have b : x 3=(d.D.n0:ℚ) := by rw [coord 3 (by decide) (by decide),pureSquare.physicalBase]
  have c : x 4=(d.D.n1:ℚ) := by rw [coord 4 (by decide) (by decide),pureSquare.physicalBase]
  have e : x 5=(d.D.n3:ℚ) := by rw [coord 5 (by decide) (by decide),pureSquare.physicalBase]
  have exc : x 6=(B6407H16Total.nativeExceptional d.D:ℚ) := by
    rw [coord 6 (by decide) (by decide),pureSquare.physicalBase]
  have mark : x 9=0 := by
    rw [coord 9 (by decide) (by decide),pureSquare.physicalBase] <;> simp
  have tx : x 2=(tau:ℚ) := by rw [coord 2 (by decide) (by decide),pureSquare.physicalBase,stable]
  have t : x 8=(f.WF:ℚ)-5242874 := by rw [coord 8 (by decide) (by decide),pureSquare.physicalBase,d.weight]
  have total : TotalFailure x :=
    total_failure_of_encoded (by exact_mod_cast a) (by exact_mod_cast b) (by exact_mod_cast c)
      (by exact_mod_cast e) (by exact_mod_cast exc) totalUnpaid
  have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  obtain ⟨n₀,n₁,_,n₃⟩ := same_counts d cap
  have excEq := B6407H16Total.exceptional_eq_native d
  have sm : ShearFailure x :=
    shear_failure_of_unmarked (t:=(f.WF:ℤ)-5242874) (n₀:=count f.k 0) (n₁:=count f.k 1)
      (n₃:=count f.k 3) (E:=B6407H16Total.exceptionalCount f) (tau:=tau)
      (by push_cast; exact t) (by rw [←n₀]; exact_mod_cast b) (by rw [←n₁]; exact_mod_cast c)
      (by rw [←n₃]; exact_mod_cast e) (by rw [excEq]; exact_mod_cast exc)
      mark (by exact_mod_cast tx) (fun h => shearUnpaid ((regular_only_pass_iff f tau).mpr h))
  exact exclude_physical d low window gates derivativeGate s data p0 m21 bn qn p2 q2 r2 total sm

/-- Pays the entire stabilized family in the nonzero-middle pure-square
branch. Here the actual marked set is empty, so no combined marker ceiling
is required. -/
theorem pure_regular_payment {u₀ u₁ : I→K} {seed : ℕ} (hq : seed=1 ∨ seed=2)
    (f : Model u₀ u₁ seed) (window : ResidualWindow f)
    (gates : B6407SmallGateOrdinary.Geometry f) (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    {z : K} (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    (s : KerD45Syzygy d.D) (p0 : s.P0=0) (bn : d.D.gj 1≠0)
    (pure : rationalDerivative (nativeBetaCoefficient d.D)=0)
    (totalUnpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D)) :
    FamilyPayment u₀ u₁ seed S P Az (available f-500000000*seed-escapeReserve seed-denominatorReserve seed) := by
  by_cases pass : AffinePassFor f den.natDegree false
  · exact regular_only_payment hq f window S P Az native gap d low den red pass
  · exact (pure_unpaid_impossible window gates derivativeGate d low _ stable s p0 bn pure totalUnpaid pass).elim

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
