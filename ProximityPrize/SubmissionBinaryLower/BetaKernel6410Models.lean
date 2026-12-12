import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_J0
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_PM0
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_PM1
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_PM2
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_PM3
import ProximityPrize.SubmissionBinaryLower.LowTangentThird6418
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open BetaKernel BetaKernel6410 BetaKernel.NativeTypes BetaKernel.Table
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-! ### Positive beta levels payment wrapper (`j ≥ 1`, 4-bank A / B / C / D + `LowTangentThird6418` for `PM3`) -/

theorem native_positive_levels_payment_6410 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    (f : Model u₀ u₁ seed) (window : ResidualWindow f)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    (seeds : Finset Fld) (P : Fld → Fld[X]) (Az : Fld → Finset I)
    (native : ∀ z ∈ seeds, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ seeds, G_val f.WF f.k (Az z) < 20972)
    {z : Fld} (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0) {p Q r : Fld[X]}
    (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (F : NativeRootLevel data) (hpos : 1 ≤ F.j)
    (den : Fld[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : J0Ledger.taxDegree d.D = den.natDegree)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 49385)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 142305)
    (unpaidLong : ¬B6412ThirdMarked.Long.AffinePassFor f den.natDegree true) :
    FamilyPayment u₀ u₁ seed seeds P Az
      (5000000000000000000 * seed - 500000000 * seed - escapeReserve seed - denominatorReserve seed) := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have hi : f.WF ≤ 5542191 := d.weight ▸ low.degreeHi
  have n3 : (three f).card ≤ 23717 := by
    change count f.k 3 ≤ 23717
    rw [← (same_counts d cap).2.2.2]
    omega
  have nF : (B6407BetaMarked.finiteOnes f true).card ≤ 142305 := by
    have ff := congrArg Finset.card (native_representative_marker_sites d).1
    change (nativeFiniteOneSites d.D).card = (B6407BetaMarked.finiteOnes f true).card at ff
    omega
  rcases multibank4_payment_or_all_fail
      (B6414ThirdMarkedA.Long.payment_or_affine_failure (marks := true) hq f window den red cap hi n3 nF seeds P Az native gap)
      (B6413ThirdMarkedB.Long.payment_or_affine_failure (marks := true) hq f window den red cap hi n3 nF seeds P Az native gap)
      (Or.inr unpaidLong)
      (B6416ThirdMarkedD.Long.payment_or_affine_failure (marks := true) hq f window den red cap hi n3 nF seeds P Az native gap)
    with paid | ⟨unpaidA, unpaidB, unpaidC, unpaidD⟩
  · exact paid
  · by_cases j1 : F.j = 1
    · exact (native_level_one_excluded_6410 hq d low geom deriv p0 data G F j1 tangent alphabet
        den.natDegree stable unpaidA unpaidB).elim
    by_cases j2 : F.j = 2
    · exact (native_pm1_excluded_6410 hq d low geom deriv p0 data G F j2 tangent alphabet
        den.natDegree stable unpaidB unpaidC).elim
    by_cases j3 : F.j = 3
    · exact (native_pm2_excluded_6410 hq d low geom deriv p0 data G F j3 tangent alphabet
        den.natDegree stable unpaidC unpaidD).elim
    · rcases B6418LowTangentThird.payment_or_ceiling f hq window n3 seeds P Az native d with paidLT3 | ceilLT3
      · exact paidLT3
      · exact (native_pm3_excluded_6410 hq d low geom deriv p0 data G F (by omega) tangent alphabet
          (B6418LowTangentThird.native_ceiling d low ceilLT3)
          den.natDegree stable unpaidC unpaidD).elim

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
