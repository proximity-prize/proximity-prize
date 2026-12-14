import ProximityPrize.SubmissionBinaryLower.BetaDirectHigh6436

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open P64LineOrder B6402HardFactor B6402MixedDegree B6407Table4Common B6407NativePlace
open B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open BetaKernel.NativeTypes
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem reduced_den_le_weight {u₀ u₁ : I → Fld} {q : ℕ}
    (f : Model u₀ u₁ q) (den : Fld[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) :
    (den.natDegree : ℤ) ≤ (f.WF : ℤ) - 5242874 := by
  have part := factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red
  have w := part.2.1
  rw [f.fw] at w
  change den.natDegree + 4 * 1048575 + (1048575 - 1) ≤ f.WF at w
  omega

/-- Direct payment for each of the three height classes. -/
theorem beta_direct_close_6430 {u₀ u₁ : I → Fld} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q)
    (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5600000) (height : mixed q f.F ≤ 41 * q)
    (cap : ∀ i, f.k i ≤ 3)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 456999)
    (middle38 : 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤ 301930000+1051*count f.k 3)
    (ev38 : exceptionalCount f + 3 * (three f).card ≤ 161894)
    (deriv : 3*(f.WF - 5242874) + 4*(count f.k 0 + count f.k 1) < 1048576 + count f.k 3)
    (h01 : count f.k 0 + count f.k 1 ≤ 228500)
    (hEn3 : exceptionalCount f + (three f).card ≤ 161895)
    (hn3 : (three f).card ≤ 53964)
    (den : Fld[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (S : Finset Fld) (P : Fld → Fld[X]) (Az : Fld → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 60001)
    {z : Fld} (d : NativeAt f z (P z) (Az z))
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0) (m21 : s.M21 ≠ 0)
    {p Q r : Fld[X]} (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (stable : (denominator (d.D.gj 2)).natDegree = den.natDegree) :
    FamilyPayment u₀ u₁ q S P Az
      (5000000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
  have capD : ∀ i, d.D.k i ≤ 3 := fun i => d.orders.symm ▸ cap i
  have sc := same_counts d cap
  have hwt : betaWeight d.D = (f.WF : ℤ) - 5242874 := by
    unfold betaWeight; rw [d.weight]
  have hn0_eq : (d.D.n0 : ℤ) = (count f.k 0 : ℤ) := by exact_mod_cast sc.1
  have hn1_eq : (d.D.n1 : ℤ) = (count f.k 1 : ℤ) := by exact_mod_cast sc.2.1
  have hn3_eq : (d.D.n3 : ℤ) = (count f.k 3 : ℤ) := by exact_mod_cast sc.2.2.2
  have htau_le : (den.natDegree : ℤ) ≤ (f.WF : ℤ) - 5242874 := reduced_den_le_weight f den red
  have hthree_eq : (three f).card = count f.k 3 := rfl
  have common := beta_direct_common42 data G p0 m21 capD (fun i _ => d.primitiveFibre i)
  rw [hwt,hn0_eq,hn1_eq,hn3_eq,stable] at common
  have hpass : UnifiedPayer42.AffinePassFor f den.natDegree false :=
    UnifiedPayer42.affinePass_of_common q hq (by omega) (by omega)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega)
      (by rw [← hthree_eq]; exact_mod_cast hEn3) htau_le common
  exact UnifiedPayer42.payment_6430_of_surplus hq f wfLo wfHi height den red cap hn3 S P Az native gap
    (UnifiedPayer42.surplus_of_affine hq f wfLo height cap den red hpass)

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
