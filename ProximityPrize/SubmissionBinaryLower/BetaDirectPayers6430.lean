import ProximityPrize.SubmissionBinaryLower.NativeGap6437
import ProximityPrize.SubmissionBinaryLower.BetaDirectFar6437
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
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 442799)
    (deriv : 3*(f.WF - 5242874) + 4*(count f.k 0 + count f.k 1) < 1048576)
    (h01 : count f.k 0 + count f.k 1 ≤ 221400)
    (hEn3 : exceptionalCount f + 3*(three f).card ≤ 143207)
    (hn3 : (three f).card ≤ 47735)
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
  rcases beta_direct_dichotomy data G p0 m21 capD (fun i _ => d.primitiveFibre i) with hle2 | h4dvd
  · rw [hwt, hn0_eq, hn1_eq, hn3_eq, stable] at hle2
    by_cases near : (f.WF:ℤ) - 5242874 + 4*(count f.k 0:ℤ) + 2*(count f.k 1:ℤ) ≤ 288029
    · have better : ∀ z ∈ S, G_val f.WF f.k (Az z) < 42501 := by
        intro z hz
        obtain ⟨r⟩ := native z hz
        have g := native_gap_count6437 r cap
        omega
      have hpass : PayerHle2.AffinePassFor f den.natDegree false :=
        PayerHle2.affinePass_of_H_eq_1_ineq q hq (by omega) (by omega)
          (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (by exact_mod_cast h01) (by omega) htau_le (by omega) (by omega) (by omega) hle2
      exact PayerHle2.payment_6430_of_surplus hq f wfLo wfHi height den red cap hn3 S P Az native better
        (PayerHle2.surplus_of_affine hq f wfLo height cap den red hpass)
    · have hpass : PayerFar37.AffinePassFor f den.natDegree false :=
        PayerFar37.affinePass_of_H_eq_1_ineq q hq (by omega) (by omega)
          (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (by exact_mod_cast h01) (by omega) htau_le (by omega) (by omega) (by omega) hle2
      exact PayerFar37.payment_6430_of_surplus hq f wfLo wfHi height den red cap hn3 S P Az native gap
        (PayerFar37.surplus_of_affine hq f wfLo height cap den red hpass)
  · rw [hwt, hn0_eq, hn1_eq, hn3_eq, stable] at h4dvd
    rcases h4dvd with two | ⟨four,mass⟩
    · have hpass : Payer4dvdH.AffinePassFor f den.natDegree false :=
        Payer4dvdH.affinePass_of_H_eq_2_ineq q hq (by omega) (by omega)
          (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (by exact_mod_cast h01) (by omega) htau_le two
      exact Payer4dvdH.payment_6430_of_surplus hq f wfLo wfHi height den red cap hn3 S P Az native gap
        (Payer4dvdH.surplus_of_affine hq f wfLo height cap den red hpass)
    · have hpass : PayerFour36.AffinePassFor f den.natDegree false :=
        PayerFour36.affinePass_of_4_dvd_H_ineq q hq (by omega) (by omega)
          (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (by exact_mod_cast h01) (by omega) htau_le (by omega) (by omega) four mass
      exact PayerFour36.payment_6430_of_surplus hq f wfLo wfHi height den red cap hn3 S P Az native gap
        (PayerFour36.surplus_of_affine hq f wfLo height cap den red hpass)

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
