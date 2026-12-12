import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0H1Ledger
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open BetaKernel BetaKernel6410 BetaKernel.NativeTypes BetaKernel.NativeTypes.J0H1
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-! ### Level-zero (`H = 1`) flat beta refutation (`BetaKernel6410.J0H1`) -/

theorem native_level_zero_scored_6410 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (G : PlaceInputs d.D p q r) (p0 : S.P0 = 0)
    (diff : (data.d * data.e).derivative ≠ 0)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 46760)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 134541)
    (denDegree : ℕ) (stable : J0Ledger.taxDegree d.D = denDegree)
    (unpaid : ¬B6412ThirdMarked.Long.AffinePassFor f denDegree true) : False := by
  obtain ⟨F⟩ := native_root_level_exists data
  have hj : F.j = 0 := zero_of_nonflat F diff
  have g := (native_representative_beta_gates d low geom).2
  have m21 := native_M21_nonzero_of_middle S G.middle g
  let B := J0H1Ledger.native data G (fun i => (low.orderCap i).trans (by decide)) F hj
  have hfail := longPass_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaid)
  have hsat := j0h1_satisfies_all hq d low geom deriv B p0 m21 tangent alphabet hfail
  exact BetaKernel6410.J0H1.infeasible (j0h1Point B (mkKerD45KData S p0 m21)) rfl hsat (by
    change (0 : ℚ) ≤ (d.D.n3 : ℚ)
    positivity) (by
    change ((d.D.gj 2).natDegree : ℚ) ≤ (j0Weight d.D : ℚ)
    have a := d.D.natDegree_gj_le 2
    change (d.D.gj 2).natDegree≤d.D.W_F+1-5242875 at a
    have lo := d.D.hWF_lo
    change 5242875≤d.D.W_F+1 at lo
    have e : (((d.D.gj 2).natDegree : ℕ) : ℤ) ≤ j0Weight d.D := by unfold j0Weight; omega
    exact_mod_cast e)

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
