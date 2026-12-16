import ProximityPrize.SubmissionBinaryLower.BetaKTwo43
import ProximityPrize.SubmissionBinaryLower.PackOfBetaSmall42
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNativeBudgets6407
import ProximityPrize.SubmissionBinaryLower.PackOfBetaSmall42
import ProximityPrize.SubmissionBinaryLower.PackOfBetaSmall42
import ProximityPrize.SubmissionBinaryLower.PackOfBetaKernelPositiveThree6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceOddDegree6407

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L

set_option Elab.async false
attribute [local irreducible] Ndom

/-- At infinity the derivative for r controls the mixed term, even if the
leading coefficient and the constant term of the quartic cancel. -/
theorem beta_infinity48 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r) :
    ((D.gj 2).natDegree : ℤ)+4*spatialDegree data.R ≤ (D.W_F : ℤ)-5242874-4 ∨
    3*((D.gj 2).natDegree : ℤ)+8*spatialDegree data.R+data.source.natDegree-
      8*(data.e.natDegree : ℤ) ≤ 3*((D.W_F : ℤ)-5242874)-8 := by
  have nz (P : Fld[X]) (hn : P≠0) : planeMap P≠0 :=
    fun z => hn ((IsFractionRing.injective Fld[X] E) (by simpa using z))
  have an := nz _ D.g2_ne_zero
  have bn := nz _ G.middle
  have Mn : planeMap Ndom ≠ 0 := nz _ (fun h => by have hm := locator_degree; rw [h,natDegree_zero] at hm; omega)
  have ys := data.degree_source
  have Yn : planeMap data.source ≠ 0 := nz _ (fun h => by rw [h,natDegree_zero] at ys; omega)
  have dn := nz _ data.d_ne
  have de := data.degree_d
  let J := planeMap (D.gj 2)*(planeMap Ndom)^3*planeMap data.source*data.R^4/(planeMap data.d)^8
  have n₁ := mul_ne_zero an (pow_ne_zero 3 Mn)
  have n₂ := mul_ne_zero n₁ Yn
  have n₃ := mul_ne_zero n₂ (pow_ne_zero 4 data.R_ne)
  have Jn : J ≠ 0 := div_ne_zero n₃ (pow_ne_zero 8 dn)
  have jd : spatialDegree J = ((D.gj 2).natDegree : ℤ) + 4194304 + data.source.natDegree +
      4*spatialDegree data.R - 8*data.e.natDegree := by
    unfold J
    rw [spatialDegree_div n₃ (pow_ne_zero 8 dn),spatialDegree_mul n₂ (pow_ne_zero 4 data.R_ne),
      spatialDegree_mul n₁ Yn,spatialDegree_mul an (pow_ne_zero 3 Mn),spatialDegree_pow Mn,
      spatialDegree_pow data.R_ne,spatialDegree_pow dn,spatialDegree_algebraMap,spatialDegree_algebraMap,
      spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree]
    push_cast
    omega
  have hB := D.natDegree_gj_le 1
  have hC := D.natDegree_gj_le 0
  have wf := D.hWF_lo
  norm_num [wY] at hB hC wf
  let T := planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2
  have quartic : J = T+planeMap (D.gj 0) := by
    change J = T+_
    rw [data.quartic_value]
    change J = T+(T+J)
    rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have bound := spatialDegree_add_le (quartic ▸ Jn)
  rw [←quartic,spatialDegree_algebraMap] at bound
  rcases le_max_iff.mp bound with hT | hc
  · by_cases Tz : T=0
    · rw [Tz,zero_add] at quartic
      have h := congrArg spatialDegree quartic
      rw [spatialDegree_algebraMap] at h
      left; omega
    have vn : planeValue S≠0 := by
      intro h
      apply Tz
      simp [T,h]
    have hn := spatialDegree_add_le Tz
    rw [spatialDegree_mul an (pow_ne_zero 4 vn),spatialDegree_mul bn (pow_ne_zero 2 vn),
      spatialDegree_pow vn,spatialDegree_pow vn,spatialDegree_algebraMap,spatialDegree_algebraMap] at hn
    have hq := data.degree_wronskian
    have hc := data.degree_coefficient_source G.middle
    have hr := congrArg spatialDegree data.centre
    rw [spatialDegree_mul (nz _ G.qNonzero) (pow_ne_zero 2 vn),spatialDegree_pow vn,
      spatialDegree_algebraMap,spatialDegree_algebraMap] at hr
    have hd := natDegree_derivative_le (D.gj 1*D.gj 0)
    rw [←G.rSquare,natDegree_pow] at hd
    have boundR := hd.trans ((Nat.sub_le _ _).trans natDegree_mul_le)
    norm_num only [Nat.cast_ofNat] at hn hr
    rcases le_max_iff.mp (hT.trans hn) with leftA | rightB
    · left; omega
    · right; omega
  · left; omega

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
