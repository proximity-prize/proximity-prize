import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveLevelOne
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1Connected
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel2Connected
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3Connected
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6401Params B6401FactorBound B6402HardFactor B6407Table4Common
open B6407NativePlace B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

set_option maxRecDepth 6700
set_option maxHeartbeats 2600000

theorem native_higher_levels_excluded {u₀ u₁ : I → Fld} {seed : ℕ}
    {f : B6402HardFactor.Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f)
    {s : KerD45Syzygy d.D} (p0 : s.P0=0) {p Q r : Fld[X]}
    (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (F : NativeRootLevel data) (level : 2≤F.j)
    (tangent : 6*d.D.n0+3*(d.D.n1-(nativeFiniteOneSites d.D).card)≤23699)
    (alphabet : (nativeFiniteOneSites d.D).card+2*B6407H16Total.nativeExceptional d.D+6*d.D.n3≤65399)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight d.D) d.D.n0 d.D.n1 d.D.n3
      (J0Ledger.exceptionalCount d.D) (J0Ledger.finiteOneCount d.D) (J0Ledger.taxDegree d.D)≤0) : False := by
  have gate := (native_representative_beta_gates d low geom).2
  have m21 := native_M21_nonzero_of_middle s G.middle gate
  have finite : (nativeFiniteOneSites d.D).card≤d.D.n1 := by
    unfold nativeFiniteOneSites KerD45Data.n1
    exact Finset.card_le_card (fun _ hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩)
  have lt := Int.ofNat_le.mpr tangent
  push_cast [Nat.cast_sub finite] at lt
  have marked := Int.ofNat_le.mpr alphabet
  push_cast at marked
  have force := B6407GateOrdinary.forced_a3 d (fun i => d.orders ▸ low.orderCap i)
  have w := BetaKernel.Table.nativeWindow low
  have tax := j0_native_tax d low geom s p0 G.middle
  have lc i := (low.orderCap i).trans (by decide : 3≤4)
  by_cases j2 : F.j=2
  · have mode : F.modeledOrder=positiveModeOrder 1 := by
      rw [NativeRootLevel.modeledOrder,j2]
      decide
    let B := PositiveLedger.native data G lc F 1 mode
    exact PositivePoint1.native_infeasible B rfl w p0 m21
      low.orderCap (fun i _ => d.primitiveFibre i) lt marked tax affineFail
  by_cases j3 : F.j=3
  · have mode : F.modeledOrder=positiveModeOrder 2 := by
      rw [NativeRootLevel.modeledOrder,j3]
      decide
    let B := PositiveLedger.native data G lc F 2 mode
    exact PositivePoint2.native_infeasible B rfl w p0 m21
      low.orderCap (fun i _ => d.primitiveFibre i) lt marked tax affineFail force
  · have big : 4≤F.j := by omega
    have mode : F.modeledOrder=positiveModeOrder 3 := by
      rw [NativeRootLevel.modeledOrder,min_eq_right big]
      decide
    let B := PositiveLedger.native data G lc F 3 mode
    exact PositivePoint3.native_infeasible B rfl w p0 m21
      low.orderCap (fun i _ => d.primitiveFibre i) lt marked tax affineFail force

theorem native_higher_levels_payment {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed=1 ∨ seed=2)
    (f : B6402HardFactor.Model u₀ u₁ seed) (window : ResidualWindow f)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    (seeds : Finset Fld) (P : Fld→Fld[X]) (Az : Fld→Finset I)
    (native : ∀ z∈seeds,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈seeds,G_val f.WF f.k (Az z)<20972)
    {z : Fld} (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (p0 : s.P0=0) {p Q r : Fld[X]}
    (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (F : NativeRootLevel data) (level : 2≤F.j)
    (den : Fld[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : J0Ledger.taxDegree d.D=den.natDegree)
    (tangent : 6*d.D.n0+3*(d.D.n1-(nativeFiniteOneSites d.D).card)≤23699)
    (alphabet : (nativeFiniteOneSites d.D).card+2*B6407H16Total.nativeExceptional d.D+6*d.D.n3≤65399) :
    FamilyPayment u₀ u₁ seed seeds P Az (available f-500000000*seed-escapeReserve seed-denominatorReserve seed) := by
  rcases B6407BetaMarked.J20000.payment_or_native_failure hq f window geom deriv seeds P Az native gap
    d low s p0 G.middle den red stable tangent alphabet with paid | fail
  · exact paid
  · exact (native_higher_levels_excluded d low geom p0 data G F level tangent alphabet fail).elim


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
