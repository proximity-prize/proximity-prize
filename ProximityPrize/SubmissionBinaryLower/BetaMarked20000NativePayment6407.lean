import ProximityPrize.SubmissionBinaryLower.BetaMarked20000NativeAffine6407
import ProximityPrize.SubmissionBinaryLower.BetaMarked20000Rooms6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Scalar
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked.J20000

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407NativePlace B6407Table4Common B6407NativeLabelAssembly
open B6407GradedShear B6407ScaledShearPullback B6407HomogeneousShear
open B6407MixedTotal (three)
open B6401FactorBound (G_val)
open BetaKernel.NativeTypes
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5300

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem actual_marked_margin_failure {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    (S : KerD45Syzygy d.D) (p0 : S.P0=0) (middle : d.D.gj 1≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    let D := d.D
    affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D)
      (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0 := by
  let D := d.D
  have c (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  obtain ⟨c0,c1,_,c3⟩ := B6407GateOrdinary.same_counts d c
  have roomHi : j0Weight D≤275668+2*(D.n3:ℤ) := by
    have h : (D.W_F:ℤ)≤5518542+2*(D.n3:ℤ) := by exact_mod_cast low.weightHi
    unfold j0Weight
    omega
  have lower := D.hWF_lo
  change 5242875≤D.W_F+1 at lower
  have w : 5242874≤D.W_F := by omega
  have der : 3*j0Weight D+4*((D.n0:ℤ)+D.n1)<1048576 := by
    have h : 3*(D.W_F-5242874)+4*(D.n0+D.n1)<1048576 := by
      rw [d.weight,c0,c1]
      exact deriv
    have casted := Int.ofNat_lt.mpr h
    push_cast [Nat.cast_sub w] at casted
    exact casted
  have finite : J0Ledger.finiteOneCount D≤D.n1 := by
    unfold J0Ledger.finiteOneCount nativeFiniteOneSites KerD45Data.n1
    exact Finset.card_le_card (fun _ hx => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.1⟩)
  have tax := j0_native_tax d low geom S p0 middle
  have rooms := native_rectangle_rooms (j0Weight D) D.n0 D.n1 D.n3
    (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)
    ((D.n0:ℤ)+D.n1) (Int.natCast_nonneg _) (by exact_mod_cast finite) rfl tangent alphabet roomHi der tax
  have ex := B6407H16Total.exceptional_eq_native d
  have ff := congrArg Finset.card (native_representative_marker_sites d).1
  change J0Ledger.finiteOneCount D=(finiteOnes f).card at ff
  have fa : ¬AffinePass (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D)
      (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D) := by
    change ¬AffinePass _ _ _ _ _ _ _ at unpaid
    change B6407H16Total.exceptionalCount f=J0Ledger.exceptionalCount D at ex
    unfold j0Weight
    rw [d.weight,c0,c1,c3,←ex,ff]
    exact unpaid
  exact le_of_not_gt (fun h => fa ⟨rooms.1,rooms.2,h⟩)


/-- Pay the marked J=20000 ticket or supply its exact failure on the native
profile. The two rectangle rooms follow from the native gates. -/
theorem payment_or_native_failure {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed=1 ∨ seed=2)
    (f : Model u₀ u₁ seed) (window : ResidualWindow f)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    (S : Finset Fld) (P : Fld→Fld[X]) (Az : Fld→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    {z : Fld} (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (p0 : s.P0=0) (middle : d.D.gj 1≠0)
    (den : Fld[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    (tangent : 6*d.D.n0+3*(d.D.n1-(nativeFiniteOneSites d.D).card)≤23699)
    (alphabet : (nativeFiniteOneSites d.D).card+2*B6407H16Total.nativeExceptional d.D+6*d.D.n3≤65399) :
    FamilyPayment u₀ u₁ seed S P Az (available f-500000000*seed-escapeReserve seed-denominatorReserve seed) ∨
      affineMargin (j0Weight d.D) d.D.n0 d.D.n1 d.D.n3 (J0Ledger.exceptionalCount d.D)
        (J0Ledger.finiteOneCount d.D) (J0Ledger.taxDegree d.D)≤0 := by
  by_cases pass : AffinePassFor f den.natDegree
  · have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
    have hi : f.WF≤5540540 := d.weight ▸ low.degreeHi
    have n3 : (three f).card≤10999 := by
      change B6407GateOrdinary.count f.k 3≤10999
      rw [←(B6407GateOrdinary.same_counts d cap).2.2.2]
      exact low.n3Cap
    have nF : (finiteOnes f).card≤65399 := by
      have eq := congrArg Finset.card (native_representative_marker_sites d).1
      change (nativeFiniteOneSites d.D).card=(finiteOnes f).card at eq
      rw [←eq]
      omega
    exact Or.inl (payment_of_native_surplus hq f window den red cap hi n3 nF S P Az native gap
      (surplus_of_affine hq f window d cap den red pass))
  · have un : ¬AffinePassFor f (J0Ledger.taxDegree d.D) := by
      change J0Ledger.taxDegree d.D=den.natDegree at stable
      rwa [stable]
    have finite : J0Ledger.finiteOneCount d.D≤d.D.n1 := by
      unfold J0Ledger.finiteOneCount nativeFiniteOneSites KerD45Data.n1
      exact Finset.card_le_card (fun _ hx => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.1⟩)
    have ti : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699 := by
      change 6*d.D.n0+3*(d.D.n1-J0Ledger.finiteOneCount d.D)≤23699 at tangent
      have h := Int.ofNat_le.mpr tangent
      push_cast [Nat.cast_sub finite] at h
      exact h
    have ai : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399 := by
      exact_mod_cast alphabet
    exact Or.inr (actual_marked_margin_failure d low geom deriv s p0 middle ti ai un)

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked.J20000
