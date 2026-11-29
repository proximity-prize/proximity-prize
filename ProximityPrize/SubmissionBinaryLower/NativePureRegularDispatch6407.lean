import ProximityPrize.SubmissionBinaryLower.BetaRegularPurePayment6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioClosure6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6407Table4Common B6407NativePlace
open B6407ScaledShearPullback B6407GradedShear B6407BetaMarked
open B6401FactorBound (G_val)

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

/-- The regular-only price pays the pure-square case, and the nonflat
case is excluded by the native contact and degree argument. -/
theorem pure_regular_payment_or_flat_beta {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f)
    (gate : B6407SmallGateOrdinary.DerivativeGate f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    {z : K} (n : NativeAt f z (P z) (Az z)) (low : LowRepresentative n)
    (s : KerD45Syzygy n.D) (zero : s.P0=0) (middle : n.D.gj 1≠0)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (n.D.gj 2)).natDegree=den.natDegree)
    (unpaid : ¬B6407H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3 (B6407H16Total.nativeExceptional n.D)) :
    FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) ∨
      ∃ p Q r : K[X], Q≠0 ∧ p^2=(n.D.gj 2*n.D.gj 0).derivative ∧
        Q^2=(n.D.gj 2*n.D.gj 1).derivative ∧ r^2=(n.D.gj 1*n.D.gj 0).derivative ∧
        Nonempty (NativeFlatBetaData s p Q r) := by
  obtain ⟨p,Q,r,qn,p2,q2,r2,square | flat⟩ :=
    low_representative_square_or_flat_beta n low geometry s zero middle
  · obtain ⟨u,hu⟩ := square
    have derivative : rationalDerivative (nativeBetaCoefficient n.D)=0 :=
      hu ▸ rationalDerivative_square u
    exact Or.inl (pure_regular_payment hq f window geometry gate S P Az native gap n low den red stable s zero middle derivative unpaid)
  · exact Or.inr ⟨p,Q,r,qn,p2,q2,r2,flat⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
