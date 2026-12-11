import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaCompanionPhysical
import ProximityPrize.SubmissionBinaryLower.BandAlphaZeroNative6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
theorem native_nonzero_second_companion_payment {u₀ u₁ : I→K} {seed : ℕ} {f : Model u₀ u₁ seed}
    (hq : seed=1 ∨ seed=2) (S : Finset K) (PP : K→K[X]) (fits : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (PP z) (fits z)))
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (fits z)<21790)
    {z : K} (hz : z∈S) (n : NativeAt f z (PP z) (fits z))
    (den : K[X][X]) (red : B6407GradedShear.IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (B6407ScaledShearPullback.denominator (n.D.gj 2)).natDegree=den.natDegree)
    (low : LowRepresentative n) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f) (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 433453)
    (s : KerD45Syzygy n.D) (p0 : s.P0≠0)
    (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(n.D.gj 2*n.D.gj 0).derivative)
    (q2 : q^2=(n.D.gj 2*n.D.gj 1).derivative) (r2 : r^2=(n.D.gj 1*n.D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient n.D)≠0)
    (R T : E) (Tn : T≠0) (norm : (n.D.f1.map planeMap).eval (planeValue s)/planeMap (n.D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Φn : A.secondPhi B≠0)
    (unpaid : ¬B6407H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D)) :
    FamilyPayment u₀ u₁ seed S PP fits
      (5000000000000000000*seed-500000000*seed-escapeReserve seed-denominatorReserve seed) := by
  obtain ⟨cross,large,small,top⟩ := native_nonzero_second_companion_window n low window geometry derivativeGate plane6410 s p0
    p q r qn p2 q2 r2 On R T Tn norm A B Φn unpaid
  have cap (i : I) : f.k i≤3 := n.orders ▸ low.orderCap i
  have bn : n.D.gj 1≠0 := fun h => p0 (native_P0_zero_of_middle_zero s h)
  have price := B6411BandCollar.payment_of_alpha_zero_window hq f window S PP fits native gap hz n cap den red stable
    A B bn cross large small top (nonzeroSquare.native_alphabet_charge n low window)
  obtain ⟨bad,n,parts,cost,sub,cover,tickets,total⟩ := price
  refine ⟨bad,n,parts,cost,sub,cover,tickets,total.trans ?_⟩
  rcases hq with rfl|rfl <;> decide
#print axioms native_nonzero_second_companion_payment
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
