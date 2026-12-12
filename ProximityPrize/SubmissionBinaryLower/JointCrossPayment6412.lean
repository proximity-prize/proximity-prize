import ProximityPrize.SubmissionBinaryLower.JointFullPayer6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaCompanionCrossJoint6412
import ProximityPrize.SubmissionBinaryLower.JointCrossPhysical6412
import ProximityPrize.SubmissionBinaryLower.BandCollarAlpha6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
theorem joint_companion_direct_payment6412 {u₀ u₁ : I→K} {seed : ℕ} {f : Model u₀ u₁ seed}
    (hq : seed=1 ∨ seed=2) (S : Finset K) (PP : K→K[X]) (fits : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (PP z) (fits z)))
    (lo : 5416601≤f.WF) (hi : f.WF≤5530446)
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (fits z)<33500)
    {z : K} (hz : z∈S) (n : NativeAt f z (PP z) (fits z))
    (den : K[X][X]) (red : B6407GradedShear.IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (B6407ScaledShearPullback.denominator (n.D.gj 2)).natDegree=den.natDegree)
    (low : GeometricRepresentative n) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f) (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 419440)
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
      (B6407H16Total.nativeExceptional n.D))
    (extendedUnpaid : ¬B6412JointH16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D)) :
    FamilyPayment u₀ u₁ seed S PP fits
      (209600000000000000*seed) := by
  classical
  have cap (i : I) : f.k i≤3 := n.orders ▸ low.orderCap i
  have bn : n.D.gj 1≠0 := fun h => p0 (native_P0_zero_of_middle_zero s h)
  have cross := native_second_cross_zeroJoint6412 n low window geometry derivativeGate plane6410 s p0 p q r qn
    p2 q2 r2 On R T Tn norm A B Φn extendedUnpaid lo
  obtain ⟨c0,c1,c2,c3⟩ := B6407GateOrdinary.same_counts n cap
  have hasse : 7*n.D.W_F+2097152+8<8*(n.D.n2+n.D.n3)+23*B6401Params.wY + min (8*n.D.n3) (n.D.W_F-5242874) := by
    rw [n.weight,c2,c3]
    exact geometry.fourth
  have tax := B6411BandCollar.alpha_cross_zero_denominator A B cross bn hasse
  rw [nativeExceptionalTwoSites_fibre,stable] at tax
  change 3*(den.natDegree:ℤ)≤(n.D.W_F:ℤ)-5242874+
    2*(B6407H16Total.nativeExceptional n.D+n.D.n0+n.D.n1+n.D.n3:ℕ)+
    2*((B6401FactorBound.G_val n.D.W_F n.D.k n.D.Az).toNat:ℤ) at tax
  have gl : B6401FactorBound.G_val n.D.W_F n.D.k n.D.Az<33500 := by
    simpa only [n.weight,n.orders,n.fitSet] using (gap z hz)
  have tx : 3*(den.natDegree:ℤ)≤(n.D.W_F:ℤ)-5242874+
      2*((n.D.n0:ℤ)+n.D.n1+n.D.n3+B6407H16Total.nativeExceptional n.D+33499) := by
    push_cast at tax
    omega
  have fp := joint_cross_zero_affine_pass6412 n low window geometry derivativeGate plane6410 s p0
    p q r qn p2 q2 r2 On R T Tn norm A B Φn unpaid extendedUnpaid cross den.natDegree tx (n.weight.symm ▸ lo) hq
  have n3 : (B6407MixedTotal.three f).card≤22423 := by
    change B6407GateOrdinary.count f.k 3≤22423
    have h := window.charge
    unfold B6407LabelAlphabet.charge at h
    have hforced : (B6407LabelAlphabet.forced f).card=B6407GateOrdinary.count f.k 3 := rfl
    rw [hforced] at h
    omega
  have he : B6407H16Total.exceptionalCount f=(B6407LabelAlphabet.exceptions f).card := by
    classical
    have h : (B6407MixedTotal.regular f).card+(B6407LabelAlphabet.exceptions f).card=B6407GateOrdinary.count f.k 2 := by
      have disj : Disjoint (B6407MixedTotal.regular f) (B6407LabelAlphabet.exceptions f) := by
        rw [Finset.disjoint_left]
        exact fun _ l r => (Finset.mem_filter.mp l).2.2 (Finset.mem_filter.mp r).2.2
      rw [←Finset.card_union_of_disjoint disj]
      unfold B6407GateOrdinary.count; apply congrArg Finset.card
      ext i
      simp only [Finset.mem_union,B6407MixedTotal.regular,B6407LabelAlphabet.exceptions,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [←and_or_left, or_comm]
      exact ⟨And.left, fun h => ⟨h, Classical.em _⟩⟩
    unfold B6407H16Total.exceptionalCount
    omega
  have hfi : (B6407LabelAlphabet.exceptions f).card≤67270 := by
    have h := window.charge
    unfold B6407LabelAlphabet.charge at h
    omega
  rw [n.weight,c0,c1,c3,←B6407H16Total.exceptional_eq_native n] at fp
  have ht : B6402MixedDegree.mixed seed f.F≤106*seed := by have := window.height; omega
  have raw := B6411FullBandShear.surplus_of_affine (marks:=false) hq f window.lower ht cap den red
    (by simpa only [B6411FullBandShear.AffinePassFor,he] using fp)
  have paid := B6411FullBandShear.payment_of_native_surplus_joint6412 (marks:=false) hq f window den red
    cap hi n3 hfi S PP fits native gap raw
  exact paid
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
