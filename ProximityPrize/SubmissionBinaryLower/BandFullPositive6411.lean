import ProximityPrize.SubmissionBinaryLower.Band1Mid6410
import ProximityPrize.SubmissionBinaryLower.Band1bComplement6410
import ProximityPrize.SubmissionBinaryLower.JointCrossPayment6412
import ProximityPrize.SubmissionBinaryLower.BandGeometryRep6411
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDerivativeClosure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralTzero6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaSmallPowerPhysical
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreaker6419
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaCompanionCrossJoint6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.JointTerminalClose6419
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411FullBandNative
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407Table4Common
open B6401FactorBound (G_val)
open B6407GateOrdinary (count)
open B6407NativeLabelAssembly B6407ExteriorNative B6407GradedShear B6407ScaledShearPullback
open B6407SmallGateOrdinary B6407NativePlace B6407TerminalResultant
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 3400000
set_option maxRecDepth 6500

theorem payment_of_p0_nonzero {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (lo : 5397001≤f.WF) (hi : f.WF≤5535838)
    (geom : B6407SmallGateOrdinary.Geometry f)
    (failMid : ¬∀ up : Bool, 0<B6410Band1Mid.encodedMargin q up f.WF (count f.k 0) (count f.k 1)
       (count f.k 3) (B6407LabelAlphabet.exceptions f).card)
    (failUpper : ¬∀ up : Bool, 0<B6410Band1b.encodedMargin q up f.WF (count f.k 0) (count f.k 1)
       (count f.k 3) (B6407LabelAlphabet.exceptions f).card)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,20972≤G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z)≤34999)
    {z : K} (hz : z∈S) (d : NativeAt f z (P z) (Az z))
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    (s : KerD45Syzygy d.D) (pn : s.P0≠0)
    (gate : DerivativeGate f)
    (plane6410 : f.WF-5242874+2*(count f.k 0+count f.k 1)<397000)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D))
    (jointUnpaid : ¬B6412JointH16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D)) :
    FamilyPayment u₀ u₁ q S P Az (130000000000000000*q) := by
  classical
  have plane416 : f.WF-5242874+2*(count f.k 0+count f.k 1)<423870 := Nat.lt_trans plane6410 (by decide)
  let low : GeometricRepresentative d := ⟨by
    rw [d.weight,d.orders,d.fitSet]; have := (gap z hz).1; omega,
    d.weight.symm ▸ window.weightCap, by
    intro i; rw [d.orders]
    exact BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)⟩
  have scope6412 := BetaKernel.Table.residue_scope_of_band6412 d (fun i=>d.orders ▸ low.orderCap i) lo hi (gap z hz).1 jointUnpaid
  by_cases square : rationalDerivative (nativeBetaCoefficient d.D)=0
  · exact (BetaKernel.Table.nonzeroSquare.native_nonzero_square_excluded d low window geom plane416 s pn square unpaid).elim
  let D := d.D
  have bn : D.gj 1≠0 := fun zero => pn (native_P0_zero_of_middle_zero s zero)
  have On : rationalOdd (nativeBetaCoefficient D)≠0 := by
    intro zero
    apply square
    change (rationalOdd (nativeBetaCoefficient D))^2=0
    rw [zero,zero_pow (by decide : (2:ℕ)≠0)]
  obtain ⟨high,width⟩ := native_representative_beta_gates d low geom
  obtain ⟨R,T,normal⟩ := native_fourth_normal_form_of_profile s high
  obtain ⟨p,Q,r,qn,p2,q2,r2⟩ := native_wronskian_square_roots bn width
  have loD : 5242874≤D.W_F := by rw [show D.W_F = f.WF from d.weight]; omega
  have gateI : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576 := by
    have bound := native_pure_square_derivative_gate d low gate
    have asI : ((3*(D.W_F-5242874)+4*(D.n0+D.n1):ℕ):ℤ)<1048576 := by exact_mod_cast bound
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub loD,Nat.cast_ofNat] using asI
  have Tn : T≠0 := by
    intro zero
    have eq := normal
    rw [zero,zero_pow (by decide : (4:ℕ)≠0),mul_zero,add_zero] at eq
    exact native_nonsquare_Tzero_excluded s bn p Q r qn p2 q2 r2 R eq On low.orderCap width gateI
  have flat : nativeDifferentiatedProduct D Q=0 := by
    by_contra ne
    exact native_differentiated_branch_excluded s pn bn p Q r qn p2 q2 r2 R T normal low.orderCap width gateI ne
  have qd : Q.derivative≠0 := by
    intro qd
    exact BetaKernel.Table.flatWronskian.native_flat_wronskian_excluded d low window geom gate plane416 s pn
      p Q r qn p2 q2 r2 On qd flat R T Tn normal unpaid scope6412
  obtain ⟨A,Ysf,first⟩ := native_alpha_discriminant_split s p Q p2 q2 On flat qd R T normal
  rcases first with ⟨Cn,_⟩ | ⟨B,Czero,shape⟩
  · exact (AlphaDiscBreaker6419.joint_first_discriminant_excluded_6419 d low window geom gate plane416 s pn
      p Q r qn p2 q2 r2 On R T Tn normal A Cn jointUnpaid lo).elim
  · by_cases phi : A.secondPhi B=0
    · obtain ⟨j,J,e,jHi,Jn,en,cop,gd,ed,diff⟩ := A.second_exact_level B bn width
      by_cases small : j≤2
      · exact (BetaKernel.Table.alphaSmallPower.native_small_power_excluded d low window geom gate plane416
          s pn p Q r qn p2 q2 r2 On R T Tn normal A B phi j small J e Jn en diff gd ed unpaid).elim
      · obtain ⟨data⟩ := A.native_terminal_data B pn bn r p2 q2 r2 Tn phi normal width
        have rows := BetaKernel.Table.native_terminal_comparison_rows d low window geom plane416 s pn p Q r qn
          p2 q2 r2 On R T Tn normal A B data unpaid gate scope6412
        have hFit : 5513704 - (d.D.W_F : ℤ) ≤ 4 * (d.D.n0 : ℤ) + 2 * (d.D.n1 : ℤ) - 2 * (d.D.n3 : ℤ) := by
          have capf : ∀ i, f.k i ≤ 3 := fun i => d.orders ▸ low.orderCap i
          obtain ⟨c0, c1, _, c3⟩ := B6407GateOrdinary.same_counts d capf
          have a := d.D.a_sum_eq_card
          have n := d.D.hAz_card
          have paid3 := B6407GateOrdinary.forced_a3 d capf
          have g := gap_native d.D
          rw [d.weight, d.orders, d.fitSet] at g
          obtain ⟨a0, a1, _, _⟩ := d.D.a_le_n
          rw [c0] at a0; rw [c1] at a1; rw [c3] at paid3
          have hg := (gap z hz).1
          push_cast at g; change 1481386 ≤ d.D.Az.card at n; rw [d.weight, c0, c1, c3]; omega
        have hJoint : 3 * BetaKernel.Table.terminalCoordinates A B r 1 +
              4 * BetaKernel.Table.terminalCoordinates A B r 3 ≤ 1048575 ∧
            5513704 - BetaKernel.Table.terminalCoordinates A B r 2 ≤
              4 * BetaKernel.Table.terminalCoordinates A B r 4 +
              2 * BetaKernel.Table.terminalCoordinates A B r 5 -
              2 * BetaKernel.Table.terminalCoordinates A B r 6 ∧
            BetaKernel.Table.terminalCoordinates A B r 2 ≤ 5535838 ∧
            5397001 ≤ BetaKernel.Table.terminalCoordinates A B r 2 ∧
            BetaKernel.Table.flatWronskianJoint6412.PriceFailure (BetaKernel.Table.terminalCoordinates A B r) := by
          have hwf : BetaKernel.Table.terminalCoordinates A B r 2 = (D.W_F : ℤ) := by
            change (D.W_F : ℚ) = ((D.W_F : ℤ) : ℚ); exact (Int.cast_natCast _).symm
          have ha : BetaKernel.Table.terminalCoordinates A B r 4 = (D.n0 : ℤ) := by
            change (D.n0 : ℚ) = ((D.n0 : ℤ) : ℚ); exact (Int.cast_natCast _).symm
          have hb : BetaKernel.Table.terminalCoordinates A B r 5 = (D.n1 : ℤ) := by
            change (D.n1 : ℚ) = ((D.n1 : ℤ) : ℚ); exact (Int.cast_natCast _).symm
          have hc : BetaKernel.Table.terminalCoordinates A B r 6 = (D.n3 : ℤ) := by
            change (D.n3 : ℚ) = ((D.n3 : ℤ) : ℚ); exact (Int.cast_natCast _).symm
          have he : BetaKernel.Table.terminalCoordinates A B r 7 = (B6407H16Total.nativeExceptional D : ℤ) := by
            change (B6407H16Total.nativeExceptional D : ℚ) = ((B6407H16Total.nativeExceptional D : ℤ) : ℚ)
            exact (Int.cast_natCast _).symm
          have hgateQ : 3 * BetaKernel.Table.terminalCoordinates A B r 1 +
              4 * BetaKernel.Table.terminalCoordinates A B r 3 ≤ 1048575 := by
            have hb5 := rows.base5; have hb6 := rows.base6
            unfold BetaKernel.Table.terminalSmall.Predicate5 at hb5
            unfold BetaKernel.Table.terminalSmall.Predicate6 at hb6
            have hwfQ : BetaKernel.Table.terminalCoordinates A B r 2 = (D.W_F : ℚ) := rfl
            have haQ : BetaKernel.Table.terminalCoordinates A B r 4 = (D.n0 : ℚ) := rfl
            have hbQ : BetaKernel.Table.terminalCoordinates A B r 5 = (D.n1 : ℚ) := rfl
            have hgI : 3 * ((D.W_F : ℚ) - 5242874) + 4 * ((D.n0 : ℚ) + (D.n1 : ℚ)) ≤ 1048575 := by
              have : 3 * ((D.W_F : ℤ) - 5242874) + 4 * ((D.n0 : ℤ) + (D.n1 : ℤ)) ≤ 1048575 := by omega
              exact_mod_cast this
            linarith only [hb5, hb6, hwfQ, haQ, hbQ, hgI]
          refine ⟨hgateQ, ?_, ?_, ?_,
            BetaKernel.Table.flatWronskianJoint6412.price_failure_extended hwf ha hb hc he jointUnpaid⟩
          · rw [hwf, ha, hb, hc]; exact_mod_cast hFit
          · rw [hwf]; exact_mod_cast (d.weight ▸ hi : D.W_F ≤ 5535838)
          · rw [hwf]; exact_mod_cast (d.weight ▸ lo : 5397001 ≤ D.W_F)
        exact (BetaKernel.Table.native_terminal_higher_joint_6419 data pn bn qn p2 q2 r2 Tn normal
          width low.orderCap d.primitiveFibre rows hJoint j (by omega) J e Jn en gd ed diff).elim
    · exact BetaKernel.Table.joint_companion_direct_payment6412 hq S P Az native lo hi
        (fun z hz => ⟨(gap z hz).1, by have hg := (gap z hz).2; omega⟩) hz d den red stable low window geom gate plane416
        s pn p Q r qn p2 q2 r2 On R T Tn normal A B phi unpaid jointUnpaid


end ProximityPrize.SubmissionBinaryLower.B6411FullBandNative
