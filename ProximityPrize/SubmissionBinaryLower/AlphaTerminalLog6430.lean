import ProximityPrize.SubmissionBinaryLower.PCEnough47
import ProximityPrize.SubmissionBinaryLower.ECEnough47
import ProximityPrize.SubmissionBinaryLower.EvenBridge47
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
import ProximityPrize.SubmissionBinaryLower.AlphaSmall47
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerWall1Cuts6430
import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLogCompanion6430
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.AlphaSmall46

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem wall1_complement (data : A.TerminalData B r) (input : NativeInputs A r)
    (j : ℕ) (j4 : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J*e).derivative ≠ 0)
    (gPow : A.secondG B = J^(2^j)) (dPow : B.den = e^(2^j))
    (f : EL) (hf : rho data = f^(2^(j-2))) :
    let x := terminalCoordinates A B r
    (wall1RowI x ∧ wall1Correction x ∧ lossE x ∧ WallRows_x45 (B6407LowTangent.nativeDegreeOne D) x) ∨ wall1RowII48 x ∨ (wall1RowIII x ∧ lossEven72 x ∧ wall1Correction x ∧ (EvenRow47 1068 226 776 374 272 92 372 53 98 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) ∨ EvenRows49 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) 0 0)) := by
  obtain ⟨C₄, cp, rp⟩ := rho_power_normalized data j j4 e dPow f hf
  obtain ⟨p0, bn, qn, p2, q2, r2, Tn, norm, width, cap, primitive⟩ := input
  have hw := native_terminal_wall1_complete_global_6436 data p0 bn qn p2 q2 r2 Tn norm width
    cap primitive j j4 J e Jn en df gPow dPow C₄ f cp rp
  let x := terminalCoordinates A B r
  dsimp only at hw
  push_cast at hw
  rw [denominator_coordinate (A := A) (B := B) (r := r),
    source_coordinate (A := A) (B := B) (r := r),
    u_coordinate (A := A) (B := B) (r := r)] at hw
  change (Wall1RowI_x34 x ∧ WallRows_x45 (B6407LowTangent.nativeDegreeOne D) x) ∨ Wall1RowII_x34 x ∨ (Wall1RowIII_x38 x ∧ Wall1RowLossEven72_x x ∧ Wall1RowMass_x35 x ∧ rationalDerivative f = 0) at hw
  have qeq : qDegree x-524288 = (x 18-x 19)/2 := by unfold qDegree; ring
  change (wall1RowI x ∧ wall1Correction x ∧ lossE x ∧ WallRows_x45 (B6407LowTangent.nativeDegreeOne D) x) ∨ wall1RowII48 x ∨ (wall1RowIII x ∧ lossEven72 x ∧ wall1Correction x ∧ (EvenRow47 1068 226 776 374 272 92 372 53 98 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) ∨ EvenRows49 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) 0 0))
  rcases hw with ⟨hI, ar⟩ | hII | ⟨hIII, h72, mass, hdr⟩
  · left
    unfold Wall1RowI_x34 Wall1RowI6434 at hI
    obtain ⟨hI, cor⟩ := hI
    refine ⟨?_, ?_, ?_, ar⟩
    · unfold Wall1PoleRow6435 at hI
      unfold wall1RowI uDegree yDegree
      rw [qeq]
      linarith only [hI]
    · unfold wall1Correction qDegree uDegree yDegree
      linarith only [cor]
    · exact native_terminal_lossE_global_6430 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
        j j4 J e Jn en df gPow dPow C₄ f cp rp
  · right
    left
    unfold Wall1RowII_x34 Wall1RowII6434 at hII
    unfold wall1RowII48 uDegree yDegree
    rw [qeq]
    linarith only [hII]
  · right
    right
    unfold Wall1RowIII_x38 Wall1RowIII6438 at hIII
    unfold Wall1RowLossEven72_x Wall1RowLossEven72_6430 at h72
    unfold wall1RowIII lossEven72 uDegree yDegree
    rw [qeq]
    have n1 : 0 ≤ x 5 := by simp [x, terminalCoordinates]
    have n3 : 0 ≤ x 6 := by simp [x, terminalCoordinates]
    refine ⟨by linarith only [hIII,n1,n3], by linarith only [h72], mass,?_⟩
    simpa only [natDegree_one,Nat.cast_zero] using
      third47 data ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩ 1 1 one_ne_zero one_ne_zero (freeSupport48 data) j j4 J e Jn en df gPow dPow f hf hdr

/-- The native terminal case yields one of the 64.47 leading objectives or the nonflat Hasse case at the exact maximal level. -/
theorem terminal_leading_reduction47 (input : NativeInputs A r) (zero : A.secondPhi B = 0)
    (short39 : 1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ)) ≤ 301747000+1195*(D.n3:ℤ))
    (tight42 : 1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ)) ≤ 303021000+1142*(D.n3:ℤ)) :
    terminalPrices (terminalCoordinates A B r)
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) ∨
      (let x := terminalCoordinates A B r
       wall1Correction x ∧ ((wall1RowI x ∧ lossE x ∧ Grows45 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19) (x 4+x 5) (x 5) (x 6)) ∨
         (wall1RowIII x ∧ lossEven72 x ∧ EvenRows49 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) 0 0))) := by
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 301747000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 303021000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have finish := complementary_cut rows hz hshort htight
  have even := even_cut47 rows hz hshort htight
  obtain ⟨j, J, e, _, Jn, en, _, gPow, dPow, df⟩ := A.second_exact_level B input.bn input.width
  by_cases small : j ≤ 2
  · left
    apply finish
    left
    constructor
    · have hm := native_alpha_small_power_degree46 A B input.p0 input.bn input.qn r input.p2 input.q2 input.r2
        data.R_ne input.Tn zero input.norm input.width input.cap input.primitive data input j small J e Jn en df gPow dPow
      have hs := Int.cast_le (R := ℚ).mpr hm
      push_cast at hs
      rw [denominator_coordinate (A := A) (B := B) (r := r), source_coordinate (A := A) (B := B) (r := r)] at hs
      unfold smallRow
      unfold yDegree at hs
      simp only [terminalCoordinates] at hs ⊢
      linarith only [hs]
    · have hm := native_alpha_small_power_degree47 A B input.p0 input.bn input.qn r input.p2 input.q2 input.r2
        data.R_ne input.Tn zero input.norm input.width input.cap input.primitive data input j small J e Jn en df gPow dPow
      have hs := Int.cast_le (R := ℚ).mpr hm
      push_cast at hs
      rw [denominator_coordinate (A := A) (B := B) (r := r), source_coordinate (A := A) (B := B) (r := r)] at hs
      unfold smallRow47
      unfold yDegree at hs
      simp only [terminalCoordinates] at hs ⊢
      push_cast
      linarith only [hs]
  have j3 : 3 ≤ j := by omega
  rcases rho_power_split data j j3 with ⟨eq, f, hf⟩ | ⟨j4, f, hf⟩ | ⟨l, hl, f, fd, hf⟩
  · subst j
    left
    apply even
    right
    exact ⟨fourth_three_global data input J e Jn en df gPow dPow f hf,
      fourth_three_correction data input J e Jn en df gPow dPow f hf,
      native_terminal_tsA_global_6430 data input.p0 input.bn input.qn input.p2 input.q2 input.r2
        input.Tn input.norm input.width input.cap input.primitive J e Jn en df gPow dPow,
      fourth47 data input J e Jn en df gPow dPow f hf⟩
  · rcases wall1_complement data input j j4 J e Jn en df gPow dPow f hf with h | h | h
    · obtain ⟨ri,cor,le,ar⟩ := h
      unfold WallRows_x45 WallRows45 at ar
      rcases ar with g|p|e
      · exact Or.inr ⟨cor,Or.inl ⟨ri,le,g⟩⟩
      · exact False.elim (pc_enough47 rows hz hshort htight ri cor le p)
      · exact False.elim (ec_enough47 rows hz hshort htight ri cor le e)
    · exact Or.inl (finish (Or.inr h))
    · rcases h with ⟨ri,le,cor,h|h⟩
      · exact Or.inl (even (Or.inl ⟨ri,le,cor,h⟩))
      exact Or.inr ⟨cor,Or.inr ⟨ri,le,h⟩⟩
  · left
    exact derivative_cut rows hz hshort htight (derivative_global data input j l j3 hl J e Jn en gPow dPow df f fd hf)

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

