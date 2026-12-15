import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveGlobal47
import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
import ProximityPrize.SubmissionBinaryLower.GInput47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveRes47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPencilData47
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407

-- Source unit FourthMoveChain47.lean
section UnitOfFourthMoveChain47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

def MoveRows47 (db dt:ℚ) (_count : ℕ) (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree ∨
    Prows45 degR zDen degK degU degY nLow nOne nThree ∨
    Erows45 degR zDen degK degU degY nLow nOne nThree

def MoveRowsX47 (db dt:ℚ) (count : ℕ) (x : ℕ → ℚ) : Prop :=
  MoveRows47 db dt count (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
    (x 4 + x 5) (x 5) (x 6)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

section GlobalBridge

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK

attribute [local irreducible] Ndom

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem native_terminal_rows_move47
    (data : A.TerminalData B r) (cut pole:K[X]) (cn:cut≠0) (pn:pole≠0) (moved:ChargeSupport47 data cut pole) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 469000)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)))
    (hdr : rationalDerivative root ≠ 0)
    (hRn : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom ≠ 0) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nOne : ℚ := (D.n1 : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    MoveRows47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) degR zDen degK degU degY nLow nOne nThree := by
  have all (t : Point39.Window) (range : t.bound ((2^j:ℕ):ℤ))
      (tnsp : t≠.sp)
      (hrange : t=.h512 → ((2^j:ℕ):ℤ)=512 ∨ 1024≤((2^j:ℕ):ℤ)) :
      let degR : ℚ := spatialDegree R
      let zDen : ℚ := (B.den.natDegree : ℤ)
      let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
      let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
      let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
      let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
      let nOne : ℚ := (D.n1 : ℤ)
      let nThree : ℚ := (D.n3 : ℤ)
      MoveRows47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) degR zDen degK degU degY nLow nOne nThree := by
    unfold MoveRows47
    by_cases g45 : FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root
    · by_cases s45 : FifthJet.Trial.ZeroE45 (J.map jK) (e.map jK) root
      · exact Or.inr (Or.inr (native_terminal_wall1_window_global_E45 Point39.checkedBookE45
          data p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J e Jn en df gPow dPow
          C₄ root cPow ratioPow hdr hRn t range tnsp hrange s45))
      exact Or.inr (Or.inl (native_terminal_wall1_window_global_P45 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
        t range tnsp hrange g45 s45))
    exact Or.inl (native_terminal_window_move47 data cut pole cn pn moved p0 bn qn p2 q2 r2 Tn norm
      width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
      t range tnsp hrange g45)
  by_cases hj4 : j=4
  · subst j
    exact all .h16 (by simp [Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
  by_cases hj5 : j=5
  · subst j
    exact all .h32 (by simp [Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
  by_cases hj6 : j=6
  · subst j
    exact all .h64 (by simp [Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
  by_cases mid : j≤8
  · have range : Point39.Window.h128.bound ((2^j:ℕ):ℤ) := by
      have h : j=7 ∨ j=8 := by omega
      rcases h with rfl|rfl <;> simp [Point39.Window.bound]
    exact all _ range (fun h => by cases h) (fun h => by cases h)
  have h9 : 9 ≤ j := by omega
  have h512 : (512:ℕ) ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) h9
  have range : Point39.Window.h512.bound ((2^j : ℕ) : ℤ) := by
    unfold Point39.Window.bound
    exact_mod_cast h512
  refine all _ range (fun h => by cases h) ?_
  intro _
  by_cases hj9 : j=9
  · left; subst j; norm_num
  right
  have h1024 : (1024:ℕ) ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10≤ j)
  exact_mod_cast h1024

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Cuts

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R
open ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

section GlobalBridgeCuts
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem native_terminal_complete_move47
    (data : A.TerminalData B r) (cut pole:K[X]) (cn:cut≠0) (pn:pole≠0) (moved:ChargeSupport47 data cut pole) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 469000)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    (Wall1RowI6434 degR zDen degK degU degY nLow nThree ∧
      MoveRows47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) degR zDen degK degU degY nLow ((D.n1 : ℤ) : ℚ) nThree) ∨
    Wall1RowII6434 degR zDen degK degU degY nLow nThree ∨
    (Wall1RowIII6438 degR zDen degK degU degY nLow nThree ((D.n1 : ℤ) : ℚ) ∧
      Wall1RowLossEven72_6430 degR zDen degK degU degY nLow nThree ∧
      Wall1RowMass6435 degR zDen degK degU degY nLow nThree ∧ rationalDerivative root = 0) := by
  by_cases hdr : rationalDerivative root = 0
  · exact Or.inr (Or.inr ⟨
      native_terminal_wall1_III_global_6438 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
      native_terminal_wall1_lossEven72_global_6430 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
      native_terminal_wall1_mass_global_6435 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow, hdr⟩)
  · by_cases hR : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom = 0
    · exact Or.inr (Or.inl (native_terminal_wall1_II_global_6434 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR))
    · exact Or.inl ⟨native_terminal_wall1_I_global_6434 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR,
        native_terminal_rows_move47 data cut pole cn pn moved p0 bn qn p2 q2 r2 Tn norm
          width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR⟩

end GlobalBridgeCuts


end ProximityPrize.SubmissionBinaryLower.B6430Wall1Cuts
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

private theorem move_complement47 (data : A.TerminalData B r) (cut pole:K[X]) (cn:cut≠0) (pn:pole≠0) (moved:ChargeSupport47 data cut pole) (input : NativeInputs A r)
    (j : ℕ) (j4 : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J*e).derivative ≠ 0)
    (gPow : A.secondG B = J^(2^j)) (dPow : B.den = e^(2^j))
    (f : EL) (hf : rho data = f^(2^(j-2))) :
    let x := terminalCoordinates A B r
    (wall1RowI x ∧ wall1Correction x ∧ lossE x ∧ MoveRowsX47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) x) ∨ wall1RowII x ∨ (wall1RowIII x ∧ lossEven72 x ∧ wall1Correction x ∧ EvenRows47 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ)) := by
  obtain ⟨C₄, cp, rp⟩ := rho_power_normalized data j j4 e dPow f hf
  obtain ⟨p0, bn, qn, p2, q2, r2, Tn, norm, width, cap, primitive⟩ := input
  have hw := native_terminal_complete_move47 data cut pole cn pn moved p0 bn qn p2 q2 r2 Tn norm width
    cap primitive j j4 J e Jn en df gPow dPow C₄ f cp rp
  let x := terminalCoordinates A B r
  dsimp only at hw
  push_cast at hw
  rw [denominator_coordinate (A := A) (B := B) (r := r),
    source_coordinate (A := A) (B := B) (r := r),
    u_coordinate (A := A) (B := B) (r := r)] at hw
  change (Wall1RowI_x34 x ∧ MoveRowsX47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) x) ∨ Wall1RowII_x34 x ∨ (Wall1RowIII_x38 x ∧ Wall1RowLossEven72_x x ∧ Wall1RowMass_x35 x ∧ rationalDerivative f = 0) at hw
  have qeq : qDegree x-524288 = (x 18-x 19)/2 := by unfold qDegree; ring
  change (wall1RowI x ∧ wall1Correction x ∧ lossE x ∧ MoveRowsX47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) x) ∨ wall1RowII x ∨ (wall1RowIII x ∧ lossEven72 x ∧ wall1Correction x ∧ EvenRows47 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ))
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
    unfold wall1RowII uDegree yDegree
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
    exact ⟨by linarith only [hIII,n1,n3], by linarith only [h72], mass,
      third47 data ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩ j j4 J e Jn en df gPow dPow f hf hdr⟩

/-- The native terminal case yields one of the 64.47 leading objectives or the nonflat Hasse case at the exact maximal level. -/
theorem terminal_move_reduction47 (cut pole:K[X]) (cn:cut≠0) (pn:pole≠0) (moved:∀data:A.TerminalData B r,ChargeSupport47 data cut pole) (input : NativeInputs A r) (zero : A.secondPhi B = 0)
    (short39 : 1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ)) ≤ 299825000+1195*(D.n3:ℤ))
    (tight42 : 1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ)) ≤ 301000000+1142*(D.n3:ℤ)) :
    terminalPrices (terminalCoordinates A B r)
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) ∨
      (let x := terminalCoordinates A B r
       wall1RowI x ∧ wall1Correction x ∧ lossE x ∧ GrowsMove47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19) (x 4+x 5) (x 5) (x 6)) := by
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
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
  · rcases move_complement47 data cut pole cn pn (moved data) input j j4 J e Jn en df gPow dPow f hf with h | h | h
    · obtain ⟨ri,cor,le,ar⟩ := h
      unfold MoveRowsX47 MoveRows47 at ar
      rcases ar with g|p|e
      · exact Or.inr ⟨ri,cor,le,g⟩
      · exact False.elim (pc_enough47 rows hz hshort htight ri cor le p)
      · exact False.elim (ec_enough47 rows hz hshort htight ri cor le e)
    · exact Or.inl (finish (Or.inr h))
    · exact Or.inl (even (Or.inl h))
  · left
    exact derivative_cut rows hz hshort htight (derivative_global data input j l j3 hl J e Jn en gPow dPow df f fd hf)

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthMoveChain47

-- Source unit FourthMoveArea47.lean
section UnitOfFourthMoveArea47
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

open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 42000000

theorem move_area47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (db dt du ix sl : ℚ) (dn:0≤ db) (tn:0≤ dt) (un:0 ≤ du) (ixn:0 ≤ ix) (sln:0 ≤ sl)
    (ht : z+4*dt ≤ x 8)
    (ha : x 8+4*ix+sl≤ x 1) (hb : x 9+2*ix+sl+2≤ x 1)
    (hm : x 10+4*ix+sl+5≤2*x 1)
    (ar : GrowsMove47 db (2*dt+du) (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) (ee : ℚ) (en : 0≤ ee)
    (tail : 1000000*x 1+2417031*x 4+1208394*x 5-1109437*x 6-74473*z+23848*ee < 277548000000) :
    2*(db+dt+ix)+du≤1266 ∧ 325223020740072-1085524375*x 1-3104700318*x 4-1065256734*x 5+
      1302626789*x 6+13500000*ee+7000000*(ee+x 4+x 5+x 6)+8223387500*db+10000000000*dt+8580000000*ix+1086000000*(sl+du) ≤ 5050000000000 := by
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · cases ar <;> constructor <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> constructor <;> linarith

theorem move_area_cap47 (cut T₀ U:K[X]) (cn:cut≠0) (tn:T₀≠0) (un:U≠0)
    (input:NativeInputs A r)
    (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤299825000+1195*(D.n3:ℤ))
    (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤301000000+1142*(D.n3:ℤ))
    (bad:¬CrossObjective6430 D) (zero:A.secondPhi B=0) (moved:∀data:A.TerminalData B r,ChargeSupport47 data cut (T₀^2*U))
    (ix sl : ℕ)
    (ht : (denominator (D.gj 2)).natDegree+4*T₀.natDegree ≤ (D.gj 2).natDegree)
    (ha : (D.gj 2).natDegree+4*ix+sl+5242874≤ D.W_F)
    (hb : (D.gj 1).natDegree+2*ix+sl+2+5242874≤2097152+D.W_F)
    (hm : spatialDegree (nativeDeterminantValue p q r)+4*(ix:ℤ)+(sl:ℤ)+5≤2*((D.W_F:ℤ)-5242874))
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000) :
    2*(cut.natDegree+T₀.natDegree+ix)+U.natDegree≤1266 ∧
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+13500000*(B6407H16Total.nativeExceptional D:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+
        (D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8223387500*(cut.natDegree:ℤ)+10000000000*(T₀.natDegree:ℤ)+8580000000*(ix:ℤ)+1086000000*((sl:ℤ)+(U.natDegree:ℤ)) ≤ 5050000000000 := by
  have no : ¬ terminalPrices (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) := by
    intro obj
    apply bad
    unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂ | h₃
    · left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right; left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨ri,cor,le,proof⟩ := (terminal_move_reduction47 cut (T₀^2*U) cn (mul_ne_zero (pow_ne_zero _ tn) un) moved input zero short39 tight42).resolve_left no
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 277188 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  rw [natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at proof
  push_cast at proof
  have d := move_area47 rows hz hshort htight ri cor le cut.natDegree T₀.natDegree U.natDegree ix sl
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by simp only [terminalCoordinates];exact_mod_cast ht)
    (by simp only [terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr ha;push_cast at xx;linarith only [xx])
    (by simp only [terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr hb;push_cast at xx;linarith only [xx])
    (by simp only [terminalCoordinates];have xx:=Int.cast_le (R:=ℚ) |>.mpr hm;push_cast at xx ⊢;exact xx)
    proof cheap
    (B6407H16Total.nativeExceptional D) (by positivity) (by
      have c := Int.cast_lt (R:=ℚ).mpr tail
      simp only [terminalCoordinates]
      push_cast at c ⊢
      exact c)
  obtain ⟨de,dd⟩:=d
  refine ⟨by exact_mod_cast de,?_⟩
  apply (Int.cast_le (R:=ℚ)).mp
  simp only [terminalCoordinates] at dd
  push_cast at dd ⊢
  exact dd
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthMoveArea47

-- Source unit FourthMoveFactors47.lean
section UnitOfFourthMoveFactors47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
namespace Motion47

theorem nm47 : Ndom ≠ 0 := by
  intro hn
  have v := B6407ExteriorNative.locator_degree
  rw [hn,natDegree_zero] at v
  omega

theorem inh (p:K[X]) (h:p≠0) : planeMap p≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

noncomputable def omegaM (q:K[X]) : K[X] := (Ndom*q).derivative
noncomputable def jM (a b q:K[X]) : K[X] := ((a*b)*(Ndom*q)).derivative
noncomputable def hM (p q r:K[X]) : K[X] := p^2+q*r

theorem omegaM_eq (A : NativeAlphaData s p q R T) :
    planeMap (omegaM q)=(planeMap A.G)^2*A.Q^2 := by
  have h : planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  rw [omegaM,←rationalDerivative_algebraMap,map_mul,h,
    show planeMap Ndom*(A.layer.next*(planeMap A.G)^2)=
      (planeMap A.G)^2*(planeMap Ndom*A.layer.next) by ring,
    rationalDerivative_mul,rationalDerivative_square,zero_mul,zero_add]
  rfl

theorem jM_eq (A : NativeAlphaData s p q R T) :
    planeMap (jM (D.gj 2) (D.gj 1) q)=(planeMap Ndom*A.layer.next*planeMap A.G)^2*A.P^2 := by
  have h : planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  have ab : planeMap (D.gj 2*D.gj 1)=planeMap Ndom*nativeBetaCoefficient D := by
    unfold nativeBetaCoefficient
    rw [mul_comm (planeMap Ndom),div_mul_cancel₀ _ (inh _ nm47)]
  have fac : nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y:=A.layer.factor
  rw [jM,←rationalDerivative_algebraMap,map_mul,ab.trans (congrArg (planeMap Ndom * ·) fac),(map_mul planeMap Ndom q).trans (congrArg (planeMap Ndom * ·) h),
    show planeMap Ndom*(A.layer.next^2*planeMap A.Y)*
      (planeMap Ndom*(A.layer.next*(planeMap A.G)^2))=
      (planeMap Ndom*A.layer.next*planeMap A.G)^2*(A.layer.next*planeMap A.Y) by ring,
    rationalDerivative_mul,rationalDerivative_square,zero_mul,zero_add]
  rfl

theorem hM_eq (data:A.TerminalData B r) :
    planeMap (hM p q r)=(planeMap Ndom)^2*A.terminalK^2 := by
  have h:=data.det
  unfold nativeDeterminantValue at h
  rw [hM,map_add,map_mul,map_pow,(div_eq_iff (pow_ne_zero 2 (inh _ nm47))).mp h,mul_comm]

theorem Gne (A:NativeAlphaData s p q R T) (qn:q≠0) : planeMap A.G≠0 := by
  have h : planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  intro z
  exact inh _ qn (by rw [h,z];ring)

theorem Pnne (data:A.TerminalData B r) : A.P≠0 := by
  intro z
  have eq:=A.cross_eq B
  rw [z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (inh _ data.cross_ne)) eq.symm

theorem Qnne (data:A.TerminalData B r) : A.Q≠0 := by
  have e : A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian
  rw [e]
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (inh _ data.secondG_ne))

theorem factors_ne (data:A.TerminalData B r) (qn:q≠0) :
    hM p q r≠0 ∧ omegaM q≠0 ∧ jM (D.gj 2) (D.gj 1) q≠0 := by
  refine ⟨?_,?_,?_⟩
  · intro hn
    have e:=hM_eq data
    rw [hn,map_zero] at e
    exact mul_ne_zero (pow_ne_zero 2 (inh _ nm47)) (pow_ne_zero 2 data.root_ne) e.symm
  · intro hn
    have e:=omegaM_eq A
    rw [hn,map_zero] at e
    exact mul_ne_zero (pow_ne_zero 2 (Gne A qn)) (pow_ne_zero 2 (Qnne data)) e.symm
  · intro hn
    have e:=jM_eq A
    rw [hn,map_zero] at e
    exact mul_ne_zero (pow_ne_zero 2
      (mul_ne_zero (mul_ne_zero (inh _ nm47) A.layer.next_ne) (Gne A qn)))
      (pow_ne_zero 2 (Pnne data)) e.symm

end Motion47

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthMoveFactors47

-- Source unit FourthMoveOrders47.lean
section UnitOfFourthMoveOrders47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
namespace Motion47

noncomputable abbrev ordK (x:L) (p:K[X]) := ord x (ext (planeMap p))
noncomputable abbrev ordE (x:L) (p:E) := ord x (ext p)
theorem lift {a:E} (an:a≠0) : ext a≠0 := (_root_.map_ne_zero ext).mpr an

theorem om (x:L) {a b:E} (an:a≠0) (bn:b≠0) :
    ordE x (a*b)=ordE x a+ordE x b := by
  unfold ordE
  rw [map_mul,ord_mul x (lift an) (lift bn)]

theorem opw (x:L) {a:E} (an:a≠0) (n:ℕ) :
    ordE x (a^n)=(n:ℤ)*ordE x a := by
  unfold ordE
  rw [map_pow,ord_pow x (lift an)]

theorem km (x:L) {a b:K[X]} (an:a≠0) (bn:b≠0) :
    ordK x (a*b)=ordK x a+ordK x b := by
  change ordE x _=_
  rw [map_mul,om x (inh _ an) (inh _ bn)]

theorem kpw (x:L) {a:K[X]} (an:a≠0) (n:ℕ) :
    ordK x (a^n)=(n:ℤ)*ordK x a := by
  change ordE x _=_
  rw [map_pow,opw x (inh _ an)]

structure MoveLoc (D:KerD45Data) (p q r:K[X]) (x:L) (d:ℤ) : Prop where
  nm : ordK x Ndom=0
  b : ordK x (D.gj 1)=ordK x (D.gj 2)+2*d
  ql : ordK x q=ordK x (D.gj 2)+d
  hl : ordK x (hM p q r)=2*ordK x (D.gj 2)+4*d
  jl : ordK x (jM (D.gj 2) (D.gj 1) q)=3*(ordK x (D.gj 2)+d)
  wl : ordK x (omegaM q)=ordK x (D.gj 2)+d

theorem MoveLoc.raw (data:A.TerminalData B r) (qn:q≠0)
    {x:L} {d m:ℤ} (w:MoveLoc D p q r x d)
    (pr:TerminalPointRows .exterior (data.pointNumbers x m)) :
    MoveRaw47 d .exterior (data.pointNumbers x m) := by
  obtain ⟨nm,b,ql,hl,jl,wl⟩:=w
  have mg:=Gne A qn
  have nx:=A.layer.next_ne
  have mn:=inh _ nm47
  have cp:=Pnne data
  have cq:=Qnne data
  have nz:=inh _ data.secondG_ne
  have hn:=inh _ (factors_ne data qn).1
  have hD : ordE x (nativeDeterminantValue p q r) = 2*ordK x (D.gj 2)+4*d := by
    have e : nativeDeterminantValue p q r*(planeMap Ndom)^2=planeMap (hM p q r) := by
      rw [data.det,hM_eq data,mul_comm]
    have hn' : nativeDeterminantValue p q r≠0 := by
      rw [data.det]
      exact pow_ne_zero _ data.root_ne
    have ee:=congrArg (ordE x) e
    rw [om x hn' (pow_ne_zero _ mn),opw x mn] at ee
    change ordE x (planeMap Ndom)=_ at nm
    change ordE x (planeMap (hM p q r))=_ at hl
    rw [hl,nm] at ee
    simpa using ee
  have e1:=congrArg (ordE x) (jM_eq A)
  rw [om x (pow_ne_zero _ (mul_ne_zero (mul_ne_zero mn nx) mg))
      (pow_ne_zero _ cp),opw x (mul_ne_zero (mul_ne_zero mn nx) mg),opw x cp,
    om x (mul_ne_zero mn nx) mg,om x mn nx] at e1
  have e2:=congrArg (ordE x) (omegaM_eq A)
  rw [om x (pow_ne_zero _ mg) (pow_ne_zero _ cq),opw x mg,opw x cq] at e2
  have qq : A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian
  rw [qq,om x B.next_ne (pow_ne_zero _ nz),opw x nz] at e2
  have i1:=pr.first_factor
  have i2:=pr.first_source_simple
  have i3:=pr.second_factor
  have i4:=pr.second_source_simple
  have i5:=pr.wronskian
  change ordK x (D.gj 2)+(ordK x (D.gj 1)-ordK x Ndom)=2*ordE x A.layer.next+ordK x A.Y at i1
  change ordK x A.Y=0 ∨ ordK x A.Y=1 at i2
  change ordE x A.layer.next=2*ordE x B.next+_ at i3
  change ordK x q=ordE x A.layer.next+2*ordE x (planeMap A.G) at i5
  change ordE x (planeMap Ndom)=_ at nm
  change ordE x (planeMap (jM (D.gj 2) (D.gj 1) q))=_ at jl
  change ordE x (planeMap (omegaM q))=_ at wl
  rw [nm,jl] at e1
  rw [wl] at e2
  have nh : ordK x Ndom=0:=nm
  rw [nh] at i1
  refine ⟨rfl,rfl,?_,hD,ql,?_,?_⟩
  · change ordK x (D.gj 1)-ordK x Ndom=_
    rw [nh,sub_zero]; exact b
  · change 2*ordE x A.P=ordK x (D.gj 2)+d
    omega
  · change ordE x (planeMap (A.secondG B))=0
    omega

end Motion47

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthMoveOrders47

-- Source unit FourthMoveDisc47.lean
section UnitOfFourthMoveDisc47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47
theorem move_disc_aux47 (A G g U V P Q C D : K[X])
    (gn : g≠0) (gp : g*P=Q^2)
    (e : g^2*V^4*C+g^2*U^4*D+A*P^2+G*g^2*U^2*V^2*P=0) :
    V^8*discr A (G*g*U^2) C=U^8*discr A (G*g*V^2) D := by
  have pm : g*(A*G*P).derivative=P*(A*G*g).derivative := by
    have d := congrArg derivative gp
    rw [derivative_square,derivative_mul] at d
    rw [derivative_mul,derivative_mul (f:=A*G) (g:=g)]
    linear_combination A*G*d - A*G*g.derivative*P*CharTwo.two_eq_zero (R:=K[X])
  have ec : g^2*(V^4*(A*C)+U^4*(A*D)+U^2*V^2*(A*G*P))= (A*P)^2 := by
    linear_combination A*e - (A*P)^2*CharTwo.two_eq_zero (R:=K[X])
  have dc := congrArg derivative ec
  rw [derivative_square,derivative_mul,derivative_square,zero_mul,zero_add,
    derivative_add,derivative_add,derivative_mul (f:=V^4),derivative_fourth,
    zero_mul,zero_add,derivative_mul (f:=U^4),derivative_fourth,zero_mul,zero_add,
    derivative_mul (f:=U^2*V^2),derivative_mul (f:=U^2),derivative_square,derivative_square,
    zero_mul,mul_zero,zero_add,zero_mul,zero_add] at dc
  have cd := (mul_eq_zero.mp dc).resolve_left (pow_ne_zero _ gn)
  have ed : g^2*(V^4*(G*g*C)+U^4*(G*g*D))+P^2*(A*G*g)=
      (G*g*U*V)^2*Q^2 := by
    rw [←gp]
    linear_combination G*g*e-(G*g*U*V)^2*(g*P)*CharTwo.two_eq_zero (R:=K[X])
  have dd := congrArg derivative ed
  simp only [derivative_add,derivative_mul,derivative_square,derivative_fourth,
     zero_mul,mul_zero,zero_add,add_zero] at dd
  have dd' : g^2*(V^4*(G*g*C).derivative+U^4*(G*g*D).derivative)+
      P^2*(A*G*g).derivative=0 := by
    simpa only [derivative_mul] using dd
  have ee : V^4*(A*C).derivative=U^4*(A*D).derivative+U^2*V^2*(A*G*P).derivative := by
    linear_combination cd-(U^4*(A*D).derivative+
      U^2*V^2*(A*G*P).derivative)*CharTwo.two_eq_zero (R:=K[X])
  have norm (X₁ X₂ : K[X]) :
      discr A (G*g*X₁^2) X₂=(A*X₂).derivative^2+
        X₁^4*(A*G*g).derivative*(G*g*X₂).derivative := by
    unfold discr
    rw [show A*(G*g*X₁^2)=A*G*g*X₁^2 by ring,
        show G*g*X₁^2*X₂=G*g*X₂*X₁^2 by ring,
        derivative_mul (f:=A*G*g),derivative_square,mul_zero,add_zero,
        derivative_mul (f:=G*g*X₂),derivative_square,mul_zero,add_zero]
    ring
  rw [norm,norm]
  have e2 := congrArg (fun t:K[X] => t^2) ee
  change (_ : K[X])^2=(_+_)^2 at e2
  rw [add_pow_char _ _ 2] at e2
  have p2 := congrArg (fun t:K[X] => t^2) pm
  change (_ : K[X])^2=_^2 at p2
  apply mul_left_cancel₀ (pow_ne_zero 2 gn)
  linear_combination g^2*e2 + U^4*V^4*p2+U^4*V^4*(A*G*g).derivative*dd' -
    (g^2*U^8*V^4*(A*G*g).derivative*(G*g*D).derivative)*CharTwo.two_eq_zero (R:=K[X])

theorem move_disc_z47 (z : K) (hz : z∈S) :
    discr (f.a z) (f.H*f.b z) (f.c z) =
      (j.h z)^4*discr j.A (f.H*p.g*(p.r z)^2) (j.Pz z) := by
    rw [j.ea _ hz,p.br z hz,show f.c z=j.h z*j.Pz z from j.ec _ hz]
    have rule (h u v : K[X]) : (h*u*(h*v)).derivative=h^2*(u*v).derivative := by
      rw [show h*u*(h*v)=h^2*(u*v) by ring,derivative_mul,
        derivative_square,zero_mul,zero_add]
    rw [show f.H*(j.h z*p.g*(p.r z)^2)=j.h z*(f.H*p.g*(p.r z)^2) by ring]
    unfold discr
    rw [rule,rule,rule]
    ring
theorem move_disc_transport47 (z y:K) (hz:z∈S) (hy:y∈S) :
    (j.h z)^4*(p.r z)^8*discr (f.a y) (f.H*f.b y) (f.c y) =
      (j.h y)^4*(p.r y)^8*discr (f.a z) (f.H*f.b z) (f.c z) := by
  let c:=x q y+x q z
  have gp : p.g*(j.P*c^2)=(p.L*c)^2 := by rw [←mul_assoc,p.lp,mul_pow]
  have e:p.g^2*p.r z^4*j.Pz y+p.g^2*p.r y^4*j.Pz z+j.A*(j.P*c^2)^2+
      f.H*p.g^2*p.r y^2*p.r z^2*(j.P*c^2)=0 := by
    unfold c
    rw [mul_pow,←pow_mul]
    exact (by convert Reduced.pair_p (p:=p) y z using 1;ring)
  have f0:=move_disc_aux47 _ _ _ _ _ _ _ _ _ p.gn gp e
  rw [p.move_disc_z47 _ hz,p.move_disc_z47 _ hy]
  linear_combination (j.h z)^4*(j.h y)^4*f0

theorem move_prod47 (z:K) (hz:z∈S) :
    f.a z*(f.H*f.b z)=p.xh z^2*(j.A*f.H*p.g) := by
  rw [j.ea _ hz,p.br z hz,xh]
  ring

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMoveDisc47

-- Source unit FourthMoveTransport47.lean
section UnitOfFourthMoveTransport47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47

theorem move_derive47 {A B C D:K[X]} (f0:(A*B).derivative=0)
    (an:A≠0) (e:A*C=B*D) : A*C.derivative=B*D.derivative := by
  apply mul_left_cancel₀ an
  have t:=congrArg derivative (show A^2*C=A*B*D by linear_combination A*e)
  rw [derivative_mul,derivative_square,zero_mul,zero_add,derivative_mul (f:=A*B),
    f0,zero_mul,zero_add] at t
  convert t using 1 <;> ring

theorem move_q47 {z y:K} (hz:z∈S) (hy:y∈S) (m n:K[X])
    (m2:m^2=(f.a z*(f.H*f.b z)).derivative)
    (n2:n^2=(f.a y*(f.H*f.b y)).derivative) : p.xh z*n=p.xh y*m := by
  rw [p.move_prod47 _ hz,derivative_mul,derivative_square,zero_mul,zero_add] at m2
  rw [p.move_prod47 _ hy,derivative_mul,derivative_square,zero_mul,zero_add] at n2
  apply Twin.sq_inj47
  rw [mul_pow,mul_pow,m2,n2]
  ring

theorem move_omega47 {z y:K} (flat:p.d z y=0) (zn:p.xh z≠0) {m n:K[X]}
    (e:p.xh z*n=p.xh y*m) : p.xh z*omegaM n=p.xh y*omegaM m := by
  apply move_derive47 flat zn
  linear_combination Ndom*e

theorem move_j47 {z y:K} (hz:z∈S) (hy:y∈S)
    (flat:p.d z y=0) (zn:p.xh z≠0) {m n:K[X]}
    (e:p.xh z*n=p.xh y*m) :
    p.xh z^3*jM (f.a y) (f.H*f.b y) n=p.xh y^3*jM (f.a z) (f.H*f.b z) m := by
  apply move_derive47 _ (pow_ne_zero _ zn)
  · rw [p.move_prod47 _ hz,p.move_prod47 _ hy]
    linear_combination (p.xh z)^2*(p.xh y)^2*(j.A*f.H*p.g)*Ndom*e
  · rw [←mul_pow,derivative_pow]
    unfold Pencil.d at flat
    rw [flat,mul_zero]

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMoveTransport47

-- Source unit FourthMoveMark47.lean
section UnitOfFourthMoveMark47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

theorem kroot47 (x:L₀) {a:K[X]} (an:a≠0) :
    0< ordK x a ↔ (a.map ι₀).eval x=0 := by
  unfold ordK
  rw [extended_polynomial_order,Int.natCast_pos,rootMultiplicity_pos
    ((Polynomial.map_ne_zero_iff (ι₀).injective).mpr an)]
  rfl

theorem kpos47 (x:L₀) (a:K[X]) : 0≤ ordK x a := by
  unfold ordK
  rw [extended_polynomial_order]
  positivity

theorem kcop47 {x:L₀} {a b:K[X]} (an:a≠0) (c:IsCoprime a b) (h:ordK x a≠0) :
    ordK x b=0 := by
  have ha := (kroot47 x an).mp (lt_of_le_of_ne (kpos47 x a) (Ne.symm h))
  have hb : (b.map ι₀).eval x≠0 := by
    intro hz
    obtain ⟨u,v,e⟩:=c
    have hh := congrArg (fun p:K[X]=>(p.map ι₀).eval x) e
    simp only [Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,ha,hz,
      mul_zero,add_zero,Polynomial.map_one,eval_one] at hh
    exact zero_ne_one hh
  have bn:b≠0:=by intro he;rw [he,Polynomial.map_zero,eval_zero] at hb;contradiction
  exact le_antisymm (not_lt.mp (mt (kroot47 x bn).mp hb)) (kpos47 x b)

theorem kout47 {x:L₀} {k:TerminalSiteKind} (h:TerminalSiteAt D x k)
    (n:ordK x Ndom=0) : k=.exterior := by
  have no (i:I) (e:x=ι₀ (BinaryIRSProfile.domain i)) : False := by
    have m:0< ordK x Ndom := by
      rw [kroot47 x nm47,e,eval_map,eval₂_at_apply,locator_root,map_zero]
    omega
  cases h <;> first | rfl | exact False.elim (no _ (by assumption))

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMoveMark47

-- Source unit FourthMoveSeed47.lean
section UnitOfFourthMoveSeed47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47

local notation "L₀" => AlgebraicClosure K

def dj47 (f:Family47 S q) (y:K) := discr (f.a y) (f.H*f.b y) (f.c y)
def uj47 (f:Family47 S q) (y:K) (m:K[X]) := jM (f.a y) (f.H*f.b y) m
def wj47 (p:j.Pencil) (z:K) (m:K[X]) := Ndom*j.A*p.g*f.H*p.xh z*m*dj47 f z*omegaM m*uj47 f z m

structure Spec47 (z:K) (m:K[X]) : Prop where
  good : p.Good z
  m2 : m^2=(f.a z*(f.H*f.b z)).derivative
  mn : m≠0
  dn : dj47 f z≠0
  onz : omegaM m≠0
  jnz : uj47 f z m≠0

variable {p} {z y:K} {m n:K[X]}

theorem dj_square47 {u v w:K[X]} {s:KerD45Syzygy D} {wR:f.Rich} {R T:RatK}
    {A:NativeAlphaData s u v R T}
    (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w) :
    dj47 f y=hM u v w ^2 := by
  unfold dj47 discr hM
  rw [b.a,b.b,b.c,←h.p2,←h.q2,←h.r2,add_pow_char _ _ 2,mul_pow]

theorem spec47 {u v w:K[X]} {s:KerD45Syzygy D} {wR:f.Rich} {R T:RatK}
    {A:NativeAlphaData s u v R T}
    {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
    (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w)
    (data:A.TerminalData B w) (g:p.Good y) : p.Spec47 y v := by
  obtain ⟨hn,on,jn⟩:=factors_ne data h.qn
  refine ⟨g,by rw [b.a,b.b,h.q2],h.qn,?_,on,?_⟩
  · rw [dj_square47 b h]
    exact pow_ne_zero _ hn
  · rw [uj47,b.a,b.b]
    exact jn

theorem Spec47.xhn (s:p.Spec47 z m) : p.xh z≠0 :=
  mul_ne_zero (j.hn z s.good.mem) s.good.rn

theorem Spec47.wn (s:p.Spec47 z m) : p.wj47 z m≠0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero nm47 j.an) p.gn) f.hn) s.xhn) s.mn) s.dn)
    s.onz) s.jnz

theorem Spec47.cap (s:p.Spec47 z m) : (p.wj47 z m).natDegree≤40000000 := by
  have ha:=f.ad z s.good.mem
  have hb:=f.bd z s.good.mem
  have hc:=f.cd z s.good.mem
  have hh:=f.hd
  have dh:=f.hu
  have da:=j.ad
  have dg:=p.gd
  have dn47 (a:K[X]) : a.derivative.natDegree≤ a.natDegree := (natDegree_derivative_le _).trans (Nat.sub_le _ _)
  have dm : m.natDegree≤3000000:=by
    have d:=congrArg natDegree s.m2
    rw [natDegree_pow] at d
    have e:=natDegree_derivative_le (f.a z*(f.H*f.b z))
    have v:=natDegree_mul_le (p:=f.a z) (q:=f.H*f.b z)
    have w:=natDegree_mul_le (p:=f.H) (q:=f.b z)
    omega

  have s1:=p.xhd s.good
  have nd:=locator_degree
  have mm (a b:K[X]) : (a*b).natDegree≤ a.natDegree+b.natDegree:=natDegree_mul_le
  have s2 := (dn47 (Ndom*m)).trans (mm Ndom m)
  have f1 := mm f.H (f.b z)
  have f2 := mm (f.a z) (f.H*f.b z)
  have s3 := (dn47 ((f.a z*(f.H*f.b z))*(Ndom*m))).trans
      ((mm _ _).trans (Nat.add_le_add (mm _ _) (mm _ _)))
  have d1 := (dn47 (f.a z*f.c z)).trans (mm _ _)
  have d2 := (dn47 (f.a z*(f.H*f.b z))).trans (mm _ _)
  have d3 := (dn47 (f.H*f.b z*f.c z)).trans (mm _ _)
  have d4 : (dj47 f z).natDegree≤10000000:=by
    unfold dj47 discr
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_pow];omega
    · exact (mm _ _).trans (by omega)
  unfold wj47
  have k := mm Ndom j.A
  have k1 := mm (Ndom*j.A) p.g
  have k2 := mm (Ndom*j.A*p.g) f.H
  have k3 := mm (Ndom*j.A*p.g*f.H) (p.xh z)
  have k4 := mm (Ndom*j.A*p.g*f.H*p.xh z) m
  have k5 := mm (Ndom*j.A*p.g*f.H*p.xh z*m) (dj47 f z)
  have k6 := mm (Ndom*j.A*p.g*f.H*p.xh z*m*dj47 f z) (omegaM m)
  apply (mm _ _).trans
  simp only [uj47,omegaM,jM] at *
  omega

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMoveSeed47

-- Source unit FourthMoveLocal47.lean
section UnitOfFourthMoveLocal47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47

local notation "L₀" => AlgebraicClosure K
variable {p} {z y:K} {m n:K[X]}

theorem Spec47.local47 (s:p.Spec47 z m) (t:p.Spec47 y n)
    (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
    (α:L₀) (h:ordK α (p.r y)≠0) :
    ordK α Ndom=0 ∧
    ordK α (f.a y)=ordK α (j.h y) ∧
    ordK α (f.H*f.b y)=ordK α (f.a y)+2*ordK α (p.r y) ∧
    ordK α n=ordK α (f.a y)+ordK α (p.r y) ∧
    ordK α (dj47 f y)=4*ordK α (f.a y)+8*ordK α (p.r y) ∧
    ordK α (uj47 f y n)=3*(ordK α (f.a y)+ordK α (p.r y)) ∧
    ordK α (omegaM n)=ordK α (f.a y)+ordK α (p.r y) := by
  have cop {u:K[X]} (b:IsCoprime (p.r y) u) : ordK α u=0 := kcop47 t.good.rn b h
  unfold wj47 at c
  have cj:=cop c.of_mul_right_right
  have c1:=c.of_mul_right_left
  have co:=cop c1.of_mul_right_right
  have c2:=c1.of_mul_right_left
  have cd:=cop c2.of_mul_right_right
  have c3:=c2.of_mul_right_left
  have cm:=cop c3.of_mul_right_right
  have c4:=c3.of_mul_right_left
  have cx:=cop c4.of_mul_right_right
  have c5:=c4.of_mul_right_left
  have ch:=cop c5.of_mul_right_right
  have c6:=c5.of_mul_right_left
  have cg:=cop c6.of_mul_right_right
  have c7:=c6.of_mul_right_left
  have ca:=cop c7.of_mul_right_right
  have cn:=cop c7.of_mul_right_left

  have a : ordK α (f.a y)=ordK α (j.h y) := by
    rw [j.ea _ t.good.mem,km α (j.hn _ t.good.mem) j.an,ca,add_zero]
  have eq:=p.move_q47 s.good.mem t.good.mem m n s.m2 t.m2
  have ea : ordK α (p.xh y)=ordK α (f.a y)+ordK α (p.r y) := by
    rw [xh,km α (j.hn _ t.good.mem) t.good.rn,a]
  refine ⟨cn,a,?_,?_,?_,?_,?_⟩
  · rw [p.br _ t.good.mem,a,km α f.hn
       (mul_ne_zero (mul_ne_zero (j.hn _ t.good.mem) p.gn) (pow_ne_zero _ t.good.rn)),
       km α (mul_ne_zero (j.hn _ t.good.mem) p.gn) (pow_ne_zero _ t.good.rn),
       km α (j.hn _ t.good.mem) p.gn,kpw α t.good.rn,ch,cg]
    norm_num
  · have e:=congrArg (ordK α) eq
    rw [km α s.xhn t.mn,km α t.xhn s.mn,cx,ea,cm,zero_add,add_zero] at e
    exact e
  · have e:=congrArg (ordK α) (p.move_disc_transport47 z y s.good.mem t.good.mem)
    change ordK α (_*_*dj47 f y)=ordK α (_*_*dj47 f z) at e
    have zhn:=j.hn _ s.good.mem
    have yhn:=j.hn _ t.good.mem
    have zr:=s.good.rn
    have yr:=t.good.rn
    rw [km α (mul_ne_zero (pow_ne_zero _ zhn) (pow_ne_zero _ zr)) t.dn,
        km α (mul_ne_zero (pow_ne_zero _ yhn) (pow_ne_zero _ yr)) s.dn,
        km α (pow_ne_zero _ zhn) (pow_ne_zero _ zr),
        km α (pow_ne_zero _ yhn) (pow_ne_zero _ yr),
        kpw α zhn,kpw α yhn,kpw α zr,kpw α yr,cd] at e
    rw [xh,km α zhn zr] at cx
    have :=kpos47 α (j.h z)
    have :=kpos47 α (p.r z)
    omega
  · have e:=congrArg (ordK α) (p.move_j47 s.good.mem t.good.mem flat s.xhn eq)
    change ordK α (_*uj47 f y n)=ordK α (_*uj47 f z m) at e
    rw [km α (pow_ne_zero _ s.xhn) t.jnz,km α (pow_ne_zero _ t.xhn) s.jnz,
      kpw α s.xhn,kpw α t.xhn,cx,ea,cj] at e
    simpa using e
  · have e:=congrArg (ordK α) (p.move_omega47 flat s.xhn eq)
    rw [km α s.xhn t.onz,km α t.xhn s.onz,cx,ea,co,zero_add,add_zero] at e
    exact e

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMoveLocal47

-- Source unit FourthMoveApplySeed47.lean
section UnitOfFourthMoveApplySeed47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47

local notation "L₀" => AlgebraicClosure K
open B6430Wall1R
variable {p} {z y:K} {m n:K[X]}

theorem Spec47.atMotion {u v w:K[X]} {s:KerD45Syzygy D} {wR:f.Rich} {R T:RatK}
    {A:NativeAlphaData s u v R T}
    {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
    (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w)
    (data:A.TerminalData B w) (g:p.Good y)
    (a:p.Spec47 z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
    {α:L₀} (d:ordK α (p.r y)≠0) :
    ordK α (D.gj 2)=ordK α (j.h y) ∧ MoveLoc D u v w α (ordK α (p.r y)) := by
  obtain ⟨nm,hl,b1,q1,d1,j1,o1⟩:=a.local47 (spec47 b h data g) flat c α d
  rw [b.a] at hl q1 o1
  rw [b.a,b.b] at b1
  rw [uj47,b.a,b.b] at j1
  rw [dj_square47 b h,kpw α (factors_ne data h.qn).1,b.a] at d1
  exact ⟨hl,nm,b1,q1,by omega,j1,o1⟩

theorem Spec47.support47 {u v w:K[X]} {s:KerD45Syzygy D} {wR:f.Rich} {R T:RatK}
    {A:NativeAlphaData s u v R T}
    {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
    (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w)
    (data:A.TerminalData B w) (g:p.Good y)
    (a:p.Spec47 z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
    {T₀ U V:K[X]} (tn:T₀≠0) (cp:IsCoprime (p.r y) T₀)
    (hu:j.h y=U*V) (cv:IsCoprime (p.r y) V) (du:U∣p.r y^84333)
    (tp:∀ (x:L₀) (m:ℤ) (kind:TerminalSiteKind), TerminalSiteAt D x kind →
      TerminalPointRows kind (data.pointNumbers x m) → ordK x T₀≠0 →
      MovePrice47 0 (ordK x T₀) kind (data.pointNumbers x m)) :
    ChargeSupport47 data (p.r y) (T₀^2*U) := by
  intro α k kind site pr
  change MoveCharge47 (ordK α (p.r y)) (ordK α (T₀^2*U)) _ _
  have un:U*V≠0:=hu ▸ j.hn y g.mem
  have uu:=left_ne_zero_of_mul un
  have vn:=right_ne_zero_of_mul un
  rw [km α (pow_ne_zero _ tn) uu,kpw α tn]
  by_cases e:ordK α (p.r y)=0
  · have u0:ordK α U=0:=by
      obtain ⟨l,hl⟩:=du
      have nv:U*l≠0:=hl ▸ pow_ne_zero 84333 g.rn
      have ee:=congrArg (ordK α) hl
      rw [kpw α g.rn,km α uu (right_ne_zero_of_mul nv),e,mul_zero] at ee
      have :=kpos47 α U
      have :=kpos47 α l
      omega
    rw [e,u0,add_zero]
    apply MovePrice47.charge
    by_cases et:ordK α T₀=0
    · rw [et]
      exact MovePrice47.free pr
    exact tp α k kind site pr et
  obtain ⟨hl,loc⟩:=a.atMotion b h data g flat c e
  have x:=kout47 site loc.nm
  subst kind
  have raw:=loc.raw data h.qn pr
  rw [hu,km α uu vn,kcop47 g.rn cv e,add_zero] at hl
  rw [kcop47 g.rn cp e,mul_zero,zero_add,←hl]
  exact raw.charge pr

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMoveApplySeed47

-- Source unit FourthMoveDet47.lean
section UnitOfFourthMoveDet47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open B6407ExteriorNative
namespace Motion47

theorem det_cap (h:NativeInputs A r) (data:A.TerminalData B r) (ix sl:ℕ)
    (ha : (D.gj 2).natDegree+4*ix+sl+5242874≤ D.W_F)
    (hb : (D.gj 1).natDegree+2*ix+sl+2+5242874≤2097152+D.W_F) :
    spatialDegree (nativeDeterminantValue p q r)+4*(ix:ℤ)+(sl:ℤ)+5≤2*((D.W_F:ℤ)-5242874) := by
  have en:=inh _ nm47
  have detn:=inh _ (factors_ne data h.qn).1
  have e:nativeDeterminantValue p q r=planeMap (hM p q r)/(planeMap Ndom)^2:=by
    simp only [nativeDeterminantValue,hM,map_add,map_pow,map_mul]
  rw [e,spatialDegree_div detn (pow_ne_zero _ en),spatialDegree_pow en,
    spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree]
  have deg (a b c:K[X]) (e:c^2=(a*b).derivative) :
      2*c.natDegree≤ a.natDegree+b.natDegree-1:=by
    have d:=natDegree_derivative_le (a*b)
    rw [←e,natDegree_pow] at d
    exact d.trans (Nat.sub_le_sub_right natDegree_mul_le _)
  have hc:=D.natDegree_gj_le 0
  change (D.gj 0).natDegree ≤ D.W_F+1-1048575 at hc
  have dp:=deg _ _ _ h.p2
  have dq:=deg _ _ _ h.q2
  have dr:=deg _ _ _ h.r2
  have bh : (hM p q r).natDegree ≤ max (2*p.natDegree) (q.natDegree+r.natDegree) := by
    refine (natDegree_add_le _ _).trans (max_le_max ?_ natDegree_mul_le)
    rw [natDegree_pow]
  push_cast
  omega

end Motion47

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthMoveDet47

-- Source unit FourthMoveFit47.lean
section UnitOfFourthMoveFit47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47

local notation "L₀" => AlgebraicClosure K
open B6430Wall1R
variable {p} {z y:K} {m n:K[X]}

theorem move_fit47 {s:KerD45Syzygy D} (h:GInput47 s) :
    ∃ (u v w:K[X]) (R T:RatK) (A:NativeAlphaData s u v R T)
      (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
      NativeInputs A w ∧
      1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤299825000+1195*(D.n3:ℤ) ∧
      1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤301000000+1142*(D.n3:ℤ) ∧
      ¬CrossObjective6430 D ∧ A.secondPhi B=0 ∧ Nonempty (A.TerminalData B w) := by
  obtain ⟨u,v,w,R,T,A,B,input,On,gate,short39,tight42,bad⟩:=h
  have zero : A.secondPhi B=0 := by
    by_contra ht
    apply bad
    have hComp:=native_companion_bound6430 s input.p0 u v w input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B ht input.width gate short39 input.cap input.primitive
    unfold CrossObjective6430
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))) hComp
  exact ⟨u,v,w,R,T,A,B,input,short39,tight42,bad,zero,
    A.native_terminal_data B input.p0 input.bn w input.p2 input.q2 input.r2
      input.Tn zero input.norm input.width⟩

theorem move_reserve47 {s:KerD45Syzygy D} {wR:f.Rich}
    (b:Reduced.Equiv.Agree wR z s) (h:GInput47 s) (g:p.Good z) :
    ∃ m:K[X],p.Spec47 z m ∧ p.wj47 z m≠0 ∧ (p.wj47 z m).natDegree≤40000000 := by
  obtain ⟨_,v,_,_,_,_,_,input,_,_,_,_,⟨data⟩⟩:=move_fit47 h
  have a:=spec47 b input data g
  exact ⟨v,a,a.wn,a.cap⟩

theorem move_core47 {T₀:K[X]} (f0: T₀^4∣D.gj 2) :
    (denominator (D.gj 2)).natDegree+4*T₀.natDegree≤(D.gj 2).natDegree := by
  have f1 : T₀^4∣(D.gj 2).derivative:=by
    obtain ⟨q0,eq⟩:=f0
    rw [eq,derivative_mul,derivative_fourth,zero_mul,zero_add]
    exact dvd_mul_right _ _
  have n : Twin.core47 (D.gj 2)≠0 := by
    intro ht
    have d:=core_dvd (D.gj 2)
    rw [ht] at d
    exact D.g2_ne_zero (zero_dvd_iff.mp d)
  have d:=natDegree_le_of_dvd (core_factor f0 f1) n
  have e:=Twin.deggcd47 _ D.g2_ne_zero
  rw [natDegree_pow] at d
  omega

end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMoveFit47

-- Source unit FourthProjective47.lean
section UnitOfFourthProjective47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6430Wall1R
open B6407Prefix
open B6407NativePlace.Fourth47.Family47

noncomputable def fitsProjective47 (D:KerD45Data) (P Q T:K[X]) : Finset I :=
  Finset.univ.filter fun i=> T.eval (BinaryIRSProfile.domain i)≠0 ∧
    P.eval (BinaryIRSProfile.domain i)=D.y i*Q.eval (BinaryIRSProfile.domain i)

structure Projective47 (D:KerD45Data) (V:Finset K) (P S:K→ K[X]) (R T U:K[X]) (ix loss:ℕ) : Prop where
  rn : R≠0
  tn : T≠0
  un : U≠0
  ur : U∣R^84333
  rt : IsCoprime R T
  rc : IsCoprime R Ndom
  clear : ∀ i:I,2≤ D.k i→ T.eval (BinaryIRSProfile.domain i)≠0
  res : R^20*U^9∣D.ResY
  base : ∀y∈V,S y≠0 ∧ (S y).natDegree=R.natDegree ∧
    IsCoprime (S y) Ndom ∧ IsCoprime (S y) (D.gj 2) ∧ IsCoprime (S y) T ∧ IsCoprime (S y) R
  deg : ∀y∈V,(P y).natDegree≤1048575+R.natDegree+T.natDegree+ix
  graph : ∀y∈V,liftC D (P y) (S y*T)=0 ∧ liftH D (P y) (S y*T)≠0 ∧
    ∃M:K[X],liftH D (P y) (S y*T)=R^4*U*M ∧ IsCoprime M R
  many : ∀y∈V,1479141≤(fitsProjective47 D (P y) (S y*T) T).card+loss
  pair : ∀y∈V,∀z∈V,y≠z→
    P y*S z+P z*S y≠0 ∧ R∣P y*S z+P z*S y

noncomputable def HeightSlack47 (D:KerD45Data) (ix:ℕ) :=
  min ix (min (D.W_F-((D.gj 2).natDegree+4*ix+5242874))
    (2097152+D.W_F-((D.gj 1).natDegree+2*ix+2+5242874)))
structure ProjectiveBudget47 (D:KerD45Data) (db dt du ix loss:ℕ) : Prop where
  size : db+dt+du+ix+loss≤5000
  ha : (D.gj 2).natDegree+4*ix+5242874≤ D.W_F
  hb : (D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F
  ok : 325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+13500000*(B6407H16Total.nativeExceptional D:ℤ)+
    7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
    8223387500*(db:ℤ)+10000000000*(dt:ℤ)+8580000000*(ix:ℤ)+1086000000*((HeightSlack47 D ix:ℤ)+(du:ℤ))+
    8451200000*(loss:ℤ) ≤ 5050000000000


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthProjective47

-- Source unit FourthCloseCost47.lean
section UnitOfFourthCloseCost47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X




open B6407NativeLabelAssembly BCHKSSubstitutionVanish
open B6407HybridP64 (arklibBoundPowQ)
namespace Pay47

private theorem cost {q:ℕ} (hq : q=1 ∨ q=2) :
    max (q:ℚ) (arklibBoundPowQ q 1 q) ≤ ((6200000*q:ℕ):ℚ) := by
  rcases hq with rfl|rfl <;>
    norm_num [max_le_iff, arklibBoundPowQ, B6401Params.N,B6401Params.wY,B6407HybridP64.A]

private theorem ordinary47 {u₀ u₁ : I→ K} {q : ℕ} {S : Finset K}
    {P : K→ K[X]} {Az : K→ Finset I} (hq : q=1 ∨ q=2)
    (R D E : K[X]) (rn : R ≠ 0)
    (fits : ∀z∈S, R*P z=D+C (z^q)*E) : SliceTicket u₀ u₁ q S P Az (6200000*q) := by
  let T : K[X][X] := D.map C + C (X^q)* E.map C
  let Q : K[X][X][X] := C (R.map C)*X-C T
  have one : Q.coeff 1 = R.map C := by simp [Q,coeff_sub,coeff_C]
  have zero : Q.coeff 0 = -T := by simp [Q,coeff_sub]
  refine .ordinary Q 1 q ?_ ?_ ?_ ?_ (cost hq)
  · intro l
    rw [l,coeff_zero] at one
    exact rn ((Polynomial.map_eq_zero_iff (RingHom.injective _) ).mp one.symm)
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_mul_le.trans (by simp))
    · simp
  · intro j x
    rcases Nat.eq_zero_or_pos j with rfl|jp
    · rw [zero, coeff_neg, natDegree_neg]
      dsimp only [T]
      rw [coeff_add, coeff_C_mul, coeff_map, coeff_map]
      apply (natDegree_add_le _ _).trans
      apply max_le
      · simp
      · exact natDegree_mul_le.trans (by simp)
    · by_cases eq : j=1
      · rw [eq, one,coeff_map]
        simp
      · have d : Q.natDegree≤1 := (natDegree_sub_le _ _).trans
          (max_le (natDegree_mul_le.trans (by simp)) (by simp))
        rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j)]
        simp
  · intro z hz
    have comp : ((Polynomial.evalRingHom z).comp (C : K →+* K[X])) = RingHom.id K := by
      ext k
      simp
    simp [triEval,specializeZ,Q,T,Polynomial.map_map,comp,fits z hz]


theorem pool_curve_cost47 {α:Type} [DecidableEq α] {u₀ u₁ : I→ K} {q : ℕ} {S V : Finset K}
    {P : K→ K[X]} {Az : K→ Finset I} (hq : q=1 ∨ q=2)
    (sub:V⊆S) (rate cap:ℕ) (hcap:rate+600000000000000000≤ cap) (loss:S.card≤ V.card+rate+30000000000000000)
    (index:K→α) (size:(V.image index).card≤90000010000)
    (hit:∀y∈V,∃R D E:K[X],R≠0 ∧ ∀z∈V,index z=index y→ R*P z=D+C (z^q)*E) :
    FamilyPayment u₀ u₁ q S P Az (cap*q) := by
  classical
  let J := V.image index
  let e := (Fintype.equivFin (↥J)).symm
  let part := fun i => V.filter (fun z => index z = (e i).val)
  refine ⟨S\V,_,part,fun _=>6200000*q,?_,?_,?_,?_⟩
  · intro i
    exact (Finset.filter_subset _ _).trans sub
  · intro z hz
    by_cases v : z∈V
    · let j : J := ⟨index z,Finset.mem_image_of_mem index v⟩
      have eq : e (e.symm j)=j := e.apply_symm_apply _
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e.symm j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨v,?_⟩⟩)
      rw [eq]
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,v⟩)
  · intro i
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp (e i).property
    obtain ⟨R,D,E,rn,fit⟩ := hit y hy
    apply ordinary47 hq R D E rn
    intro z hz
    obtain ⟨vz,ez⟩ := Finset.mem_filter.mp hz
    exact fit z vz (ez.trans eq.symm)
  · have j := Finset.card_sdiff_add_card_eq_card sub
    have sz : Fintype.card (↥J)≤90000010000 := by simpa using size
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    rcases hq with rfl|rfl <;> omega

end Pay47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

theorem pinnedRate47 (hq:q=1∨q=2) (win:ResidualWindow g) (hs:S.Nonempty)
    (clean : ∀z∈S,N47.Clean g z)
    (rate:ℕ)
    (lab : ((∀z∈S,Labels47 g P Az (@GTame47) z) ∧ rate=1700000000000000000) ∨
      ((∀z∈S,Labels47 g P Az (@AbInput47) z) ∧ rate=280000000000000000)) :
    ∃f:Family47 S q,f.Hard∧f.Wider∧(f.GHard47∨f.AbHard47)∧∃w:f.Rich, ∃x:Pin f w g P Az,
    ((∀z h, ∃s : KerD45Syzygy (x.d z h).D, GTame47 s) ∧ rate=1700000000000000000) ∨
    ((∀z h, ∃s : KerD45Syzygy (x.d z h).D, AbInput47 s) ∧ rate=280000000000000000) := by
  have start : ∃ T:KerD45Data → Prop, (((∀D,T D→∃s:KerD45Syzygy D,GTame47 s) ∧ rate=1700000000000000000) ∨
      ((∀D,T D→∃s:KerD45Syzygy D,AbInput47 s) ∧ rate=280000000000000000)) ∧ ∃ f : Family47 S q, f.Hard ∧ f.Wider ∧ (f.GHard47∨f.AbHard47) ∧
      ∃ r : f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
      T d.D ∧ f.a z=d.D.gj 2 ∧ f.H*f.b z=d.D.gj 1 ∧ f.c z=d.D.gj 0 ∧
      r.M0 z=Mi d.D 0 ∧ r.M1 z=Mi d.D 1 ∧ r.M2 z=Mi d.D 2 ∧ r.P z=d.D.P ∧
      f.H=loc (nativeHighSites d.D) := by
    rcases lab with ⟨gl,bud⟩|⟨al,bud⟩
    · obtain ⟨f,h,b,l,r,m⟩:=nativeHardG47 (g:=g) (P:=P) (Az:=Az) hq win.height hs (fun D=>∃s:KerD45Syzygy D, GTame47 s)
        (fun z hz => by obtain ⟨d,s,t⟩:=gl z hz; exact ⟨d,s,t.1,s,t⟩)
      exact ⟨(fun D=>∃s:KerD45Syzygy D, GTame47 s), .inl ⟨fun _ x=>x,bud⟩,f,h,b,.inl l,r,m⟩
    · obtain ⟨f,h,b,l,r,m⟩:=nativeHardAb47 (g:=g) (P:=P) (Az:=Az) hq win.height hs (fun D=>∃s:KerD45Syzygy D, AbInput47 s)
        (fun z hz => by obtain ⟨d,s,t⟩:=al z hz; exact ⟨d,s,t,s,t⟩)
      exact ⟨(fun D=>∃s:KerD45Syzygy D, AbInput47 s), .inr ⟨fun _ x=>x,bud⟩,f,h,b,.inr l,r,m⟩
  obtain ⟨T,side,f,hard,wide,l,w,pp⟩:=start
  have s0:=side.imp And.left And.left
  choose d tag a b c m0 m1 m2 msg high using pp
  have route (z:K) (h:z∈S) : Route47 (d z h).D := by
    rcases s0 with a|b
    · obtain ⟨s,t⟩:=a _ (tag z h)
      exact ⟨s,.inl t⟩
    · obtain ⟨s,t⟩:=b _ (tag z h)
      exact ⟨s,.inr t⟩
  refine ⟨f,hard,wide,l,w,⟨d,route,s0.imp (fun t z h=>t _ (tag z h)) (fun t z h=>t _ (tag z h)),
    fun z h=>N47.chart47 (d z h) (clean z h),?_,?_,
    a,b,c,m0,m1,m2,msg,high⟩,?_⟩
  · intro z hz
    obtain ⟨s,t|l⟩:=route z hz
    · exact Sphere47.Area.g47 t.1 t.2
    · exact Sphere47.Area.ab47 l
  · intro z hz i
    rw [(d z hz).orders]
    exact BinaryOrderCap.order_le_three (by decide) _ _ g.fc g.F g.eq g.irreducible g.slope g.degree (g.ord i)

  · exact side.imp (fun h => ⟨fun z hz=>h.1 _ (tag z hz),h.2⟩) (fun h => ⟨fun z hz=>h.1 _ (tag z hz),h.2⟩)

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthCloseCost47
