import ProximityPrize.SubmissionBinaryLower.SharpSide65
import ProximityPrize.SubmissionBinaryLower.MoveProof65
import ProximityPrize.SubmissionBinaryLower.GCapsZ47
import ProximityPrize.SubmissionBinaryLower.Expense65
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveGlobal47

set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
def MoveRows47 (db dt back δ:ℚ) (_count:ℕ) (a degR zDen degK degU degY nLow nOne nThree:ℚ):Prop :=
 Point39.Extra53 db dt back δ degR zDen degK degU degY nLow nOne nThree a ∨
 Point39.Side65 db dt back δ degR zDen degK degU degY nLow nOne nThree a ∨
 Point39.Skip65 degR zDen degK degU degY nLow nOne nThree
def MoveRowsX47 (db dt back δ:ℚ) (count:ℕ) (a:ℚ) (x:ℕ → ℚ):Prop :=
 MoveRows47 db dt back δ count a (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
  (x 4+x 5) (x 5) (x 6)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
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
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem native_terminal_rows_move47
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<504801)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root ^ (2 ^ (j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  MoveRows47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow nOne nThree:=by
 have all (t:Point39.Window) (range:t.bound ((2^j:ℕ):ℤ))
   (tnsp:t≠.sp)
   (hrange:t=.h512 → ((2^j:ℕ):ℤ)=512∨1024≤((2^j:ℕ):ℤ)) :
   let degR:ℚ:=spatialDegree R
   let zDen:ℚ:=(B.den.natDegree:ℤ)
   let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
   let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
   let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
   let nOne:ℚ:=(D.n1:ℤ)
   let nThree:ℚ:=(D.n3:ℤ)
   MoveRows47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow nOne nThree:=by
  unfold MoveRows47
  by_cases g45:FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root
  ·by_cases s45:FifthJet.Trial.ZeroE45 (J.map jK) (e.map jK) root
   ·rcases native_terminal_wall1_window_global_E45 Point39.checkedBookE45
     data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J e Jn en df gPow dPow
     C₄ root cPow ratioPow hdr hRn t range tnsp hrange s45 with skip|side|other
    ·exact Or.inr (Or.inr skip)
    ·exact Or.inr (Or.inl side)
    ·exact Or.inl other
   rcases native_terminal_wall1_window_global_P45 data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
    t range tnsp hrange g45 s45 with hp48|hg48
   ·exact Or.inr (Or.inl hp48)
   ·exact Or.inl hg48
  exact Or.inl (native_terminal_window_move47 data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
   width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
   t range tnsp hrange g45).2
 by_cases hj4:j=4
 ·subst j
  exact all .h16 (by simp[Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases hj5:j=5
 ·subst j
  exact all .h32 (by simp[Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases hj6:j=6
 ·subst j
  exact all .h64 (by simp[Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases mid:j≤8
 ·have range:Point39.Window.h128.bound ((2^j:ℕ):ℤ):=by
   have h:j=7∨j=8:=by omega
   rcases h with rfl|rfl<;>simp[Point39.Window.bound]
  exact all _ range (fun h => by cases h) (fun h => by cases h)
 have h9:9≤j:=by omega
 have h512:(512:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) h9
 have range:Point39.Window.h512.bound ((2^j:ℕ):ℤ):=by
  unfold Point39.Window.bound
  exact_mod_cast h512
 refine all _ range (fun h => by cases h) ?_
 intro _
 by_cases hj9:j=9
 ·left; subst j; norm_num
 right
 have h1024:(1024:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) (by omega:10≤ j)
 exact_mod_cast h1024
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Cuts
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R
open ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 4000
section GlobalBridgeCuts
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem native_terminal_complete_move47
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<504801)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root ^ (2 ^ (j-4))) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  (Wall1RowI6434 degR zDen degK degU degY nLow nThree ∧
   MoveRows47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow ((D.n1:ℤ):ℚ) nThree) ∨
  Wall1RowII6434 degR zDen degK degU degY nLow nThree ∨
  (Wall1RowIII6438 degR zDen degK degU degY nLow nThree ((D.n1:ℤ):ℚ) ∧
   Wall1RowLossEven72_6430 degR zDen degK degU degY nLow nThree ∧
   Wall1RowMass6435 degR zDen degK degU degY nLow nThree∧rationalDerivative root=0):=by
 by_cases hdr:rationalDerivative root=0
 ·exact Or.inr (Or.inr ⟨
   native_terminal_wall1_III_global_6438 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   native_terminal_wall1_lossEven72_global_6430 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   native_terminal_wall1_mass_global_6435 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow,hdr⟩)
 ·by_cases hR:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0
  ·exact Or.inr (Or.inl (native_terminal_wall1_II_global_6434 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR))
  ·exact Or.inl ⟨native_terminal_wall1_I_global_6434 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR,
    native_terminal_rows_move47 data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
     width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR⟩
end GlobalBridgeCuts
end ProximityPrize.SubmissionBinaryLower.B6430Wall1Cuts
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem move_complement47 (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (input:NativeInputs A r)
  (j:ℕ) (j4:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) :
  let x:=terminalCoordinates A B r
  (wall1RowI x∧wall1Correction x∧lossE x∧MoveRowsX47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) x)∨wall1RowII48 x∨(wall1RowIII x∧lossEven72 x∧wall1Correction x∧(EvenSmall51 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)∨EvenRows49 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ)∧EvenExtra50 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole)∧EvenProof53 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole) (T₀.natDegree:ℚ))):=by
 obtain ⟨C₄,cp,rp⟩:=rho_power_normalized data j j4 e dPow f hf
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have hw:=native_terminal_complete_move47 data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm width
  cap primitive j j4 J e Jn en df gPow dPow C₄ f cp rp
 let x:=terminalCoordinates A B r
 dsimp only at hw
 push_cast at hw
 rw[denominator_coordinate (A:=A) (B:=B) (r:=r),
  source_coordinate (A:=A) (B:=B) (r:=r),
  u_coordinate (A:=A) (B:=B) (r:=r)] at hw
 change (Wall1RowI_x34 x∧MoveRowsX47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) x)∨Wall1RowII_x34 x∨(Wall1RowIII_x38 x∧Wall1RowLossEven72_x x∧Wall1RowMass_x35 x∧rationalDerivative f=0) at hw
 have qeq:qDegree x-524288=(x 18-x 19)/2:=by unfold qDegree; ring
 change (wall1RowI x∧wall1Correction x∧lossE x∧MoveRowsX47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) x)∨wall1RowII48 x∨(wall1RowIII x∧lossEven72 x∧wall1Correction x∧(EvenSmall51 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)∨EvenRows49 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ)∧EvenExtra50 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole)∧EvenProof53 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole) (T₀.natDegree:ℚ)))
 rcases hw with ⟨hI,ar⟩ | hII | ⟨hIII,h72,mass,hdr⟩
 ·left
  unfold Wall1RowI_x34 Wall1RowI6434 at hI
  obtain ⟨hI,cor⟩:=hI
  refine ⟨?_, ?_, ?_,ar⟩
  ·unfold Wall1PoleRow6435 at hI
   unfold wall1RowI uDegree yDegree
   rw[qeq]
   linarith only[hI]
  ·unfold wall1Correction qDegree uDegree yDegree
   linarith only[cor]
  ·exact native_terminal_lossE_global_6430 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j j4 J e Jn en df gPow dPow C₄ f cp rp
 ·right
  left
  unfold Wall1RowII_x34 Wall1RowII6434 at hII
  unfold wall1RowII48 uDegree yDegree
  rw[qeq]
  exact hII
 ·right
  right
  unfold Wall1RowIII_x38 Wall1RowIII6438 at hIII
  unfold Wall1RowLossEven72_x Wall1RowLossEven72_6430 at h72
  unfold wall1RowIII lossEven72 uDegree yDegree
  rw[qeq]
  have n1:0≤x 5:=by simp[x,terminalCoordinates]
  have n3:0≤x 6:=by simp[x,terminalCoordinates]
  exact ⟨by linarith only[hIII,n1,n3],by linarith only[h72],mass,by
   rcases third50 data ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩ cut pole cn pn moved.old
    j j4 J e Jn en df gPow dPow f hf hdr with sm|⟨b₁,b₂,wit⟩
   ·exact .inl sm
   exact .inr ⟨b₁,b₂,wit T₀ tn moved⟩⟩
/-  The native terminal case yields one of the 64.47 leading objectives or the nonflat Hasse case at the exact maximal level. -/
theorem terminal_move_reduction47 (cut pole T₀:K[X]) (motion:2*T₀.natDegree≤pole.natDegree) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:∀data:A.TerminalData B r,TSupport51 data cut pole T₀) (input:NativeInputs A r) (zero:A.secondPhi B=0)
  (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤311357926+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤313582256+1145*(D.n3:ℤ))
  (hard:StableGuard63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (e8gate:T60.narrowGuard65 D (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) :
  terminalPrices (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨
   (let x:=terminalCoordinates A B r
    wall1Correction x∧Strong53 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole) (T₀.natDegree:ℚ)):=by
 obtain ⟨data⟩:=A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=native_degree_rows data input
 have hz:=reduced_leading_coordinate (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
        1000*x 1+1310*(2*x 4+x 5)≤311357926+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
        1000*x 1+1317*(x 4+x 5)≤313582256+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have finish:=expense_cut rows hz hshort htight e8gate.1 hard (by positivity) (by simp only [terminalCoordinates]; positivity)
 have even:=even_cut47 rows hz hshort htight hard (by positivity) (by simp only [terminalCoordinates]; positivity) e8gate.1
 obtain ⟨j,J,e,_,Jn,en,_,gPow,dPow,df⟩:=A.second_exact_level B input.bn input.width
 rcases T60.alternatives data input e8gate j J e Jn en gPow dPow df with bill | ⟨j4,f,hf⟩
 ·exact Or.inl (finish (Or.inl bill))
 ·rcases move_complement47 data cut pole T₀ tn cn pn (moved data) input j j4 J e Jn en df gPow dPow f hf with h | h | h
  ·obtain ⟨ri,cor,le,ar⟩:=h
   unfold MoveRowsX47 MoveRows47 at ar
   rcases ar with g|p|e
   ·have ag:=g
    rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at ag
    exact Or.inr ⟨cor,.inl ⟨ri,le,ag⟩⟩
   ·left
    by_contra no
    have core:Core48 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=
     ⟨rows,hz,hshort,htight,cor,lt_of_not_ge (fun h=>no (Or.inr (Or.inr h))),
      lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),lt_of_not_ge (fun h=>no (Or.inl h))⟩
    rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at p
    exact side65 hard core.plain53 (by positivity) (by positivity) (by exact_mod_cast motion) (by positivity) p
   ·exact Or.inl (ec_enough47 rows hz hshort htight hard e8gate.1 (by simp only [terminalCoordinates]; positivity) ri cor le e)
  ·exact Or.inl (finish (Or.inr h))
  ·rcases h with ⟨ri,le,cor,h|h⟩
   ·exact Or.inl (even ⟨ri,le,cor,h⟩)
   exact Or.inr ⟨cor,.inr ⟨ri,le,h.2.2⟩⟩
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
