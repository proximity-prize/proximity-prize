import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLogRoot6430
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalDegrees6407

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 900000
attribute [local irreducible] Ndom
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "ext" => extend (algebraMap K L)

/-- The native terminal coordinates of BetaKernelAlphaTerminalPhysical,
    made available without the legacy comparison and price dependencies. -/
noncomputable def terminalCoordinates {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}
    (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) : ℕ→ℚ
  | 0 => 1
  | 1 => ((D.W_F:ℤ)-5242874 : ℤ)
  | 2 => D.W_F
  | 3 => ((D.n0+D.n1:ℕ):ℤ)
  | 4 => D.n0
  | 5 => D.n1
  | 6 => D.n3
  | 7 => (Finset.univ.filter fun i : BinaryIRSProfile.Index => D.k i=2 ∧
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card
  | 8 => ((D.gj 2).natDegree:ℤ)
  | 9 => (((D.gj 1).natDegree:ℤ)-2097152 : ℤ)
  | 10 => spatialDegree (nativeDeterminantValue p q r)
  | 11 => spatialDegree (planeMap q*nativeShiftedQuotient s q r)
  | 12 => ((max 0 (spatialDegree (planeValue s)-wY) : ℤ) : ℚ)
  | 13 => spatialDegree (rationalOdd (nativeBetaCoefficient D))
  | 14 => spatialDegree R
  | 15 => spatialDegree A.layer.next
  | 16 => (A.layer.den.natDegree:ℤ)
  | 17 => spatialDegree A.P
  | 18 => spatialDegree (rationalOdd A.layer.next)
  | 19 => spatialDegree B.next
  | _ => 0

noncomputable def terminalCost {D : KerD45Data} (s : KerD45Syzygy D) (p q r : K[X]) : E :=
  (nativeShiftedQuotient s q r*nativeDeterminantValue p q r)⁻¹

theorem terminalCost_order {D : KerD45Data} (s : KerD45Syzygy D) (p q r : K[X])
    (un : nativeShiftedQuotient s q r≠0) (kn : nativeDeterminantValue p q r≠0) (z : L) :
    ord z (ext (terminalCost s p q r))=
      -ord z (ext (nativeShiftedQuotient s q r))-ord z (ext (nativeDeterminantValue p q r)) := by
  let u := ext (nativeShiftedQuotient s q r)
  let k := ext (nativeDeterminantValue p q r)
  have uu : u≠0 := (_root_.map_ne_zero ext).mpr un
  have kk : k≠0 := (_root_.map_ne_zero ext).mpr kn
  unfold terminalCost
  rw [map_inv₀,map_mul,inv_eq_one_div,ord_div z one_ne_zero (mul_ne_zero uu kk),
    ord_mul z uu kk,ord_one]
  ring

structure TerminalHighDegrees (x : ℕ→ℚ) (g d k cost v s y : ℤ) : Prop where
  degree_G : (g:ℚ)=524288+(x 18-x 19)/2
  degree_D : (d:ℚ)=(x 17+x 19)/2
  degree_K : (k:ℚ)=x 10/2
  degree_cost : (cost:ℚ)=1048576+x 13-x 11-x 10
  degree_V : (v:ℚ)=x 10/2-(x 17+x 19)
  degree_S : (s:ℚ)=x 10+x 14-(524288+(x 18-x 19)/2)
  degree_Y : (y:ℚ)=x 15-2*x 19

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem native_terminal_high_degrees (data : A.TerminalData B r)
    (bn : D.gj 1≠0) (qn : q≠0) (p0 : s.P0≠0)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<445000) :
    TerminalHighDegrees (terminalCoordinates A B r)
      (spatialDegree (planeMap (A.secondG B))) (spatialDegree (A.terminalD B))
      (spatialDegree A.terminalK) (spatialDegree (terminalCost s p q r))
      (spatialDegree (A.terminalV B)) (spatialDegree data.S)
      (spatialDegree (planeMap (alphaY (C A.eta) B.num B.den))) := by
  let x := terminalCoordinates A B r
  have dq := (A.second_G_degree B bn width).2
  have odd := congrArg spatialDegree B.odd_eq
  have ed := plane_ne B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero 2 ed),spatialDegree_pow ed,
    spatialDegree_algebraMap] at odd
  have g : (spatialDegree (planeMap (A.secondG B)):ℚ)=524288+(x 18-x 19)/2 := by
    rw [spatialDegree_algebraMap,dq]
    change ((524288+B.den.natDegree:ℕ):ℚ)=524288+
      ((spatialDegree (rationalOdd A.layer.next):ℚ)-(spatialDegree B.next:ℚ))/2
    have e := congrArg (fun n : ℤ => (n:ℚ)) odd
    push_cast at e
    push_cast
    linarith only [e]
  obtain ⟨_,dd,kk⟩ := data.signed_degree_rows bn qn q2 width
  have d : (spatialDegree (A.terminalD B):ℚ)=(x 17+x 19)/2 := by
    have e := congrArg (fun n : ℤ => (n:ℚ)) dd
    push_cast at e
    change (spatialDegree (A.terminalD B):ℚ)=
      ((spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ))/2
    linarith only [e]
  have k : (spatialDegree A.terminalK:ℚ)=x 10/2 := by
    have e := congrArg (fun n : ℤ => (n:ℚ)) kk
    push_cast at e
    change (spatialDegree A.terminalK:ℚ)=(spatialDegree (nativeDeterminantValue p q r):ℚ)/2
    linarith only [e]
  have on : rationalOdd (nativeBetaCoefficient D)≠0 := by
    rw [A.layer.odd_eq]
    exact mul_ne_zero A.layer.next_ne (pow_ne_zero 2 (plane_ne A.layer.den_ne))
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cost : (spatialDegree (terminalCost s p q r):ℚ)=1048576+x 13-x 11-x 10 := by
    have u := spatialDegree_mul (plane_ne qn) un
    rw [spatialDegree_algebraMap,native_nonsquare_q_degree bn q qn q2 width on] at u
    unfold terminalCost
    rw [inv_eq_one_div,spatialDegree_div one_ne_zero (mul_ne_zero un data.det_ne),spatialDegree_mul un data.det_ne]
    have one : spatialDegree (1:E)=0 := by simp [spatialDegree]
    rw [one]
    have z := congrArg (fun a : ℤ => (a:ℚ)) u
    push_cast at z ⊢
    change (0:ℚ)-((spatialDegree (nativeShiftedQuotient s q r):ℚ)+
      (spatialDegree (nativeDeterminantValue p q r):ℚ))=
      1048576+(spatialDegree (rationalOdd (nativeBetaCoefficient D)):ℚ)-
        (spatialDegree (planeMap q*nativeShiftedQuotient s q r):ℚ)-
        (spatialDegree (nativeDeterminantValue p q r):ℚ)
    linarith only [z]
  have v : (spatialDegree (A.terminalV B):ℚ)=x 10/2-(x 17+x 19) := by
    unfold NativeAlphaData.terminalV
    rw [spatialDegree_div data.root_ne (pow_ne_zero 2 data.den_ne),spatialDegree_pow data.den_ne]
    push_cast
    linarith only [k,d]
  have sd : (spatialDegree data.S:ℚ)=x 10+x 14-(524288+(x 18-x 19)/2) := by
    have ee := (data.direction_degrees bn width).2
    have e := congrArg (fun n : ℤ => (n:ℚ)) ee
    push_cast at e
    change (spatialDegree data.S:ℚ)=(spatialDegree (nativeDeterminantValue p q r):ℚ)+
      (spatialDegree R:ℚ)-(524288+
      ((spatialDegree (rationalOdd A.layer.next):ℚ)-(spatialDegree B.next:ℚ))/2)
    linarith only [e]
  have yd : (spatialDegree (planeMap (alphaY (C A.eta) B.num B.den)):ℚ)=x 15-2*x 19 := by
    rw [spatialDegree_algebraMap]
    change ((alphaY (C A.eta) B.num B.den).natDegree:ℚ)=
      (spatialDegree A.layer.next:ℚ)-2*(spatialDegree B.next:ℚ)
    have e := congrArg (fun n : ℤ => (n:ℚ)) (A.second_layer_degree_eq B)
    push_cast at e
    linarith only [e]
  exact ⟨g,d,k,cost,v,sd,yd⟩


end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
