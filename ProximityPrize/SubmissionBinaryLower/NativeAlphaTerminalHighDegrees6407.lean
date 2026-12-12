import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalCoreOrders6407
import ProximityPrize.SubmissionBinaryLower.EasyFourthCuts6412
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5600

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "L" => AlgebraicClosure K
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
attribute [local irreducible] Ndom

private theorem nz (a : K[X]) (an : a≠0) : planeMap a≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr an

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
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774) :
    TerminalHighDegrees (terminalCoordinates A B r)
      (spatialDegree (planeMap (A.secondG B))) (spatialDegree (A.terminalD B))
      (spatialDegree A.terminalK) (spatialDegree (terminalCost s p q r))
      (spatialDegree (A.terminalV B)) (spatialDegree data.S)
      (spatialDegree (planeMap (alphaY (C A.eta) B.num B.den))) := by
  let x := terminalCoordinates A B r
  have dq := (A.second_G_degree B bn width).2
  have odd := congrArg spatialDegree B.odd_eq
  have ed := nz _ B.den_ne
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
    exact mul_ne_zero A.layer.next_ne (pow_ne_zero 2 (nz _ A.layer.den_ne))
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cost : (spatialDegree (terminalCost s p q r):ℚ)=1048576+x 13-x 11-x 10 := by
    have u := spatialDegree_mul (nz _ qn) un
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


theorem TerminalComparisonRows.easy_fourth_degree_budget {x : ℕ→ℚ} (rows : TerminalComparisonRows x)
    {g d k cost v s y : ℤ} (links : TerminalHighDegrees x g d k cost v s y)
    (b degree mass : ℤ)
    (oddCap : 2*x 18+1≤x 15) (sLower : 4*x 6-2*x 5-3*x 4≤(s:ℚ))
    (adaptCap : 22*(g:ℚ)+40*(b:ℚ)≤64*(d:ℚ)+6*y+5*((x 18-x 19)/2)+4*x 10+12*x 14+10*mass-65*x 6+27*x 5+33*x 4)
    (allowance : x 3=x 4+x 5)
    (cleared : (degree:ℚ)≤(v:ℚ)+4*b+s+y+4*x 3)
    (hWall : easyFourthCuts6412.EasyFourthWallHook6419 x) :
    degree≤mass := by
  by_contra! bad
  have badQ : (mass:ℚ)<(degree:ℚ) := by exact_mod_cast bad
  have sRow : terminalEasyFourth.Predicate17 x := by
    unfold terminalEasyFourth.Predicate17
    linarith only [sLower,links.degree_S]
  have hgap : mass+1≤degree := by omega
  have hgapQ : (mass:ℚ)+1≤(degree:ℚ) := by exact_mod_cast hgap
  have adapt : terminalEasyFourth.AdaptiveCut x := by
    unfold terminalEasyFourth.AdaptiveCut
    linarith only [hgapQ,allowance,adaptCap,cleared,links.degree_G,links.degree_D,links.degree_V,links.degree_S,links.degree_Y]
  exact easyFourthCuts6412.exclude_of_wall_6419 x rows
    ⟨rows.base0,rows.base2,rows.base3,rows.base4,rows.base5,rows.base6,rows.base7,
      rows.base8,rows.base9,rows.base10,rows.base12,rows.base13,rows.base14,
      rows.base15,rows.base16,rows.base17,oddCap,sRow,rows.base1⟩ adapt hWall



theorem TerminalComparisonRows.easy_fourth_degree_budget_6419 {x : ℕ→ℚ} (rows : TerminalComparisonRows x)
    {g d k cost v s y : ℤ} (links : TerminalHighDegrees x g d k cost v s y)
    (b degree mass : ℤ)
    (oddCap : 2*x 18+1≤x 15) (sLower : 4*x 6-2*x 5-3*x 4≤(s:ℚ))
    (adaptCap : 22*(g:ℚ)+40*(b:ℚ)≤64*(d:ℚ)+6*y+5*((x 18-x 19)/2)+4*x 10+12*x 14+10*mass-81*x 6+27*x 5+33*x 4)
    (allowance : x 3=x 4+x 5)
    (cleared : (degree:ℚ)≤(v:ℚ)+4*b+s+y+4*x 3)
    (hRT : easyFourthCuts6412.RTEnvelopeFailure6419 x) :
    degree≤mass := by
  by_contra! bad
  have badQ : (mass:ℚ)<(degree:ℚ) := by exact_mod_cast bad
  have sRow : terminalEasyFourth.Predicate17 x := by
    unfold terminalEasyFourth.Predicate17
    linarith only [sLower,links.degree_S]
  have hgap : mass+1≤degree := by omega
  have hgapQ : (mass:ℚ)+1≤(degree:ℚ) := by exact_mod_cast hgap
  have adapt81 : easyFourthCuts6412.AdaptiveCut81 x := by
    unfold easyFourthCuts6412.AdaptiveCut81
    linarith only [hgapQ,allowance,adaptCap,cleared,links.degree_G,links.degree_D,links.degree_V,links.degree_S,links.degree_Y]
  exact easyFourthCuts6412.exclude_of_rt_b3_81_6419 x rows
    ⟨rows.base0,rows.base2,rows.base3,rows.base4,rows.base5,rows.base6,rows.base7,
      rows.base8,rows.base9,rows.base10,rows.base12,rows.base13,rows.base14,
      rows.base15,rows.base16,rows.base17,oddCap,sRow,rows.base1⟩ adapt81 hRT

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
