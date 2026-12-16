import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogRoot6430
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalSLowerLocal6407
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerWall1R6430
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearDivisibility6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407

-- Source unit AlphaTerminalLogCoordinates6430.lean
section UnitOfAlphaTerminalLogCoordinates6430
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
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000) :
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
end UnitOfAlphaTerminalLogCoordinates6430

-- Source unit AlphaTerminalLogLocal6430.lean
section UnitOfAlphaTerminalLogLocal6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

/-- The native input to the terminal row producers. -/
structure NativeInputs (A : NativeAlphaData s p q R T) (r : K[X]) : Prop where
  p0 : s.P0 ≠ 0
  bn : D.gj 1 ≠ 0
  qn : q ≠ 0
  p2 : p^2 = (D.gj 2 * D.gj 0).derivative
  q2 : q^2 = (D.gj 2 * D.gj 1).derivative
  r2 : r^2 = (D.gj 1 * D.gj 0).derivative
  Tn : T ≠ 0
  norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
    (planeMap Ndom)^3 * R^4 + (planeMap Ndom)^4 * T^4
  width : D.W_F + 1 - 5*wY + 2*(D.n0+D.n1) < 469000
  cap : ∀ i, D.k i ≤ 3
  primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
    D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0

theorem one_le_allowance (x : L) :
    orderOneCredit D x ≤ squarePolarAllowance D x := by
  unfold orderOneCredit squarePolarAllowance
  by_cases h : x ∈ orderOneSites D
  · obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
    have hki : D.k i = 1 := (Finset.mem_filter.mp hi).2
    rw [ite_eq_left h, ite_eq_left]
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hx⟩
  · rw [ite_eq_right h]
    split <;> decide

theorem arithmetic_site (data : A.TerminalData B r) (input : NativeInputs A r)
    {x : L} {kind : TerminalSiteKind} (atSite : TerminalSiteAt D x kind)
    {m : ℤ} (pr : TerminalPointRows kind (data.pointNumbers x m)) :
    let n := data.pointNumbers x m
    AstraLog6430.Site kind.lowAllowance (orderOneCredit D x) kind.threeCredit n.determinantRoot
      (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection) := by
  dsimp only
  obtain ⟨_, hi, hv⟩ := atSite.site_values
  have one := one_le_allowance (D := D) x
  rw [hi] at one
  have one0 : 0 ≤ orderOneCredit D x := by unfold orderOneCredit; split <;> decide
  have hs := data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.cap input.primitive x
  rw [hi, hv] at hs
  let n := data.pointNumbers x m
  change TerminalPointRows kind n at pr
  change AstraLog6430.Site kind.lowAllowance (orderOneCredit D x) kind.threeCredit n.determinantRoot
    (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
  change 4*kind.threeCredit-3*kind.lowAllowance+orderOneCredit D x ≤ n.resultantDirection at hs
  obtain ⟨hr, _, hk, _, _, _, hi01, hv01, _, _⟩ := wall1_basic pr
  have hie : kind.lowAllowance + kind.threeCredit ≤ 1 := by
    cases kind <;> decide
  have e01 := pr.second_source_simple
  have rn : 0 ≤ 2*n.terminalDenominator+n.finalSource := by
    by_cases g0 : n.secondNumerator=0
    · exact (wall1_caseA_bounds pr g0).2.1
    have gp : 0 < n.secondNumerator := lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm g0)
    by_cases hc : n.crossPolynomial < n.secondNumerator
    · exact (wall1_caseB_lt pr gp hc).2.2.1
    · have hh := (wall1_caseB_ge pr gp (le_of_not_gt hc)).2.1
      have i1 : kind.lowAllowance ≤ 1 := by omega
      have gp1 : 1 ≤ n.secondNumerator := by omega
      linarith only [hh, i1, gp1]
  refine ⟨by omega, one, one0, by omega, hie, by omega, by omega, by omega, rn, hk, ?_⟩
  have hS := pr.S_eq
  have hK := pr.det_eq
  omega

private theorem log_near_even {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
    (x : F) {B : FractionRing F[X]} (Bn : B ≠ 0) (dB : rationalDerivative B ≠ 0)
    (ne : B + 1 ≠ 0) (unit : ord x B = 0) :
    ord x (B + 1) - ord x (B + 1) % 2 ≤ ord x (rationalDerivative B / B) := by
  have d : rationalDerivative (B + 1) = rationalDerivative B := by
    rw [rationalDerivative_add, ← map_one (algebraMap F[X] (FractionRing F[X])),
      rationalDerivative_algebraMap, derivative_one, map_zero, add_zero]
  rw [ord_div x dB Bn, unit, sub_zero, ← d]
  have lo := rational_derivative_lower_order x ne (d.symm ▸ dB)
  omega

private theorem rho_near (data : A.TerminalData B r) (x : L) {f : EL}
    (df : rationalDerivative f ≠ 0) {l : ℕ} (hf : rho data = f^(2^l))
    {kind : TerminalSiteKind} {m : ℤ} (pr : TerminalPointRows kind (data.pointNumbers x m))
    (hz : (data.pointNumbers x m).secondDenominator = 0)
    (hF : 0 < (data.pointNumbers x m).leading + 2*(data.pointNumbers x m).secondNumerator -
      ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
      (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
    (hS : 0 < (data.pointNumbers x m).logSecond) :
    let n := data.pointNumbers x m
    ord x f = 0 ∧ f+1 ≠ 0 ∧
      min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
          (2*n.terminalDenominator+n.finalSource)) n.logSecond ≤
        ((2^l : ℕ) : ℤ) * ord x (f+1) := by
  let n := data.pointNumbers x m
  have h1 : f+1 ≠ 0 := by
    intro h
    have e : f=1 := (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
    apply df
    rw [e, ← map_one (algebraMap L[X] EL), rationalDerivative_algebraMap, derivative_one, map_zero]
  have hp : rho data+1=(f+1)^(2^l) := by rw [hf, add_pow_char_pow _ _ 2 l, one_pow]
  have ea : ext (rhoErrorA data) ≠ 0 := extend_ne
    (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
      (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.g2_ne_zero)))
      (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
      (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B)))
  have eb : ext (rhoErrorB A B) ≠ 0 := extend_ne
    (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
  have es : ext (rhoErrorA data)+ext (rhoErrorB A B) ≠ 0 := by
    rw [← rho_add_one data, hp]
    exact pow_ne_zero _ h1
  have hm := min_le_ord_add x ea eb es
  rw [← rho_add_one data, hp, ord_pow x h1] at hm
  have ⟨oa, ob⟩ := rho_error_orders data x
  change ord x (ext (rhoErrorA data)) = n.secondDenominator+n.leading+
    2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
  change ord x (ext (rhoErrorB A B)) = n.logSecond at ob
  have oa' : ord x (ext (rhoErrorA data)) = n.leading+2*n.secondNumerator-
      (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) := by
    linarith only [oa, hz, pr.V_eq, pr.S_eq, pr.det_eq]
  rw [oa', ob] at hm
  have hn : 0 < ord x (f+1) := by
    have hmin := lt_min hF hS
    have hpos : (0 : ℤ) < ((2^l : ℕ) : ℤ) := by positivity
    by_contra! he
    exact (not_le_of_gt hmin) (hm.trans (mul_nonpos_of_nonneg_of_nonpos hpos.le he))
  have eq : (1 : EL)+(f+1)=f := by
    rw [add_comm 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hunit := ord_add_of_lt x (one_ne_zero : (1 : EL) ≠ 0) h1 (by simpa only [ord_one] using hn)
  rw [eq, ord_one] at hunit
  exact ⟨hunit.2, h1, hm⟩

/-- The derivative branch at every finite place, retaining the order-one credit. -/
theorem pointwise_gain (data : A.TerminalData B r) (input : NativeInputs A r)
    (j l : ℕ) (j3 : 3 ≤ j) (hl : l+3 ≤ j ∨ (j=3 ∧ l=1))
    (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J^(2^j)) (dPow : B.den = e^(2^j))
    (f : EL) (df : rationalDerivative f ≠ 0) (hf : rho data = f^(2^l)) (x : L) :
    0 ≤ AstraLog6430.gain j l (squarePolarAllowance D x) (orderOneCredit D x) (alphaThreeCredit D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
      (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (((2^l : ℕ) : ℤ)*ord x (rationalDerivative f/f)) := by
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D input.cap x
  obtain ⟨m, pr⟩ := data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_, ai, av⟩ := atSite.site_values
  let n := data.pointNumbers x m
  change TerminalPointRows kind n at pr
  let Kx := n.determinantRoot
  let rX := 2*n.terminalDenominator+n.finalSource
  let w := n.secondNumerator-n.firstDirection
  let h : ℤ := ((2^l : ℕ) : ℤ)
  let H : ℤ := ((2^j : ℕ) : ℤ)
  let d := ord x (rationalDerivative f/f)
  have he : h = (2:ℤ)^l := by simp [h]
  have hH : H = (2:ℤ)^j := by simp [H]
  have hh : 0 < h := by dsimp [h]; positivity
  have fn : f ≠ 0 := by
    intro z
    exact rho_ne data (by rw [hf, z, zero_pow (by positivity)])
  have hord := rho_order data x m pr
  rw [hf, ord_pow x fn] at hord
  change h*ord x f = n.secondDenominator+Kx-rX+w at hord
  have lo : -(ord x f % 2) ≤ d := terminal_log_lower x fn df
  have hoG := terminal_power_order j J Jn x
  have hoD := terminal_power_order j e en x
  dsimp only at hoG hoD
  rw [← gPow] at hoG
  rw [← dPow] at hoD
  have gdiv : H ∣ n.secondNumerator := Int.dvd_iff_emod_eq_zero.mpr hoG.2.1
  have zdiv : H ∣ n.secondDenominator := Int.dvd_iff_emod_eq_zero.mpr hoD.2.1
  have gdivInt : (2:ℤ)^j ∣ n.secondNumerator := by rw [← hH]; exact gdiv
  have h4 : 4*h ∣ H := by rw [he, hH]; exact AstraLog6430.scale_dvd j l hl
  have h2 : 2*h ∣ H := dvd_trans ⟨2, by ring⟩ h4
  have H8 : (8:ℤ) ∣ H := by
    rw [hH, show (8:ℤ)=2^3 by decide]
    exact pow_dvd_pow _ j3
  have hg8 : 8 ≤ H := Int.le_of_dvd (by dsimp [H]; positivity) H8
  have g8div := H8.trans gdiv
  have sep (hl0 : l=0) : -1 ≤ h*d := by
    rw [he,hl0,pow_zero,one_mul]
    omega
  have par (hl0 : l≠0) : (Kx-rX+w)%2=0 := by
    have div : (2:ℤ) ∣ h := by
      rw [he]
      exact dvd_pow_self _ hl0
    have hprod : (2:ℤ) ∣ h*ord x f := dvd_mul_of_dvd_left div _
    rw [hord] at hprod
    have zd2 : (2:ℤ) ∣ n.secondDenominator := dvd_trans (by decide : (2:ℤ) ∣ 8) (H8.trans zdiv)
    clear * - hprod zd2
    omega
  have depth := AstraLog6430.depth_of_log j l n.secondNumerator h (ord x f) d
    n.secondDenominator (Kx-rX+w) hl he gdivInt (by rw [← hH];exact zdiv) (by linarith only [hord]) lo
  have sI := arithmetic_site data input atSite pr
  have hS := sI.so
  rw [ai, av]
  change 0 ≤ AstraLog6430.gain j l kind.lowAllowance (orderOneCredit D x) kind.threeCredit Kx rX
    n.finalSource w n.secondNumerator (h*d)
  by_cases g0 : n.secondNumerator = 0
  · obtain ⟨_, _, _, hw, hneg, hthree⟩ := wall1_caseA_bounds pr g0
    rw [g0]
    exact AstraLog6430.zero sI hw hneg hthree
      (AstraLog6430.away_log_bound hh (h2.trans zdiv) (by linarith only [hord]) lo) sep par (by rw [g0] at depth;exact depth)
  have gpos : 0 < n.secondNumerator := lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm g0)
  have G8 := hg8.trans (Int.le_of_dvd gpos gdiv)
  have j16 (hj : j≠3) : (16:ℤ) ∣ n.secondNumerator := by
    refine dvd_trans ?_ gdivInt
    rw [show (16:ℤ)=2^4 by decide]
    exact pow_dvd_pow _ (show 4≤ j by omega)
  have ve (hv : kind.threeCredit=1) : n.finalSource=1 := by
    have nd : ∀ k : TerminalSiteKind, k.threeCredit=1 → k.isNode=1 := by
      intro k; cases k <;> decide
    rw [pr.originY1 (nd kind hv), ite_eq_left gpos]
  have hz : n.secondDenominator = 0 := by
    rcases pr.coprime_second with a | a
    · exact (g0 a).elim
    · exact a
  have h4G := h4.trans gdiv
  have hG4 : 4*h ≤ n.secondNumerator :=
    Int.le_of_dvd (by omega) h4G
  have d1 : -1 ≤ d := by omega
  have hLo : -h ≤ h*d := by
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left d1 hh.le
  by_cases far : n.secondNumerator ≤ rX ∧
      (l≠0 → j≠3 → 5*n.secondNumerator≤4*rX ∨ 2*n.secondNumerator≤ w+rX)
  · have wu : w ≤ 2*rX+kind.lowAllowance := by
      by_cases wr : w ≤ rX
      · have := sI.ii
        omega
      obtain ⟨_,_,_,_, main | corner⟩ := wall1_caseC_dichotomy pr G8 (lt_of_not_ge wr)
      · obtain ⟨_,_, cap, _⟩ := main
        have := sI.vn
        unfold w rX at *
        omega
      · obtain ⟨one,_, eq,_⟩ := corner
        unfold w rX at *
        omega
    exact AstraLog6430.far sI G8 far.1 (by linarith only [hLo, hG4]) g8div wu sep depth j16 far.2
  have far0 : 4*rX<5*n.secondNumerator := by
    by_contra! h
    exact far ⟨by omega, fun _ _ => Or.inl h⟩
  have far1 (hwr : w≤ rX) : w+rX<2*n.secondNumerator := by
    by_contra! h
    exact far ⟨by omega, fun _ _ => Or.inr h⟩
  have near (hC : n.crossPolynomial < n.secondNumerator)
      (hF : 0 < n.leading+2*n.secondNumerator-w-rX)
      (wBound : Kx = rX-w → w-n.secondNumerator+h ≤ kind.lowAllowance) :
      0 ≤ AstraLog6430.gain j l kind.lowAllowance (orderOneCredit D x) kind.threeCredit Kx rX
        n.finalSource w n.secondNumerator (h*d) := by
    obtain ⟨_, _, _, hLS, hthree⟩ := wall1_caseB_lt pr gpos hC
    obtain ⟨unit, h1, hn⟩ := rho_near data x df hf pr hz hF hLS
    have hK : Kx=rX-w := by rw [unit, hz, mul_zero, zero_add] at hord; omega
    have hlog := log_near_even x fn df h1 unit
    have hc : 2*n.crossPolynomial ≤ rX+kind.lowAllowance := by
      have hp := (wall1_basic pr).1
      have hl := pr.source_lower
      linarith only [hp, hl]
    have hlog' := mul_le_mul_of_nonneg_left hlog hh.le
    exact AstraLog6430.near sI hthree hK
      (AstraLog6430.near_log_bound hh (h2.trans gdiv) hc pr.cross_polynomial_nonneg
        pr.first_denominator_nonneg pr.leading_nonneg (wBound hK) hlog' hn) G8 g8div ve j16
  by_cases hwr : w ≤ rX
  · have hC : n.crossPolynomial < n.secondNumerator := by
      by_contra! hc
      have hb := (wall1_caseB_ge pr gpos hc).2.1
      linarith only [hb, far0, sI.iv, sI.vn, G8]
    apply near hC
    · linarith only [pr.leading_nonneg, far1 hwr]
    · intro hK
      by_cases fr : rX< n.secondNumerator
      · linarith only [hS, hK, sI.vn, sI.bn, G8, fr, hG4]
      · have hv : l≠0 ∧ j≠3 := by
          by_contra! hh
          exact far ⟨by omega, fun h₁ h₂ => False.elim (h₂ (hh h₁))⟩
        have h8 : 8*h ≤ n.secondNumerator := by
          have hd : 8*h ∣ n.secondNumerator := by
            rw [he, show (8:ℤ)*2^l=2^(l+3) by rw [pow_add]; ring]
            exact dvd_trans (pow_dvd_pow _ (show l+3≤ j by omega)) gdivInt
          exact Int.le_of_dvd gpos hd
        linarith only [hS, hK, sI.vn, sI.bn, far0, h8, G8]
  · obtain ⟨hC, _, _, _, main | corner⟩ := wall1_caseC_dichotomy pr G8 (lt_of_not_ge hwr)
    · obtain ⟨we, _, wu, _, pay, _⟩ := main
      refine AstraLog6430.mainCase sI G8 pr.leading_nonneg (fun v => ((wall1_basic pr).2.2.2.2.2.2.2.2.1 v).2.1)
        we wu pay ?_ sep g8div depth (by omega) j16
      intro bad
      have bad' := AstraLog6430.bad_log_of_powers j l n.secondNumerator h (ord x f) d
        j3 hl he gdivInt G8 lo bad
      rw [hz, zero_add] at hord
      rwa [hord] at bad'
    · obtain ⟨i1, _, ww, _, rr, hF, _⟩ := corner
      exact near hC hF (by intro _; linarith only [ww, rr, hG4, G8, i1])

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfAlphaTerminalLogLocal6430

-- Source unit AlphaTerminalLogSum6430.lean
section UnitOfAlphaTerminalLogSum6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Hasse2 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem denominator_coordinate :
    (B.den.natDegree : ℚ) = (terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2 := by
  have h := congrArg spatialDegree B.odd_eq
  have dn := plane_ne B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero 2 dn), spatialDegree_pow dn, spatialDegree_algebraMap] at h
  have hr := congrArg (fun i : ℤ => (i : ℚ)) h
  push_cast at hr
  change (B.den.natDegree : ℚ) =
    ((spatialDegree (rationalOdd A.layer.next) : ℚ)-(spatialDegree B.next : ℚ))/2
  linarith only [hr]

theorem source_coordinate :
    ((alphaY (C A.eta) B.num B.den).natDegree : ℚ) = yDegree (terminalCoordinates A B r) := by
  have e := congrArg (fun i : ℤ => (i : ℚ)) (A.second_layer_degree_eq B)
  push_cast at e
  change ((alphaY (C A.eta) B.num B.den).natDegree : ℚ) =
    (spatialDegree A.layer.next : ℚ)-2*(spatialDegree B.next : ℚ)
  linarith only [e]

theorem u_coordinate :
    (spatialDegree A.P : ℚ)+(spatialDegree B.next : ℚ)+yDegree (terminalCoordinates A B r) =
      uDegree (terminalCoordinates A B r) := by
  let x := terminalCoordinates A B r
  change x 17+x 19+(x 15-2*x 19)=x 17+x 15-x 19
  ring

theorem derivative_global (data : A.TerminalData B r) (input : NativeInputs A r)
    (j l : ℕ) (j3 : 3 ≤ j) (hl : l+3 ≤ j ∨ (j=3 ∧ l=1))
    (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J^(2^j)) (dPow : B.den = e^(2^j))
    (df₂ : (J*e).derivative ≠ 0)
    (f : EL) (df : rationalDerivative f ≠ 0) (hf : rho data = f^(2^l)) :
    logRow (terminalCoordinates A B r) := by
  let g := ext (planeMap (A.secondG B))
  let rv := ext R
  let k := ext A.terminalK
  let d := ext (A.terminalD B)
  let y := ext (A.terminalY B)
  let log := rationalDerivative f/f
  let sites : Finset L :=
    ((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
    ((terminalSupport y ∪ terminalSupport log) ∪ (alphaThreeSites D ∪ orderOneSites D))
  have sg : terminalSupport g ⊆ sites := by intro x hx; simp [sites, hx]
  have sr : terminalSupport rv ⊆ sites := by intro x hx; simp [sites, hx]
  have sk : terminalSupport k ⊆ sites := by intro x hx; simp [sites, hx]
  have sd : terminalSupport d ⊆ sites := by intro x hx; simp [sites, hx]
  have sy : terminalSupport y ⊆ sites := by intro x hx; simp [sites, hx]
  have sl : terminalSupport log ⊆ sites := by intro x hx; simp [sites, hx]
  have sv : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have sb : orderOneSites D ⊆ sites := by intro x hx; simp [sites, hx]
  let h : ℤ := ((2^l : ℕ) : ℤ)
  have fN : f ≠ 0 := by
    intro z
    exact rho_ne data (by rw [hf, z, zero_pow (by positivity)])
  have lh : h*spatialDegree log ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by dsimp [h]; positivity) ((terminal_log_degree fN df).trans (by decide))
  have hpoint (x : L) (_ : x ∈ sites) :
      0 ≤ AstraLog6430.gain j l (squarePolarAllowance D x) (orderOneCredit D x) (alphaThreeCredit D x)
        (ord x k) (2*ord x d+ord x y) (ord x y) (ord x g-ord x rv) (ord x g) (h*ord x log) :=
    pointwise_gain data input j l j3 hl J e Jn en gPow dPow f df hf x
  have sum := Finset.sum_le_sum hpoint
  have av := sum_allowance_le D sites
  obtain ⟨hg, hk, hy, hr, hd⟩ := wall1_global_degrees data input.bn input.qn input.q2 input.width
  change spatialDegree g = _ at hg
  change 2*spatialDegree k = _ at hk
  change spatialDegree y = _ at hy
  change spatialDegree rv = _ at hr
  change 2*spatialDegree d = _ at hd
  by_cases hl0 : l=0
  · simp only [AstraLog6430.gain, ite_eq_left hl0, Finset.sum_const_zero, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum,
      terminal_sum_degree g sites sg, terminal_sum_degree rv sites sr, terminal_sum_degree k sites sk,
      terminal_sum_degree d sites sd, terminal_sum_degree y sites sy, terminal_sum_degree log sites sl,
      sum_three_credit D input.cap sites sv, sum_one_credit D sites sb] at sum
    have iSum : 126*(524288 + (B.den.natDegree:ℤ))-46*spatialDegree R-
        40*spatialDegree (nativeDeterminantValue p q r)-
        137*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)+
        57*(alphaY (C A.eta) B.num B.den).natDegree-576*(D.n0:ℤ)-288*(D.n1:ℤ)+256*(D.n3:ℤ) ≤ 0 := by
      push_cast at av
      linarith only [sum, av, lh, hg, hk, hy, hr, hd]
    have qSum := Int.cast_le (R := ℚ).mpr iSum
    push_cast at qSum
    rw [denominator_coordinate (A := A) (B := B) (r := r),
      source_coordinate (A := A) (B := B) (r := r),
      u_coordinate (A := A) (B := B) (r := r)] at qSum
    exact Or.inl qSum
  · by_cases hl1 : j=3
    · have hcharge : 4*(∑ x∈sites, (ord x g-ord x g%16)) ≤
          4*(B.den.natDegree:ℤ)+(alphaY (C A.eta) B.num B.den).natDegree := by
        have href : A.secondG B=J^(2^3) := by rw [← hl1]; exact gPow
        have den : B.den=e^(2^3) := by rw [← hl1]; exact dPow
        have eq : ∑ x∈sites, (ord x g-ord x g%16)=∑ x∈sites, terminalDerivativeCharge 3 J x := by
          apply Finset.sum_congr rfl
          intro x _
          have hp := terminal_power_order 3 J Jn x
          dsimp only at hp
          rw [← href] at hp
          have hg8 : ord x g % 8 = 0 := hp.2.1
          have hc : terminalDerivativeCharge 3 J x = 8*(ord x g/8-(ord x g/8)%2) := hp.2.2.1
          clear * - hg8 hc
          omega
        rw [eq]
        exact second_ratio_even_root_cap_tight A B 3 J e Jn en df₂ href den sites
      simp only [Finset.sum_sub_distrib, terminal_sum_degree g sites sg] at hcharge
      simp only [AstraLog6430.gain, ite_eq_right hl0, ite_eq_left hl1, Finset.sum_const_zero, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum,
        terminal_sum_degree g sites sg, terminal_sum_degree rv sites sr, terminal_sum_degree k sites sk,
        terminal_sum_degree d sites sd, terminal_sum_degree y sites sy, terminal_sum_degree log sites sl,
        sum_three_credit D input.cap sites sv, sum_one_credit D sites sb] at sum
      have iSum : 124*(524288 + (B.den.natDegree:ℤ))-64*spatialDegree R-
          60*spatialDegree (nativeDeterminantValue p q r)-
          88*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)+
          21*(alphaY (C A.eta) B.num B.den).natDegree-408*(D.n0:ℤ)-176*(D.n1:ℤ)+192*(D.n3:ℤ)-
          12*(B.den.natDegree:ℤ) ≤ 0 := by
        push_cast at av
        linarith only [sum, av, lh, hg, hk, hy, hr, hd, hcharge]
      have qSum := Int.cast_le (R := ℚ).mpr iSum
      push_cast at qSum
      rw [denominator_coordinate (A := A) (B := B) (r := r),
        source_coordinate (A := A) (B := B) (r := r),
        u_coordinate (A := A) (B := B) (r := r)] at qSum
      right
      left
      unfold qDegree
      rw [add_sub_cancel_left]
      exact qSum
    · simp only [AstraLog6430.gain, ite_eq_right hl0, ite_eq_right hl1, Finset.sum_const_zero, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum,
        terminal_sum_degree g sites sg, terminal_sum_degree rv sites sr, terminal_sum_degree k sites sk,
        terminal_sum_degree d sites sd, terminal_sum_degree y sites sy, terminal_sum_degree log sites sl,
        sum_three_credit D input.cap sites sv] at sum
      have iSum : 59*(524288 + (B.den.natDegree:ℤ))-10*spatialDegree R-
          25*spatialDegree (nativeDeterminantValue p q r)-
          50*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)+
          22*(alphaY (C A.eta) B.num B.den).natDegree-125*(D.n0:ℤ)-125*(D.n1:ℤ)+120*(D.n3:ℤ) ≤ 0 := by
        push_cast at av
        linarith only [sum, av, lh, hg, hk, hy, hr, hd]
      have qSum := Int.cast_le (R := ℚ).mpr iSum
      push_cast at qSum
      rw [denominator_coordinate (A := A) (B := B) (r := r),
        source_coordinate (A := A) (B := B) (r := r),
        u_coordinate (A := A) (B := B) (r := r)] at qSum
      exact Or.inr (Or.inr qSum)

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfAlphaTerminalLogSum6430

-- Source unit AlphaTerminalLogDegrees6430.lean
section UnitOfAlphaTerminalLogDegrees6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R BetaKernel.Table B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

/-- Geometric projection of the native terminal data, independent of price and gap rows. -/
theorem native_degree_rows (data : A.TerminalData B r) (input : NativeInputs A r) :
    DegreeRows (terminalCoordinates A B r) := by
  obtain ⟨p0, bn, qn, p2, q2, r2, Tn, norm, width, cap, primitive⟩ := input
  have On : rationalOdd (nativeBetaCoefficient D) ≠ 0 := by
    rw [A.layer.odd_eq]
    exact mul_ne_zero A.layer.next_ne (pow_ne_zero _ (plane_ne A.layer.den_ne))
  let t : ℤ := (D.W_F:ℤ)-5242874
  let a : ℤ := (D.gj 2).natDegree
  let h : ℤ := ((D.gj 1).natDegree:ℤ)-2097152
  let Kd := nativeDeterminantValue p q r
  let k := spatialDegree Kd
  let E₀ := planeMap q*nativeShiftedQuotient s q r
  let e := spatialDegree E₀
  let ε := max 0 (spatialDegree (planeValue s)-wY)
  let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let ρ := spatialDegree R
  let d₁ := spatialDegree A.layer.next
  let dy : ℤ := A.layer.den.natDegree
  let dp := spatialDegree A.P
  let d₂ := spatialDegree B.next
  let fo := spatialDegree (rationalOdd A.layer.next)
  let x := terminalCoordinates A B r
  have w : (wY : ℤ) = 1048575 := by decide
  have w0 : 5242874 ≤ D.W_F := by
    have h := D.hWF_lo
    change 5242875 ≤ D.W_F+1 at h
    omega
  have qdeg := native_nonsquare_q_degree bn q qn q2 width On
  have kN : Kd≠0 := data.det_ne
  have phiCap : 2*φ+ε+3≤2*t := by
    have u := native_wronskian_cap_with_excess s 2 1 q qn q2
    change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
    change (q.natDegree:ℤ)=1048576+φ at qdeg
    unfold t
    omega
  have kcap : k+ε+5≤2*t := by
    have h := native_wronskian_quotient_cap s kN p2 q2 r2
    change k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
    unfold t
    omega
  have fdeg : φ=d₁+2*dy := by
    have eq := congrArg spatialDegree A.layer.odd_eq
    have dn := plane_ne A.layer.den_ne
    rw [spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at eq
    exact eq
  have aCap : a≤ t := by
    have e := D.natDegree_gj_le 2
    change (D.gj 2).natDegree≤ D.W_F+1-5242875 at e
    unfold a t
    omega
  have hCap : h+2≤ t := by
    have e := D.natDegree_gj_le 1
    change (D.gj 1).natDegree≤ D.W_F+1-3145725 at e
    unfold h t
    omega
  have base0 : terminalSmall.Predicate0 x := by change (0:ℚ)≤ D.n0; positivity
  have base1 : terminalSmall.Predicate1 x := by change (0:ℚ)≤ D.n1; positivity
  have base2 : terminalSmall.Predicate2 x := by change (0:ℚ)≤ D.n3; positivity
  have base9 : terminalSmall.Predicate9 x := by change (a:ℚ)≤(t:ℚ); exact_mod_cast aCap
  have base10 : terminalSmall.Predicate10 x := by change (h:ℚ)+2≤(t:ℚ); exact_mod_cast hCap
  have base8 : terminalSmall.Predicate8 x := by
    change (0:ℚ)≤(ε:ℚ)
    exact_mod_cast (le_max_left (0:ℤ) (spatialDegree (planeValue s)-wY))
  have base11 : terminalSmall.Predicate11 x := by
    change (k:ℚ)+(ε:ℚ)+5≤2*(t:ℚ)
    exact_mod_cast kcap
  have base12 : terminalSmall.Predicate12 x := by
    change 2*(φ:ℚ)+(ε:ℚ)+3≤2*(t:ℚ)
    exact_mod_cast phiCap
  have base13 : terminalSmall.Predicate13 x := by
    change (φ:ℚ)=(d₁:ℚ)+2*(dy:ℚ)
    exact_mod_cast fdeg
  have Pn : A.P≠0 := by
    intro z
    have eq := A.cross_eq B
    rw [z] at eq
    exact mul_ne_zero B.next_ne (pow_ne_zero 2 (plane_ne data.cross_ne)) eq.symm
  have Rn : R≠0 := data.R_ne
  have degree := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have sdeg := degree.degree_S
  change (spatialDegree data.S:ℚ)=(k:ℚ)+(ρ:ℚ)-(524288+((fo:ℚ)-(d₂:ℚ))/2) at sdeg
  have base14 : terminalSmall.Predicate14 x := by
    change (d₂:ℚ)≤(fo:ℚ)
    have eq := congrArg spatialDegree B.odd_eq
    have dn := plane_ne B.den_ne
    rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,
      spatialDegree_algebraMap] at eq
    have lower : d₂≤ fo := by
      change fo=d₂+2*(B.den.natDegree:ℤ) at eq
      omega
    exact_mod_cast lower
  have base15 : terminalSmall.Predicate15 x := by
    change 2*(dp:ℚ)+(d₁:ℚ)+1≤(a:ℚ)+(h:ℚ)
    have b := A.first_cross_degree bn Pn
    have intH : 2*dp+d₁+1≤ a+h := by unfold a h dp d₁; linarith only [b]
    exact_mod_cast intH
  have base16 : terminalSmall.Predicate16 x := by
    change (e:ℚ)=2*(d₁:ℚ)+2*(dy:ℚ)+(dp:ℚ)+(-(fo:ℚ))+2*(ρ:ℚ)
    have b := (data.signed_degree_rows bn qn q2 width).1
    have z := congrArg (fun n : ℤ => (n:ℚ)) b
    push_cast at z
    change (e:ℚ)=1048576+(φ:ℚ)+(d₁:ℚ)+(dp:ℚ)-(d₂:ℚ)+
      2*(spatialDegree data.S:ℚ)-2*(k:ℚ) at z
    have phid : (φ:ℚ)=(d₁:ℚ)+2*(dy:ℚ) := by exact_mod_cast fdeg
    linarith only [z,sdeg,phid]
  have base17 : terminalSmall.Predicate17 x := by
    change (a:ℚ)+((d₁:ℚ)-2*(d₂:ℚ))+4*((k:ℚ)+(ρ:ℚ)-(524288+((fo:ℚ)-(d₂:ℚ))/2))+
      2097176≤9*(t:ℚ)
    have b := Int.cast_le (R:=ℚ).mpr (data.resultant_degree_cap p2 q2 r2)
    push_cast at b
    have tQ : (t:ℚ)=(D.W_F:ℚ)-5242874 := by unfold t; push_cast; rfl
    rw [tQ]
    have b' : ((D.gj 2).natDegree:ℚ)+(d₁:ℚ)-2*(d₂:ℚ)+4*(spatialDegree data.S:ℚ)+2097176≤9*((D.W_F:ℚ)-5242874) := b
    have aQ : (a:ℚ)=((D.gj 2).natDegree:ℚ) := Int.cast_natCast _
    rw [aQ]
    linarith only [b',sdeg]
  have plane : terminalSmall.FirstPlaneUpper x := by
    have lim := A.first_plane_degree_cap bn qn Pn Rn p2 q2 width On
    rcases lim with lim|lim
    · left
      change (dp:ℚ)+(ρ:ℚ)≤(dy:ℚ)+(t:ℚ)/2+(-(2:ℚ))
      have h : 2*(dp+ρ)≤2*dy+t-4 := lim
      have b := Int.cast_le (R:=ℚ).mpr h
      push_cast at b
      linarith only [b]
    · right
      change (dp:ℚ)+(ρ:ℚ)≤(dy:ℚ)+((h:ℚ)+(t:ℚ)-(φ:ℚ))/2+(-((ε:ℚ)/4))+(-(7/4:ℚ))
      have z : 4*(dp+ρ)≤4*dy+2*(h+t-φ)-ε-7 := lim
      have b := Int.cast_le (R:=ℚ).mpr z
      push_cast at b
      linarith only [b]
  have shifted : terminalSmall.ShiftedUpper x := by
    have rcap := native_r_wronskian_degree_cap s r r2
    have nzShift := native_shifted_quotient_nonzero s p0 q r q2 r2
    have h := native_shifted_degree_max s q r qn nzShift qdeg rcap
    rcases h with first|second
    · left
      change (e:ℚ)≤(φ:ℚ)+(t:ℚ)-4
      have h : e≤φ+t-4 := first
      exact_mod_cast h
    · right
      change (e:ℚ)≤2*(φ:ℚ)+2*(ε:ℚ)-2
      exact_mod_cast second
  have polar : terminalSmall.PolarUpper x := by
    have nzShift := native_shifted_quotient_nonzero s p0 q r q2 r2
    have EN : E₀≠0 := mul_ne_zero (plane_ne qn) nzShift
    let b := planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
    have cn' := plane_ne (C_ne_zero.mpr locator_structure.2.1)
    have an := plane_ne D.g2_ne_zero
    have rel : E₀=Kd+b := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
    have bdeg : spatialDegree b=2*a+4*ρ := by
      unfold b
      rw [spatialDegree_mul (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
        spatialDegree_mul cn' (pow_ne_zero _ an),spatialDegree_pow an,spatialDegree_pow Rn,
        spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
      push_cast
      simp only [a,ρ,zero_add]
    have hd := spatialDegree_add_le (rel ▸ EN)
    rw [←rel,bdeg] at hd
    have h := le_max_iff.mp hd
    rcases h with h|h
    · left
      change (e:ℚ)≤(k:ℚ)
      exact_mod_cast h
    · right
      change (e:ℚ)≤2*(a:ℚ)+4*(ρ:ℚ)
      exact_mod_cast h
  have odd : 2*x 18+1 ≤ x 15 := by
    change 2*(spatialDegree (rationalOdd A.layer.next):ℚ)+1 ≤ (spatialDegree A.layer.next:ℚ)
    exact_mod_cast rationalOdd_spatial_cap _ A.nextOdd_ne
  have sr : sRow x := by
    have z := NativeAlphaData.TerminalData.S_degree_lower A B data p0 bn qn p2 q2 r2 Tn norm cap primitive
    have hz := Int.cast_le (R:=ℚ).mpr z
    push_cast at hz
    unfold sRow qDegree
    change 4*(D.n3:ℚ)-2*(D.n1:ℚ)-3*(D.n0:ℚ) ≤
      x 10+x 14-(524288+(x 18-x 19)/2)
    linarith only [hz, degree.degree_S]
  exact ⟨base0, base1, base2, base8, base9, base10, base11, base12, base13,
    base14, base15, base16, base17, odd, plane, shifted, polar, sr⟩

private theorem reduced_den_degree_le {F : Type*} [Field F] (a : F[X]) (an : a ≠ 0) :
    (B6407ScaledShearPullback.denominator a).natDegree ≤ a.natDegree := by
  let g := EuclideanDomain.gcd a a.derivative
  have ga : g ∣ a := EuclideanDomain.gcd_dvd_left _ _
  have gn : g ≠ 0 := by
    intro z
    exact an (by rwa [z, zero_dvd_iff] at ga)
  have eq : g * B6407ScaledShearPullback.denominator a = a :=
    EuclideanDomain.mul_div_cancel' gn ga
  exact natDegree_le_of_dvd ⟨g, eq.symm.trans (mul_comm _ _)⟩ an

theorem reduced_leading_coordinate :
    ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) ≤ terminalCoordinates A B r 8 := by
  change ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) ≤
    (((D.gj 2).natDegree : ℤ) : ℚ)
  rw [Int.cast_natCast]
  exact Nat.cast_le.mpr (reduced_den_degree_le _ D.g2_ne_zero)

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfAlphaTerminalLogDegrees6430

-- Source unit AlphaTerminalLogFourth6430.lean
section UnitOfAlphaTerminalLogFourth6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem fourth_eight (i b v kd r e w a : ℤ)
    (s : AstraLog6430.Site i b v kd r e w) (an : 0 ≤ a) (three : v=1 → a=1)
    (we : w=16+a-r) (wu : w≤2*r+i-4*v) (pay : 5*w≤32+4*r-2*e+5*i+2)
    (km : (kd-r+w)%4=0) :
    44*v-40*i ≤ 20*kd+15*r-20*w-5*e := by
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  by_cases large : 11 ≤ r
  · linarith only [so,ii,bn,eu,pay,large,iv]
  have lo : 5 ≤ r := by omega
  have hi : r ≤ 10 := by omega
  have aHi : a ≤ 9 := by omega
  have i01 : i=0 ∨ i=1 := by omega
  have v01 : v=0 ∨ v=1 := by omega
  rcases i01 with rfl | rfl <;> rcases v01 with rfl | rfl <;>
    interval_cases r <;> omega

private theorem fourth_site {kind : TerminalSiteKind} {n : TerminalPointNumbers} {b c : ℤ}
    (pr : TerminalPointRows kind n)
    (s : AstraLog6430.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
      (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (gdiv : n.secondNumerator % 8 = 0)
    (charge : c = n.secondNumerator-n.secondNumerator%16)
    (kdiv : (n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
      (n.secondNumerator-n.firstDirection))%4=0) :
    let w := n.secondNumerator-n.firstDirection
    let r := 2*n.terminalDenominator+n.finalSource
    44*kind.threeCredit-40*kind.lowAllowance ≤
      20*n.determinantRoot+15*r-20*w-5*n.finalSource+5*c := by
  intro w r
  obtain ⟨_, _, _, _, _, _, _, _, three, _⟩ := wall1_basic pr
  have cn : 0 ≤ c := by have := pr.second_numerator_nonneg; omega
  have re : n.finalSource ≤ r := by have := s.er; have := s.rn; have := s.en; have := s.eu; omega
  have bound : w ≤ r+kind.lowAllowance → (kind.threeCredit=1 → 2≤ r) →
      44*kind.threeCredit-40*kind.lowAllowance ≤
        20*n.determinantRoot+15*r-20*w-5*n.finalSource+5*c := by
    intro hw h3
    by_cases hv : kind.threeCredit=1
    · have rr := h3 hv
      linarith only [s.so, s.ii, s.bn, s.eu, hw, rr, hv, cn]
    · have v0 : kind.threeCredit=0 := by have := s.vn; have := s.iv; have := s.ii; omega
      linarith only [s.so, s.ii, s.bn, hw, re, v0, cn]
  by_cases g0 : n.secondNumerator=0
  · have out := wall1_caseA_bounds pr g0
    exact bound out.2.2.2.1 (fun hv => (out.2.2.2.2.2 hv).1)
  have g8 : 8 ≤ n.secondNumerator := by have := pr.second_numerator_nonneg; omega
  have gp : 0 < n.secondNumerator := by omega
  by_cases hw : w ≤ r
  · apply bound (by have := s.ii; omega)
    intro hv
    by_cases hc : n.crossPolynomial < n.secondNumerator
    · exact (wall1_caseB_lt pr gp hc).2.2.2.2 hv
    · have hh := (wall1_caseB_ge pr gp (by omega)).2.1
      have hi := s.iv
      omega
  obtain ⟨_, _, _, _, main | corner⟩ := wall1_caseC_dichotomy pr g8 (by omega)
  · obtain ⟨we, _, wu, _, pay, _⟩ := main
    have an := pr.leading_nonneg
    by_cases small : n.secondNumerator = 8
    · have c0 : c = 0 := by omega
      rw [c0, mul_zero, add_zero]
      exact fourth_eight _ _ _ _ _ _ _ _ s an (fun hv => (three hv).2.1) (by omega) wu (by omega) kdiv
    · have gg : 16 ≤ n.secondNumerator := by omega
      by_cases h24 : n.secondNumerator = 24
      · have so := s.so
        have bi := s.bi
        have bn := s.bn
        have eu := s.eu
        have en := s.en
        have vn := s.vn
        have ii := s.ii
        have iv := s.iv
        have er := s.er
        change w=2*n.secondNumerator+n.leading-r at we
        change w≤2*r+kind.lowAllowance-4*kind.threeCredit at wu
        change 5*w≤4*n.secondNumerator+4*r-2*n.finalSource+5*kind.lowAllowance+2 at pay
        change 4*kind.threeCredit-3*kind.lowAllowance+b ≤ 2*n.determinantRoot-w at so
        have ce : c = 16 := by omega
        have lo : 16≤ r := by omega
        by_cases h17 : 17≤ r
        · by_cases hv : kind.threeCredit=1 <;> omega
        have r16 : r=16 := by omega
        by_cases hi : kind.lowAllowance=1 <;> omega
      have hc : 4*n.secondNumerator ≤ 5*c := by omega
      linarith only [s.so, s.eu, s.ii, s.vn, s.bn, an, we, wu, pay, hc, gg]
  · obtain ⟨i1, v0, ww, kk, rr, _, _⟩ := corner
    exact bound (by omega) (by intro hv; omega)

theorem fourth_three_global (data : A.TerminalData B r) (input : NativeInputs A r)
    (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J*e).derivative ≠ 0)
    (gPow : A.secondG B = J^(2^3)) (dPow : B.den = e^(2^3))
    (f : EL) (hf : rho data = f^4) : wall1Fourth (terminalCoordinates A B r) := by
  let g := ext (planeMap (A.secondG B))
  let rv := ext R
  let k := ext A.terminalK
  let d := ext (A.terminalD B)
  let y := ext (A.terminalY B)
  let sites : Finset L :=
    ((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
    (terminalSupport y ∪ alphaThreeSites D)
  have sg : terminalSupport g ⊆ sites := by intro x hx; simp [sites, hx]
  have sr : terminalSupport rv ⊆ sites := by intro x hx; simp [sites, hx]
  have sk : terminalSupport k ⊆ sites := by intro x hx; simp [sites, hx]
  have sd : terminalSupport d ⊆ sites := by intro x hx; simp [sites, hx]
  have sy : terminalSupport y ⊆ sites := by intro x hx; simp [sites, hx]
  have sv : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have fn : f ≠ 0 := by
    intro z
    exact rho_ne data (by rw [hf, z, zero_pow (by decide)])
  have hpoint (x : L) (_ : x ∈ sites) :
      44*alphaThreeCredit D x-40*squarePolarAllowance D x ≤
        20*ord x k+15*(2*ord x d+ord x y)-20*(ord x g-ord x rv)-5*ord x y+
          5*terminalDerivativeCharge 3 J x := by
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D input.cap x
    obtain ⟨m, pr⟩ := data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atSite
    obtain ⟨_, ai, av⟩ := atSite.site_values
    let n := data.pointNumbers x m
    change TerminalPointRows kind n at pr
    have hG := terminal_power_order 3 J Jn x
    have hZ := terminal_power_order 3 e en x
    dsimp only at hG hZ
    rw [← gPow] at hG
    rw [← dPow] at hZ
    have g8 : n.secondNumerator % 8 = 0 := hG.2.1
    have z8 : n.secondDenominator % 8 = 0 := hZ.2.1
    have hc : terminalDerivativeCharge 3 J x = 8*(n.secondNumerator/8-(n.secondNumerator/8)%2) :=
      hG.2.2.1
    have hr := rho_order data x m pr
    rw [hf, ord_pow x fn] at hr
    change 4*ord x f = n.secondDenominator+n.determinantRoot-
      (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) at hr
    have ch : terminalDerivativeCharge 3 J x = n.secondNumerator-n.secondNumerator%16 := by
      clear * - hc g8
      omega
    have km : (n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
        (n.secondNumerator-n.firstDirection))%4 = 0 := by
      clear * - hr z8
      omega
    rw [ai, av]
    change 44*kind.threeCredit-40*kind.lowAllowance ≤
      20*n.determinantRoot+15*(2*n.terminalDenominator+n.finalSource)-
        20*(n.secondNumerator-n.firstDirection)-5*n.finalSource+5*terminalDerivativeCharge 3 J x
    exact fourth_site (b := orderOneCredit D x) pr (arithmetic_site data input atSite pr) g8 ch km
  have sum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree g sites sg, terminal_sum_degree rv sites sr, terminal_sum_degree k sites sk,
    terminal_sum_degree d sites sd, terminal_sum_degree y sites sy, sum_three_credit D input.cap sites sv] at sum
  have low := sum_allowance_le D sites
  have charge := second_ratio_even_root_cap_tight A B 3 J e Jn en df gPow dPow sites
  obtain ⟨hg, hk, hy, hr, hd⟩ := wall1_global_degrees data input.bn input.qn input.q2 input.width
  change spatialDegree g = _ at hg
  change 2*spatialDegree k = _ at hk
  change spatialDegree y = _ at hy
  change spatialDegree rv = _ at hr
  change 2*spatialDegree d = _ at hd
  have row :
      80*524288-80*spatialDegree R+60*(B.den.natDegree:ℤ)-40*spatialDegree (nativeDeterminantValue p q r)-
        60*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)+
        15*(alphaY (C A.eta) B.num B.den).natDegree-160*((D.n0+D.n1:ℕ):ℤ)+176*(D.n3:ℤ) ≤ 0 := by
    linarith only [sum, low, charge, hg, hk, hy, hr, hd]
  have qRow := Int.cast_le (R := ℚ).mpr row
  push_cast at qRow
  rw [denominator_coordinate (A := A) (B := B) (r := r),
    source_coordinate (A := A) (B := B) (r := r),
    u_coordinate (A := A) (B := B) (r := r)] at qRow
  let x := terminalCoordinates A B r
  have eq : qDegree x-524288 = (x 18-x 19)/2 := by unfold qDegree; ring
  change wall1Fourth x
  unfold wall1Fourth
  rw [eq]
  change 41943040-80*x 14+60*((x 18-x 19)/2)-40*x 10-60*uDegree x+
    15*yDegree x-160*(x 4+x 5)+176*x 6 ≤ 0 at qRow
  linarith only [qRow]


/-- For the fourth-power root, parity rules out equality in the basic charge
when the final source has odd order. -/
private theorem correction_int (i b v k r w e : ℤ)
    (ss : AstraLog6430.Site i b v k r e w)
    (wu : w ≤ 2*r+i)
    (km : (k-r+w)%4=0) :
    -(2*v)-2*i ≤ k+r-w-2*e := by
  obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩ := ss
  have a : 0 ≤ k+r-w+2*i := by omega
  by_cases z : k+r-w+2*i=0
  · have ww : w=2*r+i := by omega
    have rr : r%2=0 := by omega
    omega
  · have two : 2 ≤ k+r-w+2*i := by omega
    omega

theorem fourth_three_correction (data : A.TerminalData B r) (input : NativeInputs A r)
    (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J*e).derivative ≠ 0)
    (gPow : A.secondG B = J^(2^3)) (dPow : B.den = e^(2^3))
    (f : EL) (hf : rho data = f^4) : wall1Correction (terminalCoordinates A B r) := by
  let g := ext (planeMap (A.secondG B))
  let rv := ext R
  let k := ext A.terminalK
  let d := ext (A.terminalD B)
  let y := ext (A.terminalY B)
  let sites : Finset L :=
    ((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
    (terminalSupport y ∪ alphaThreeSites D)
  have sg : terminalSupport g ⊆ sites := by intro x hx; simp [sites, hx]
  have sr : terminalSupport rv ⊆ sites := by intro x hx; simp [sites, hx]
  have sk : terminalSupport k ⊆ sites := by intro x hx; simp [sites, hx]
  have sd : terminalSupport d ⊆ sites := by intro x hx; simp [sites, hx]
  have sy : terminalSupport y ⊆ sites := by intro x hx; simp [sites, hx]
  have sv : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have fn : f ≠ 0 := by
    intro z
    exact rho_ne data (by rw [hf, z, zero_pow (by decide)])
  have hpoint (x : L) (_ : x ∈ sites) :
      -(2*alphaThreeCredit D x)-2*squarePolarAllowance D x ≤
        ord x k + (2*ord x d+ord x y) - (ord x g-ord x rv) - 2*ord x y := by
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D input.cap x
    obtain ⟨m, pr⟩ := data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atSite
    obtain ⟨_, ai, av⟩ := atSite.site_values
    let n := data.pointNumbers x m
    change TerminalPointRows kind n at pr
    have hG := terminal_power_order 3 J Jn x
    have hZ := terminal_power_order 3 e en x
    dsimp only at hG hZ
    rw [← gPow] at hG
    rw [← dPow] at hZ
    have g8 : n.secondNumerator % 8 = 0 := hG.2.1
    have z8 : n.secondDenominator % 8 = 0 := hZ.2.1
    have hc : terminalDerivativeCharge 3 J x = 8*(n.secondNumerator/8-(n.secondNumerator/8)%2) :=
      hG.2.2.1
    have hr := rho_order data x m pr
    rw [hf, ord_pow x fn] at hr
    change 4*ord x f = n.secondDenominator+n.determinantRoot-
      (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) at hr
    have ch : terminalDerivativeCharge 3 J x = n.secondNumerator-n.secondNumerator%16 := by
      clear * - hc g8
      omega
    have km : (n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
        (n.secondNumerator-n.firstDirection))%4 = 0 := by
      clear * - hr z8
      omega
    have wu : n.secondNumerator-n.firstDirection ≤
        2*(2*n.terminalDenominator+n.finalSource)+kind.lowAllowance := by
      have s := arithmetic_site data input atSite pr
      have rn : 0 ≤ 2*n.terminalDenominator+n.finalSource := s.rn
      have ni := s.ii
      have vn := s.vn
      by_cases g0 : n.secondNumerator=0
      · have := (wall1_caseA_bounds pr g0).2.2.2.1
        omega
      by_cases le : n.secondNumerator-n.firstDirection ≤ 2*n.terminalDenominator+n.finalSource
      · omega
      have ge : 8 ≤ n.secondNumerator := by have := pr.second_numerator_nonneg; omega
      obtain ⟨_,_,_,_,main|corner⟩ := wall1_caseC_dichotomy pr ge (by omega)
      · have := main.2.2.1
        omega
      · have := corner.1
        have := corner.2.2.1
        omega
    rw [ai,av]
    change -(2*kind.threeCredit)-2*kind.lowAllowance ≤
      n.determinantRoot + (2*n.terminalDenominator+n.finalSource) -
        (n.secondNumerator-n.firstDirection) - 2*n.finalSource
    exact correction_int _ (orderOneCredit D x) _ _ _ _ _ (arithmetic_site data input atSite pr) wu km
  have sum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree g sites sg, terminal_sum_degree rv sites sr, terminal_sum_degree k sites sk,
    terminal_sum_degree d sites sd, terminal_sum_degree y sites sy, sum_three_credit D input.cap sites sv] at sum
  have low := sum_allowance_le D sites
  have charge := second_ratio_even_root_cap_tight A B 3 J e Jn en df gPow dPow sites
  obtain ⟨hg, hk, hy, hr, hd⟩ := wall1_global_degrees data input.bn input.qn input.q2 input.width
  change spatialDegree g = _ at hg
  change 2*spatialDegree k = _ at hk
  change spatialDegree y = _ at hy
  change spatialDegree rv = _ at hr
  change 2*spatialDegree d = _ at hd
  have row :
      2*(524288+(B.den.natDegree:ℤ))+4*(alphaY (C A.eta) B.num B.den).natDegree ≤
        spatialDegree (nativeDeterminantValue p q r)+
        2*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)+
        2*spatialDegree R+4*(D.n3:ℤ)+4*((D.n0+D.n1:ℕ):ℤ) := by
    linarith only [sum, low, hg, hk, hy, hr, hd]
  have qRow := Int.cast_le (R := ℚ).mpr row
  push_cast at qRow
  rw [denominator_coordinate (A := A) (B := B) (r := r),
    source_coordinate (A := A) (B := B) (r := r),
    u_coordinate (A := A) (B := B) (r := r)] at qRow
  let x := terminalCoordinates A B r
  change wall1Correction x
  unfold wall1Correction qDegree
  change 2*(524288+(x 18-x 19)/2)+4*yDegree x ≤
    x 10+2*uDegree x+2*x 14+4*x 6+4*(x 4+x 5) at qRow
  linarith only [qRow]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfAlphaTerminalLogFourth6430

-- Source unit ThirdLocal6438.lean
section UnitOfThirdLocal6438
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

theorem local_wall1_III_6438 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b c a1 : ℤ)
    (b0 : 0 ≤ a1) (bi : a1 ≤ kind.lowAllowance)
    (slo : 4*kind.threeCredit-3*kind.lowAllowance+a1 ≤ 2*n.determinantRoot-
      (n.secondNumerator-n.firstDirection)) :
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    let G := n.secondNumerator
    let K := n.determinantRoot
    let e := n.finalSource
    H ∣ G → H ∣ n.secondDenominator →
    c = G - H * ((G / H) % 2) →
    H * b = 4 * (n.secondDenominator + K - r + w) →
    b % 2 = 0 →
    44 * v - 50 * δ + 4 * a1 ≤ 20 * K + 15 * r - 20 * w - 5 * e + 5 * c := by
  intro H r w δ v G K e hGdiv hzdiv hc hb_eq hb_ev
  change 4*v-3*δ+a1 ≤ 2*K-w at slo
  change a1 ≤ δ at bi
  obtain ⟨hH16, hH16d, hH3, _⟩ := H_properties j hj
  obtain ⟨hc0, hG_cases, hG_2H⟩ := charge_properties H G c hH16 pr.second_numerator_nonneg hGdiv hc
  obtain ⟨hr_eq, hθ0, hK_lo, hshift, hshift_gt, he1, hδ01, hv01, hv1, hGpos_δ1⟩ := wall1_basic pr
  have he01 : e = 0 ∨ e = 1 := pr.second_source_simple
  have he_ge0 : 0 ≤ e := by rcases he01 with h' | h' <;> linarith only [b0,bi,h']
  have he_le1 : e ≤ 1 := by rcases he01 with h' | h' <;> linarith only [b0,bi,h']
  have ha0 : 0 ≤ n.leading := pr.leading_nonneg
  have hδ_ge0 : 0 ≤ δ := by rcases hδ01 with h' | h' <;> linarith only [b0,bi,h']
  rcases hG_cases with hG0 | hG_pos_cases
  · -- CASE A: G = 0
    obtain ⟨ho0, hr0, hδ1_e0, hw_le, _, hv1_A⟩ := wall1_caseA_bounds pr hG0
    rcases hv01 with hv0 | hv1'
    · rcases hδ01 with hδ0 | hδ1
      · rcases he01 with he0 | he1'
        · linarith only [b0,bi,hc0, hshift, hw_le, hr0, hv0, hδ0, he0]
        · have hr1 := he1 hδ0 he1'
          have hθ1 : 1 ≤ n.wronskianOrder := by
            have := pr.wronskian; have := pr.first_numerator_nonneg
            have := pr.second_factor; omega
          by_cases h2w : 2 * w > r
          · have hsg := hshift_gt (by linarith only [b0,bi,h2w, hδ0])
            linarith only [b0,bi,hc0, hsg, hw_le, hr1, hθ1, hv0, hδ0, he1']
          · linarith only [b0,bi,hc0, hshift, h2w, hr1, hv0, hδ0, he1']
      · have he0 := hδ1_e0 hδ1
        linarith only [b0,bi,hc0, hshift, hw_le, hr0, hv0, hδ1, he0]
    · obtain ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
      obtain ⟨hr2, hwle0, _⟩ := hv1_A hv1'
      linarith only [b0,bi,hc0, h2Kw, hr2, hwle0, hv1', hδ0, he_le1]
  · -- G > 0
    have hGpos : 0 < G := by rcases hG_pos_cases with h' | h' <;> linarith only [b0,bi,h', hH16]
    have hz0 : n.secondDenominator = 0 := by rcases pr.coprime_second with h' | h' <;> omega
    by_cases hwr : w ≤ r
    · -- CASE B: G > 0, w ≤ r
      rcases hv01 with hv0 | hv1'
      · rcases hδ01 with hδ0 | hδ1
        · rcases he01 with he0 | he1'
          · linarith only [b0,bi,hc0, hshift, hwr, hv0, hδ0, he0]
          · have hr1 := he1 hδ0 he1'
            have hθ1 : 1 ≤ n.wronskianOrder := by
              have := pr.wronskian; have := pr.first_numerator_nonneg
              have := pr.source_lower; have := pr.second_factor; omega
            by_cases h2w : 2 * w > r
            · have hsg := hshift_gt (by linarith only [b0,bi,h2w, hδ0])
              linarith only [b0,bi,hc0, hsg, hwr, hr1, hθ1, hv0, hδ0, he1']
            · linarith only [b0,bi,hc0, hshift, h2w, hr1, hv0, hδ0, he1']
        · linarith only [b0,bi,hc0, hshift, hwr, hv0, hδ1, he_le1]
      · obtain ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
        have hr2 : 2 ≤ r := by
          by_cases hC : n.crossPolynomial < G
          · exact (wall1_caseB_lt pr hGpos hC).2.2.2.2 hv1'
          · push Not at hC
            have hr2G := (wall1_caseB_ge pr hGpos hC).2.1
            rcases hG_pos_cases with h' | h' <;> linarith only [b0,bi,hr2G, h', hH16, hδ0]
        linarith only [b0,bi,hc0, h2Kw, hwr, hr2, hv1', hδ0, he_le1]
    · -- CASE C: G > 0, r < w
      push Not at hwr
      have hG16 : 16 ≤ G := by rcases hG_pos_cases with h' | h' <;> linarith only [b0,bi,h', hH16]
      obtain ⟨hC, huC, hθr, hr0, hmain_or_corner⟩ := wall1_caseC_dichotomy pr (by omega) hwr
      rcases hmain_or_corner with ⟨hw_eq, hm_eq, hw_2r, h2K, h5w, h2K_odd⟩ |
          ⟨hδ1, hv0, hw_r1, hK_m1, hr_le1, _, _⟩
      · rcases hG_pos_cases with hGH | hG2H
        · -- G = H, b is EVEN => b ≤ 4 or b ≥ 6
          have hb_split : b ≤ 4 ∨ 6 ≤ b := by omega
          rcases hb_split with hb4 | hb6
          · have h4K_b : 4 * K = H * b + 8 * r - 8 * H - 4 * n.leading := by
              linarith only [b0,bi,hb_eq, hz0, hw_eq, hGH]
            have hHb4 : H * b ≤ 4 * H := by nlinarith only [hb4, hH16]
            have h10r8 : 8 * H + 6 * n.leading - 6 * δ ≤ 10 * r := by
              linarith only [b0,bi,h4K_b, h2K, hw_eq, hGH, hHb4]
            rcases hv01 with hv0 | hv1'
            · rcases hδ01 with hδ0 | hδ1
              · by_cases ha_pos : 1 ≤ n.leading
                · linarith only [b0,bi,hGH, hH16, hc0, hw_eq, h2K, h10r8, ha_pos, hv0, hδ0, he_le1]
                · have ha_z : n.leading = 0 := by omega
                  rcases he01 with he0 | he1'
                  · linarith only [b0,bi,hGH, hH16, hc0, hw_eq, h2K, h10r8, ha_z, hv0, hδ0, he0]
                  · have hw_odd : w % 2 = 1 := by
                      have hrodd : r % 2 = 1 := by dsimp only [r]; omega
                      have hHev : H % 2 = 0 := by obtain ⟨q, hq⟩ := hH16d; omega
                      have : w = 2 * H - r := by linarith only [b0,bi,hw_eq, hGH, ha_z]
                      omega
                    have h2Ko := h2K_odd hδ0 hw_odd
                    have h10r8' : 8 * H + 2 ≤ 10 * r := by
                      linarith only [b0,bi,h4K_b, h2Ko, hw_eq, hGH, ha_z, hHb4]
                    linarith only [b0,bi,hGH, hH16, hc0, hw_eq, h2Ko, h10r8', ha_z, hv0, hδ0, he1']
              · linarith only [b0,bi,hGH, hH16, hc0, hw_eq, h2K, h10r8, ha0, hv0, hδ1, he_le1, slo, h4K_b,hHb4]
            · have ⟨hδ0, ha1, h2Kw, _, _⟩ := hv1 hv1'
              have h10r8' : 8 * H + 14 ≤ 10 * r := by
                linarith only [h4K_b, h2Kw, hw_eq, hGH, ha1, hHb4]
              linarith only [b0,bi,hGH, hH16, hc0, hw_eq, h2Kw, h10r8', ha1, hv1', hδ0, he_le1]
          · have h4K6 : 6 * H + 4 * r - 4 * w ≤ 4 * K := by
              have hHb6 : 6 * H ≤ H * b := by nlinarith only [hb6, hH16]
              linarith only [b0,bi,hHb6, hb_eq, hz0]
            let t := 3 * r - 2 * H
            have ht_lo : n.leading - δ + 4 * v ≤ t := by
              dsimp only [t]; linarith only [b0,bi,hw_2r, hw_eq, hGH]
            have h5a : 5 * n.leading ≤ 3 * t - 2 * e + 5 * δ + 2 := by
              dsimp only [t]; linarith only [b0,bi,h5w, hw_eq, hGH]
            have ht_ne0 : t % 3 ≠ 0 := sub_mul_three_mod_three_ne_zero r H hH3
            have hIII_t : 25 * t - 40 * n.leading - 5 * e ≤ 20 * K + 15 * r - 20 * w - 5 * e := by
              dsimp only [t]; linarith only [b0,bi,h4K6, hw_eq, hGH]
            rcases hv01 with hv0 | hv1'
            · rcases hδ01 with hδ0 | hδ1
              · by_cases ht16 : 16 ≤ t
                · linarith only [b0,bi,hc0, hIII_t, h5a, ht16, hv0, hδ0, he_ge0, he_le1]
                · rcases he01 with he0 | he1'
                  · have htev : t % 2 = 0 := by
                      have hrev : r % 2 = 0 := by dsimp only [r]; omega
                      have hHev : H % 2 = 0 := by obtain ⟨q, hq⟩ := hH16d; omega
                      have : (3 * r - 2 * H) % 2 = 0 := by omega
                      exact this
                    have ht_cases : t = 2 ∨ t = 4 ∨ t = 8 ∨ t = 10 ∨ t = 14 := by omega
                    rcases ht_cases with h' | h' | h' | h' | h'
                    · have ha_cap : n.leading ≤ 1 := by omega
                      linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                    · have ha_cap : n.leading ≤ 2 := by omega
                      linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                    · have ha_cap : n.leading ≤ 5 := by omega
                      linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                    · have ha_cap : n.leading ≤ 6 := by omega
                      linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                    · have ha_cap : n.leading ≤ 8 := by omega
                      linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                  · by_cases ht5 : 5 ≤ t
                    · linarith only [b0,bi,hc0, hIII_t, h5a, ht5, hv0, hδ0, he1']
                    · have ht_cases : t = 1 ∨ t = 2 ∨ t = 4 := by omega
                      rcases ht_cases with h' | h' | h'
                      · have ha_cap : n.leading ≤ 0 := by omega
                        linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he1']
                      · have ha_cap : n.leading ≤ 1 := by omega
                        linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he1']
                      · have ha_cap : n.leading ≤ 2 := by omega
                        linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he1']
              · have he1' := hGpos_δ1 hGpos hδ1
                linarith only [b0,bi,hc0, hIII_t, ht_lo, h5a, ha0, hv0, hδ1, he1']
            · have ⟨hδ0, ha1, _, _, _⟩ := hv1 hv1'
              linarith only [b0,bi,hc0, hIII_t, ht_lo, h5a, ha1, hv1', hδ0, he_le1]
        · have ⟨hc23, _⟩ := hG_2H hG2H
          let t := 3 * r - 2 * G
          have ht_lo : n.leading - δ + 4 * v ≤ t := by
            dsimp [t]; linarith only [b0,bi,hw_2r,hw_eq]
          have h5a : 5 * n.leading ≤ 3 * t - 2 * e + 5 * δ + 2 := by
            dsimp [t]; linarith only [b0,bi,h5w,hw_eq]
          have par : (t-e)%2=0 := by
            dsimp [t,r,e]
            omega
          rcases hv01 with hv0 | hv1'
          · have cut : -12*δ ≤ 5*t-6*n.leading-3*e := by
              clear * - ht_lo h5a par he01 hδ01 ha0 hv0
              clear_value t
              have cases : t≤1 ∨ 2≤ t := by omega
              rcases cases with ht|ht <;> rcases hδ01 with h|h <;> rcases he01 with x|x <;> omega
            dsimp [t] at cut
            linarith only [b0,bi,cut,hc23,hw_eq,h2K,hv0,slo]
          · have ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
            dsimp [t] at ht_lo h5a
            linarith only [b0,bi,hc23,hw_eq,ha0,h2Kw,ht_lo,h5a,hv1',hδ0,he_le1]
      · linarith only [b0,bi,hc0,hδ1,hv0,hw_r1,hK_m1,hr_le1,he_le1,slo]


end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfThirdLocal6438

-- Source unit ThirdGlobal6438.lean
section UnitOfThirdGlobal6438
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

def Wall1RowIII6438 (degR zDen degK degU degY nLow nThree nOne : ℚ) : Prop :=
  10 * 524288 - 10 * degR + (15/2 : ℚ) * zDen ≤
    5 * degK + (15 / 2 : ℚ) * degU - (15 / 8 : ℚ) * degY + 25 * nLow - 25 * nThree - 5 * nOne

/-- The order on the right is a multiple of ten. Both the single-node
and triple-node savings can be rounded before summing over the curve. -/
private theorem third_round47 (i b v K d e w c : ℤ)
    (bi : b ≤ i) (iv : i+v ≤ 1) (ev : 2 ∣ c)
    (row : 44*v-50*i+4*b ≤ 20*K+15*(2*d+e)-20*w-5*e+5*c) :
    50*v-50*i+10*b ≤ 20*K+15*(2*d+e)-20*w-5*e+5*c := by
  obtain ⟨k,rfl⟩ := ev
  omega

section GlobalBridge

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK

private lemma nzK_third38 (f : K[X]) (h : f ≠ 0) : planeMap f ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem native_terminal_wall1_III_global_6438
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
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
    (hdr0 : rationalDerivative root = 0) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    Wall1RowIII6438 degR zDen degK degU degY nLow nThree ((D.n1 : ℤ) : ℚ) := by
  let H : ℤ := ((2 ^ j : ℕ) : ℤ)
  have lift (w : E) (wn : w ≠ 0) : ext w ≠ 0 := (_root_.map_ne_zero ext).mpr wn
  have Dn := lift _ data.den_ne
  have Vn := lift _ data.terminalV_ne
  have Sn := lift _ data.S_ne
  have Yn := lift _ (A.terminalY_ne B)
  have zn : (ext (planeMap e)) ^ (2 ^ (j - 2)) ≠ 0 := pow_ne_zero _ (lift _ (nzK_third38 _ en))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero Vn Sn) Yn
    (by rw [← cPow, z, zero_pow (by decide)])
  have ratioN : wall1NormalizedV A B j e C₄ ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
  have rn : root ≠ 0 := fun hz => ratioN (by rw [ratioPow, hz, zero_pow (by positivity)])
  have hb_even_all : ∀ x : L, ord x root % 2 = 0 :=
    (ratModel_root_relations root rn).2.2.2.2.2.1 hdr0
  let gV := ext (planeMap (A.secondG B))
  let rV := ext R
  let kV := ext A.terminalK
  let dV := ext (A.terminalD B)
  let yV := ext (A.terminalY B)
  let sites : Finset L :=
    ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
    (terminalSupport yV ∪ (alphaThreeSites D ∪ orderOneSites D))
  have hsub_g : terminalSupport gV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_r : terminalSupport rV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_k : terminalSupport kV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_d : terminalSupport dV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_y : terminalSupport yV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_th : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_o : orderOneSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have hpoint : ∀ x ∈ sites,
      50 * alphaThreeCredit D x - 50 * squarePolarAllowance D x + 10 * orderOneCredit D x ≤
        20 * ord x kV + 15 * (2 * ord x dV + ord x yV) -
        20 * (ord x gV - ord x rV) - 5 * ord x yV +
        5 * terminalDerivativeCharge j J x := by
    intro x _
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
    obtain ⟨_, hδ_eq, hv_eq⟩ := atSite.site_values
    rw [hδ_eq, hv_eq]
    have hpowG := terminal_power_order j J Jn x
    have hpowE := terminal_power_order j e en x
    dsimp only at hpowG hpowE
    rw [← gPow] at hpowG
    rw [← dPow] at hpowE
    have hGdiv : H ∣ (data.pointNumbers x m).secondNumerator :=
      Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
    have hzdiv : H ∣ (data.pointNumbers x m).secondDenominator :=
      Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
    have hc_eq : terminalDerivativeCharge j J x =
        (data.pointNumbers x m).secondNumerator - H * ((data.pointNumbers x m).secondNumerator / H % 2) := by
      change terminalDerivativeCharge j J x =
        ord x (ext (planeMap (A.secondG B))) - H * (ord x (ext (planeMap (A.secondG B))) / H % 2)
      have hGdiv' : ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap (A.secondG B))) := hGdiv
      dsimp only [H]
      rw [hpowG.2.2.1, mul_sub, Int.mul_ediv_cancel' hGdiv']
    have hb_eq := wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
    have st := AlphaTerminalLog6430.arithmetic_site data
      ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩ atSite pr
    have hc2 : 2 ∣ terminalDerivativeCharge j J x := by
      have hh : 2 ∣ H := dvd_trans (by decide : (2:ℤ) ∣ 16) (H_properties j level).2.1
      rw [hc_eq]
      exact dvd_sub (dvd_trans hh hGdiv) (dvd_mul_of_dvd_left hh _)
    apply third_round47 _ _ _ _ _ _ _ _ st.bi st.iv hc2
    exact local_wall1_III_6438 pr j level (ord x root) (terminalDerivativeCharge j J x)
      (orderOneCredit D x) st.bn st.bi st.so hGdiv hzdiv hc_eq hb_eq (hb_even_all x)
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g, terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k, terminal_sum_degree dV sites hsub_d,
    terminal_sum_degree yV sites hsub_y] at hsum
  have hth_sum := sum_three_credit D cap sites hsub_th
  have hlow_sum := sum_allowance_le D sites
  have hc_cap := second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
  obtain ⟨hdG, hdK, hdY, hdR, hdD⟩ := wall1_global_degrees data bn qn q2 width
  have hInt :
      80 * 524288 - 80 * spatialDegree R + 60 * (B.den.natDegree : ℤ) ≤
        40 * spatialDegree (nativeDeterminantValue p q r) +
        60 * (spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)) -
        15 * ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) +
        200 * ((D.n0 + D.n1 : ℕ) : ℤ) - 200 * (D.n3 : ℤ) - 40 * (D.n1 : ℤ) := by
    rw [sum_one_credit D sites hsub_o, hth_sum, hdG, hdY, hdR] at hsum
    linarith only [hsum, hlow_sum, hc_cap, hdK, hdD]
  have hQ := Int.cast_le (R := ℚ).mpr hInt
  push_cast at hQ
  unfold Wall1RowIII6438
  push_cast
  linarith only [hQ]


end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfThirdGlobal6438
