import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLogArithmetic6430
import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLogRoot6430
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerWall1R6430
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSFinite6407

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
  width : D.W_F + 1 - 5*wY + 2*(D.n0+D.n1) < 457000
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
    0 ≤ AstraLog6430.gain l (squarePolarAllowance D x) (orderOneCredit D x) (alphaThreeCredit D x)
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
  have sI := arithmetic_site data input atSite pr
  have hS := sI.so
  rw [ai, av]
  change 0 ≤ AstraLog6430.gain l kind.lowAllowance (orderOneCredit D x) kind.threeCredit Kx rX
    n.finalSource w n.secondNumerator (h*d)
  by_cases g0 : n.secondNumerator = 0
  · obtain ⟨_, _, _, hw, hneg, hthree⟩ := wall1_caseA_bounds pr g0
    rw [g0]
    exact AstraLog6430.zero sI hw hneg hthree
      (AstraLog6430.away_log_bound hh (h2.trans zdiv) (by linarith only [hord]) lo) sep par
  have gpos : 0 < n.secondNumerator := lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm g0)
  have G8 := hg8.trans (Int.le_of_dvd gpos gdiv)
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
  by_cases far : n.secondNumerator ≤ rX
  · exact AstraLog6430.far sI G8 far (by linarith only [hLo, hG4]) g8div
  have near (hC : n.crossPolynomial < n.secondNumerator)
      (hF : 0 < n.leading+2*n.secondNumerator-w-rX)
      (wBound : Kx = rX-w → w-n.secondNumerator+h ≤ kind.lowAllowance) :
      0 ≤ AstraLog6430.gain l kind.lowAllowance (orderOneCredit D x) kind.threeCredit Kx rX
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
        pr.first_denominator_nonneg pr.leading_nonneg (wBound hK) hlog' hn)
  by_cases hwr : w ≤ rX
  · have hC : n.crossPolynomial < n.secondNumerator := by
      by_contra! hc
      have hb := (wall1_caseB_ge pr gpos hc).2.1
      linarith only [hb, le_of_not_ge far, sI.iv, sI.vn, G8]
    apply near hC
    · linarith only [pr.leading_nonneg, hwr, lt_of_not_ge far]
    · intro hK
      linarith only [hS, hK, sI.vn, sI.bn, G8, le_of_not_ge far, hG4]
  · obtain ⟨hC, _, _, _, main | corner⟩ := wall1_caseC_dichotomy pr G8 (lt_of_not_ge hwr)
    · obtain ⟨we, _, wu, _, pay, _⟩ := main
      refine AstraLog6430.mainCase sI G8 pr.leading_nonneg (fun v => ((wall1_basic pr).2.2.2.2.2.2.2.2.1 v).2.1)
        we wu pay ?_ sep g8div
      intro bad
      have bad' := AstraLog6430.bad_log_of_powers j l n.secondNumerator h (ord x f) d
        j3 hl he gdivInt G8 lo bad
      rw [hz, zero_add] at hord
      rwa [hord] at bad'
    · obtain ⟨i1, _, ww, _, rr, hF, _⟩ := corner
      exact near hC hF (by intro _; linarith only [ww, rr, hG4, G8, i1])

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
