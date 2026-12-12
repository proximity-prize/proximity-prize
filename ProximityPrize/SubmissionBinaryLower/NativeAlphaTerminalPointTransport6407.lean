import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTight6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalDenominator6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointBounds6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointBonuses6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthRows6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalFourth6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalEasyFourth6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 5100

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz (u : K[X]) (h : u≠0) : planeMap u≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem positive_excess_root (x o g wp e₂ zz low : ℤ)
    (oL : -low≤o) (xE : x=e₂+wp) (wp0 : 0≤wp) (g0 : 0≤g)
    (f : o=2*e₂+zz) (z : zz=0 ∨ zz=1)
    (caseLow : low=0 ∨ (low=1 ∧ (g=0→zz=0))) (pos : 0<g-3*x) :
    0<g := by
  by_contra! h
  rcases caseLow with e|⟨e,c⟩
  · omega
  · have hz := c (by omega)
    omega

private theorem terminal_point_active {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (r : TerminalPointRows k n) (pos : 0<n.secondNumerator-3*n.terminalDenominator) :
    0<n.secondNumerator := by
  refine positive_excess_root n.terminalDenominator n.firstCoefficient n.secondNumerator n.crossPolynomial
    n.secondCoefficient n.finalSource k.lowAllowance r.source_lower r.D_eq r.cross_polynomial_nonneg
    r.second_numerator_nonneg r.second_factor r.second_source_simple ?_ pos
  cases k
  case exterior => exact Or.inl rfl
  case high => exact Or.inl rfl
  case exception => exact Or.inl rfl
  case three => exact Or.inl rfl
  case one =>
    exact Or.inr ⟨rfl,fun h => by rw [r.originY1 rfl,h]; decide⟩
  case zero =>
    exact Or.inr ⟨rfl,fun h => by rw [r.originY1 rfl,h]; decide⟩

theorem native_terminal_fourth_place_rows
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 4≤j) (J : K[X]) (Jn : J≠0) (gPow : A.secondG B=J^(2^j)) :
    TerminalFourthPlaceRows data := by
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cost (x : L) := terminalCost_order s p q r un data.det_ne x
  have localData (x : L) {kind : TerminalSiteKind} (atSite : TerminalSiteAt D x kind) :
      ∃ m, TerminalPointRows kind (data.pointNumbers x m) :=
    data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have root4 (x : L) (m : ℤ) :
      (data.pointNumbers x m).secondNumerator%4=0 := by
    have d := terminal_power_multiple j 2 (by omega) J Jn x
    change ord x (ext (planeMap (A.secondG B)))%4=0
    rwa [←gPow] at d
  have hden : ∀ x : L, 2*max 0 (-ord x (ext (A.terminalV B)))-2*ord x (ext (A.terminalD B))+
      ord x (ext (terminalCost s p q r))≤6*squarePolarAllowance D x-orderOneCredit D x-5*alphaThreeCredit D x := by
    intro x
    rw [cost x]
    obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
    cases kind with
    | three =>
      obtain ⟨m,pr⟩ := localData x atSite
      have h5 := pr.three_denominator_five
      have hvals := atSite.site_values
      have hall : squarePolarAllowance D x = 0 := hvals.2.1
      have hthr : alphaThreeCredit D x = 1 := hvals.2.2
      have hone : orderOneCredit D x = 0 := by
        unfold orderOneCredit
        rw [if_neg]
        intro h1
        obtain ⟨j, hj, hx⟩ := Finset.mem_map.mp h1
        have hk1 : D.k j = 1 := (Finset.mem_filter.mp hj).2
        have hlow : x ∈ squarePolarLowNodes D :=
          Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hx⟩
        unfold squarePolarAllowance at hall
        rw [if_pos hlow] at hall
        omega
      rw [hall, hthr, hone]
      unfold TerminalPointNumbers.signedCost at h5
      dsimp only [NativeAlphaData.TerminalData.pointNumbers] at h5
      linarith only [h5]
    | exterior | high | exception | one | zero =>
      have hthr : alphaThreeCredit D x = 0 := atSite.site_values.2.2
      have hb := data.denominator_order_budget p0 bn qn p2 q2 r2 Tn norm width cap primitive x
      dsimp only at hb
      rw [hthr] at hb ⊢
      linarith only [hb]
  have hact : ∀ x : L, 0<terminalExcess A B x → 0<ord x (ext (planeMap (A.secondG B))) := by
    intro x h
    obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m,pr⟩ := localData x atSite
    exact terminal_point_active pr h
  refine ⟨hden,hact,?_⟩
  intro x
  by_cases en : 0<terminalExcess A B x
  · rw [if_pos en]
    obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m,pr⟩ := localData x atSite
    let n := data.pointNumbers x m
    have i := atSite.site_values.2.1
    have er := data.fourth_error_orders x
    have eo : terminalContactOrder data x =
        4 * n.poleV + 4 * kind.lowAllowance +
          min (n.secondDenominator + n.leading + 2 * (n.secondNumerator - 3 * n.terminalDenominator) +
               2 * n.resultantDirection - n.terminalVOrder)
              (n.secondNumerator - n.terminalDenominator + n.resultantDirection + n.finalSource +
               n.firstDenominator + n.secondCoefficient + n.terminalVOrder) := by
      unfold terminalContactOrder
      rw [er.1,er.2,i]
      rfl
    have hposG : 0 < n.secondNumerator := terminal_point_active pr en
    have hcomb := pr.combined_easy_fourth_active (root4 x m) en hposG
    dsimp only at hcomb
    rw [←eo] at hcomb
    have hbonus : kind.easyFourthBonus =
        12*squarePolarAllowance D x-2*orderOneCredit D x-10*alphaThreeCredit D x := by
      have hv := atSite.site_values
      rw [hv.2.1, hv.2.2]
      cases atSite with
      | exterior away =>
        have h1 : orderOneCredit D x = 0 := by
          unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨j,_,hx⟩ := Finset.mem_map.mp h; exact away ⟨j,hx.symm⟩
        rw [h1]; decide
      | high j jj eq _ =>
        have h1 : orderOneCredit D x = 0 := by
          unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
        rw [h1]; decide
      | exception j jj ex =>
        have h1 : orderOneCredit D x = 0 := by
          unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; have hkj := ex.1; rw [ij] at hki; omega
        rw [h1]; decide
      | three j jj eq =>
        have h1 : orderOneCredit D x = 0 := by
          unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
        rw [h1]; decide
      | one j jj eq =>
        have h1 : orderOneCredit D x = 1 := by
          unfold orderOneCredit; rw [if_pos]
          exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩, jj.symm⟩
        rw [h1]; decide
      | zero j jj eq =>
        have h1 : orderOneCredit D x = 0 := by
          unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
        rw [h1]; decide
    rw [hbonus] at hcomb
    rw [cost x]
    unfold TerminalPointNumbers.poleV TerminalPointNumbers.signedCost at hcomb
    dsimp only [n, NativeAlphaData.TerminalData.pointNumbers] at hcomb
    linarith only [hcomb]
  · rw [if_neg en]
    have hd := hden x
    unfold terminalExcess at en
    push_neg at en
    simp only [Nat.mul_zero, Nat.cast_zero, sub_zero]
    linarith only [hd, en]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
