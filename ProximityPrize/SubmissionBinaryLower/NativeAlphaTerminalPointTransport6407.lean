import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalDenominator6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointBounds6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointBonuses6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthRows6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalFourth6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTight6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossTight6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalEasyFourth6411
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossF6411Bridge
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossD6410
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossE6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6411NativePlace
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
  have root16 (x : L) (m : ℤ) :
      (data.pointNumbers x m).secondNumerator%16=0 := by
    have d := terminal_power_multiple j 4 (by omega) J Jn x
    change ord x (ext (planeMap (A.secondG B)))%16=0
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
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := localData x atSite
  let n := data.pointNumbers x m
  have i := atSite.site_values.2.1
  have hSlo := data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  have hbonus : easyFourthBonus6411 kind =
      19*squarePolarAllowance D x-4*orderOneCredit D x-23*alphaThreeCredit D x := by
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
  have hsExt : kind = TerminalSiteKind.exterior → 0 ≤ n.resultantDirection := by
    intro hk
    have hv := atSite.site_values
    have h1 : orderOneCredit D x = 0 := by
      cases atSite with
      | exterior away =>
        unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨j,_,hx⟩ := Finset.mem_map.mp h; exact away ⟨j,hx.symm⟩
      | _ => cases hk
    have ha : squarePolarAllowance D x = 0 := by rw [← hv.2.1, hk]; rfl
    have ht : alphaThreeCredit D x = 0 := by rw [← hv.2.2, hk]; rfl
    rw [ha, ht, h1] at hSlo
    exact hSlo
  by_cases en : 0<terminalExcess A B x
  · rw [if_pos en]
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
    have hcomb := easy4_6411_active pr (root16 x m) en hposG hsExt
    dsimp only at hcomb
    rw [←eo, hbonus, cost x] at hcomb
    unfold TerminalPointNumbers.poleV TerminalPointNumbers.signedCost at hcomb
    dsimp only [n, NativeAlphaData.TerminalData.pointNumbers] at hcomb
    linarith only [hcomb]
  · rw [if_neg en]
    have hinact : n.secondNumerator ≤ 3 * n.terminalDenominator := by
      unfold terminalExcess at en; dsimp only [n, NativeAlphaData.TerminalData.pointNumbers]; omega
    have hden' : 2 * n.poleV - 2 * n.terminalDenominator + n.signedCost ≤
        6 * kind.lowAllowance - (if kind = .one then 1 else 0) - 5 * (if kind = .three then 1 else 0) := by
      have hd := hden x
      rw [cost x] at hd
      have hv := atSite.site_values
      have h1 : orderOneCredit D x = (if kind = .one then 1 else 0) := by
        cases atSite with
        | exterior away =>
          simp; unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨j,_,hx⟩ := Finset.mem_map.mp h; exact away ⟨j,hx.symm⟩
        | high j jj eq _ =>
          simp; unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
        | exception j jj ex =>
          simp; unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; have hkj := ex.1; rw [ij] at hki; omega
        | three j jj eq =>
          simp; unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
        | one j jj eq =>
          simp; unfold orderOneCredit; rw [if_pos]
          exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩, jj.symm⟩
        | zero j jj eq =>
          simp; unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
      have h3 : alphaThreeCredit D x = (if kind = .three then 1 else 0) := by
        rw [← hv.2.2]; cases kind <;> rfl
      rw [← hv.2.1, h1, h3] at hd
      unfold TerminalPointNumbers.poleV TerminalPointNumbers.signedCost
      dsimp only [n, NativeAlphaData.TerminalData.pointNumbers]
      linarith only [hd]
    have hsLo : 4 * (if kind = .three then 1 else 0) - 3 * kind.lowAllowance + (if kind = .one then 1 else 0) ≤
        n.resultantDirection := by
      have hv := atSite.site_values
      have h1 : orderOneCredit D x = (if kind = .one then 1 else 0) := by
        cases atSite with
        | exterior away =>
          simp; unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨j,_,hx⟩ := Finset.mem_map.mp h; exact away ⟨j,hx.symm⟩
        | high j jj eq _ =>
          simp; unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
        | exception j jj ex =>
          simp; unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; have hkj := ex.1; rw [ij] at hki; omega
        | three j jj eq =>
          simp; unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
        | one j jj eq =>
          simp; unfold orderOneCredit; rw [if_pos]
          exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩, jj.symm⟩
        | zero j jj eq =>
          simp; unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
      have h3 : alphaThreeCredit D x = (if kind = .three then 1 else 0) := by
        rw [← hv.2.2]; cases kind <;> rfl
      rw [← hv.2.1, h1, h3] at hSlo
      exact hSlo
    have hwReg : 0 ≤ n.terminalVOrder + n.resultantDirection + n.finalSource + 4 * n.poleV + 4 * kind.lowAllowance := by
      have hreg := terminalFourthCleared_regular data p0 bn qn p2 q2 r2 Tn norm cap primitive x
      have vn : ext (A.terminalV B) ≠ 0 := (_root_.map_ne_zero ext).mpr data.terminalV_ne
      have sn : ext data.S ≠ 0 := (_root_.map_ne_zero ext).mpr data.S_ne
      have yn : ext (A.terminalY B) ≠ 0 := (_root_.map_ne_zero ext).mpr (A.terminalY_ne B)
      have cin : algebraMap L[X] G (terminalFourthDenominator A B) ≠ 0 :=
        (_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] G)).mpr (terminalFourthDenominator_ne (A:=A) (B:=B))
      unfold terminalFourthCleared at hreg
      rw [ord_mul x (mul_ne_zero (mul_ne_zero vn sn) yn) (pow_ne_zero 4 cin),
          ord_mul x (mul_ne_zero vn sn) yn, ord_mul x vn sn, ord_pow x cin,
          terminalFourthDenominator_ord] at hreg
      rw [← i] at hreg
      unfold TerminalPointNumbers.poleV
      dsimp only [n, NativeAlphaData.TerminalData.pointNumbers]
      linarith only [hreg]
    have hcomb := easy4_6411_inactive pr hinact hden' hsLo hwReg
    dsimp only at hcomb
    have hio : terminalInactiveOrder data x =
        n.terminalVOrder + n.resultantDirection + n.finalSource + 4 * n.poleV + 4 * kind.lowAllowance := by
      unfold terminalInactiveOrder TerminalPointNumbers.poleV
      rw [i]; rfl
    rw [← hio, hbonus, cost x] at hcomb
    unfold TerminalPointNumbers.poleV TerminalPointNumbers.signedCost at hcomb
    dsimp only [n, NativeAlphaData.TerminalData.pointNumbers] at hcomb
    linarith only [hcomb]

theorem native_terminal_log_place_rows
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 5≤j) (J : K[X]) (Jn : J≠0) (gPow : A.secondG B=J^(2^j)) :
    TerminalLogPlaceRows data (terminalTransportLogBonus D) := by
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cost (x : L) := terminalCost_order s p q r un data.det_ne x
  have localData (x : L) (kind : TerminalSiteKind) (atSite : TerminalSiteAt D x kind) :
      ∃ m, TerminalPointRows kind (data.pointNumbers x m) ∧
        terminalLogTarget A B r (terminalTransportLogBonus D) x=(data.pointNumbers x m).logTarget kind ∧
        (data.pointNumbers x m).secondNumerator%32=0 := by
    obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
    refine ⟨m,pr,?_,?_⟩
    · unfold terminalLogTarget
      rw [cost x,←atSite.site_bonuses.2.1]
      rfl
    · have d := terminal_power_multiple j 5 level J Jn x
      change ord x (ext (planeMap (A.secondG B)))%32=0
      rwa [←gPow] at d
  constructor
  · intro x pos hp
    obtain ⟨kind,site⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m,pr,he,root32⟩ := localData x kind site
    obtain ⟨e1,e2⟩ := terminalLogError_orders data x
    have e1' : ord x (ext (terminalLogErrA data))=(data.pointNumbers x m).logFirst := by
      rw [e1]
      unfold TerminalPointNumbers.logFirst NativeAlphaData.TerminalData.pointNumbers
      change _=ord x (ext (planeMap B.den))+ord x (ext (planeMap (D.gj 2)))+
        ord x (ext data.S)+2*(ord x (ext (planeMap (A.secondG B)))-
        3*ord x (ext (A.terminalD B)))-2*ord x (ext (A.terminalV B))-ord x (ext (A.terminalY B))
      ring
    rw [he] at hp ⊢
    rw [e1',e2]
    exact pr.log_near root32 pos hp
  · intro x zero
    obtain ⟨kind,site⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m,pr,he,root32⟩ := localData x kind site
    rw [he]
    exact pr.log_away root32 zero

theorem native_terminal_strong_place_row
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 5≤j) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j))
    (C₄ root : G) (cPow : C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄=root^(2^(j-4))) (x : L) :
    let μ := ord x (ext (planeMap J))
    28*ord x (ext (terminalCost s p q r))≤48*ord x (ext (A.terminalD B))+
      7*((2^j:ℕ):ℤ)*(μ-μ%2)+terminalTransportLossBonus D x := by
  let ratio := terminalNormalizedV A B j e C₄
  let d := ext (A.terminalD B)
  let v := ext (A.terminalV B)
  let S := ext data.S
  let y := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e))^(2^(j-2))
  have nz₀ (f : E) (h : f≠0) : ext f≠0 := (_root_.map_ne_zero ext).mpr h
  have dn := nz₀ _ data.den_ne
  have vn := nz₀ _ data.terminalV_ne
  have sn := nz₀ _ data.S_ne
  have yn := nz₀ _ (A.terminalY_ne B)
  have zn : z≠0 := pow_ne_zero _ (nz₀ _ (nz _ en))
  have cn : C₄≠0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn
    (by rw [←cPow,z,zero_pow (by decide)])
  have ratioN : ratio≠0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root≠0 := fun e => ratioN (by unfold ratio; rw [ratioPow,e,zero_pow (by positivity)])
  have pow : (2:ℕ)^(j-2)*4=2^j := by
    rw [←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide : 2≤5).trans level)]
  have zEq : z^4=zd := by unfold z zd; rw [←pow_mul,pow,dPow,map_pow,map_pow]
  have ordR := terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
  have ordBase : ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root := by
    unfold ratio
    rw [ratioPow,ord_pow x rn]
  have gap := terminal_power_ratio_gap j ((by decide : 4≤5).trans level) (ord x ratio) (ord x root) ordBase
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  let n := data.pointNumbers x m
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  dsimp only
  rw [terminalCost_order s p q r un data.det_ne,←atSite.site_bonuses.2.2]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge
  rw [←gPow] at nativeCharge
  have h := pr.strong_cost (ord x ratio) ((2^j:ℕ):ℤ) (terminalDerivativeCharge j J x)
    ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap
  have charge : 7*terminalDerivativeCharge j J x=7*((2^j:ℕ):ℤ)*
      (ord x (ext (planeMap J))-ord x (ext (planeMap J))%2) := by
    unfold terminalDerivativeCharge
    rw [extended_polynomial_order]
    ring
  rwa [charge] at h

private theorem site_lossBonusTight {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.lossBonusTight = terminalTransportLossBonusTight D z := by
  have t := atSite.site_values.2.2
  unfold terminalTransportLossBonusTight
  rw [t]
  cases atSite with
  | exterior n =>
    simp only [terminalSiteCredit_exterior _ _ n]
    decide
  | high j jj eq reg =>
    simp only [terminalSiteCredit_at _ _ _ jj, reg, eq, show (2:ℕ)≠0 by decide, show (2:ℕ)≠1 by decide, ite_false]
    decide
  | exception j jj ex =>
    simp only [terminalSiteCredit_at _ _ _ jj, ex, ex.1, show (2:ℕ)≠0 by decide, show (2:ℕ)≠1 by decide, ite_true, ite_false]
    decide
  | three j jj eq =>
    have ne : ¬terminalExceptional D j := fun h => by have ht := h.1; omega
    simp only [terminalSiteCredit_at _ _ _ jj, ne, eq, show (3:ℕ)≠0 by decide, show (3:ℕ)≠1 by decide, ite_false]
    decide
  | one j jj eq =>
    have ne : ¬terminalExceptional D j := fun h => by have ht := h.1; omega
    simp only [terminalSiteCredit_at _ _ _ jj, ne, eq, show (1:ℕ)≠0 by decide, ite_true, ite_false]
    decide
  | zero j jj eq =>
    have ne : ¬terminalExceptional D j := fun h => by have ht := h.1; omega
    simp only [terminalSiteCredit_at _ _ _ jj, ne, eq, show (0:ℕ)≠1 by decide, ite_true, ite_false]
    decide

theorem native_terminal_strong_place_row_tight
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 5≤j) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j))
    (C₄ root : G) (cPow : C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄=root^(2^(j-4))) (x : L) :
    let μ := ord x (ext (planeMap J))
    4*ord x (ext (terminalCost s p q r))≤7*ord x (ext (A.terminalD B))+
      ((2^j:ℕ):ℤ)*(μ-μ%2)+terminalTransportLossBonusTight D x := by
  let ratio := terminalNormalizedV A B j e C₄
  let d := ext (A.terminalD B)
  let v := ext (A.terminalV B)
  let S := ext data.S
  let y := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e))^(2^(j-2))
  have nz₀ (f : E) (h : f≠0) : ext f≠0 := (_root_.map_ne_zero ext).mpr h
  have dn := nz₀ _ data.den_ne
  have vn := nz₀ _ data.terminalV_ne
  have sn := nz₀ _ data.S_ne
  have yn := nz₀ _ (A.terminalY_ne B)
  have zn : z≠0 := pow_ne_zero _ (nz₀ _ (nz _ en))
  have cn : C₄≠0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn
    (by rw [←cPow,z,zero_pow (by decide)])
  have ratioN : ratio≠0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root≠0 := fun e => ratioN (by unfold ratio; rw [ratioPow,e,zero_pow (by positivity)])
  have pow : (2:ℕ)^(j-2)*4=2^j := by
    rw [←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide : 2≤5).trans level)]
  have zEq : z^4=zd := by unfold z zd; rw [←pow_mul,pow,dPow,map_pow,map_pow]
  have ordR := terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
  have ordBase : ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root := by
    unfold ratio
    rw [ratioPow,ord_pow x rn]
  have gap := terminal_power_ratio_gap j ((by decide : 4≤5).trans level) (ord x ratio) (ord x root) ordBase
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  dsimp only
  rw [terminalCost_order s p q r un data.det_ne,←site_lossBonusTight atSite]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge
  rw [←gPow] at nativeCharge
  have hH : (32 : ℤ) ≤ ((2^j:ℕ):ℤ) := by
    have base : 32 ≤ (2^j:ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) level
    exact_mod_cast base
  have h := pr.loss_cost_tight (ord x ratio) ((2^j:ℕ):ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap
  have charge : terminalDerivativeCharge j J x = ((2^j:ℕ):ℤ) *
      (ord x (ext (planeMap J)) - ord x (ext (planeMap J)) % 2) := by
    unfold terminalDerivativeCharge
    rw [extended_polynomial_order]
  rwa [charge] at h

private theorem site_lossDBonus6410 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.lossDBonus6410 = terminalLossDBonus6410 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossDBonus6410
  rw [t]
  cases atSite with
  | exterior n =>
    simp only [terminalSiteCredit_exterior _ _ n]
    decide
  | high j jj eq _ =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2:ℕ)≠0 by decide, show (2:ℕ)≠1 by decide, ite_false]
    decide
  | exception j jj ex =>
    simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2:ℕ)≠0 by decide, show (2:ℕ)≠1 by decide, ite_false]
    decide
  | three j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3:ℕ)≠0 by decide, show (3:ℕ)≠1 by decide, ite_false]
    decide
  | one j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1:ℕ)≠0 by decide, ite_true, ite_false]
    decide
  | zero j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0:ℕ)≠1 by decide, ite_true, ite_false]
    decide

private theorem site_lossEBonus6410 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.lossEBonus6410 = terminalLossEBonus6410 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossEBonus6410
  rw [t]
  cases atSite with
  | exterior n =>
    simp only [terminalSiteCredit_exterior _ _ n]
    decide
  | high j jj eq _ =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2:ℕ)≠0 by decide, show (2:ℕ)≠1 by decide, ite_false]
    decide
  | exception j jj ex =>
    simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2:ℕ)≠0 by decide, show (2:ℕ)≠1 by decide, ite_false]
    decide
  | three j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3:ℕ)≠0 by decide, show (3:ℕ)≠1 by decide, ite_false]
    decide
  | one j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1:ℕ)≠0 by decide, ite_true, ite_false]
    decide
  | zero j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0:ℕ)≠1 by decide, ite_true, ite_false]
    decide

theorem native_terminal_loss_D_6410
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 4≤j) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j))
    (C₄ root : G) (cPow : C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄=root^(2^(j-4))) (x : L) :
    let μ := ord x (ext (planeMap J))
    28*ord x (ext (terminalCost s p q r))≤48*ord x (ext (A.terminalD B))+
      7*((2^j:ℕ):ℤ)*(μ-μ%2)+4*ord x (ext (A.terminalY B))+terminalLossDBonus6410 D x := by
  let ratio := terminalNormalizedV A B j e C₄
  let d := ext (A.terminalD B)
  let v := ext (A.terminalV B)
  let S := ext data.S
  let y := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e))^(2^(j-2))
  have nz₀ (f : E) (h : f≠0) : ext f≠0 := (_root_.map_ne_zero ext).mpr h
  have dn := nz₀ _ data.den_ne
  have vn := nz₀ _ data.terminalV_ne
  have sn := nz₀ _ data.S_ne
  have yn := nz₀ _ (A.terminalY_ne B)
  have zn : z≠0 := pow_ne_zero _ (nz₀ _ (nz _ en))
  have cn : C₄≠0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn
    (by rw [←cPow,z,zero_pow (by decide)])
  have ratioN : ratio≠0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root≠0 := fun e => ratioN (by unfold ratio; rw [ratioPow,e,zero_pow (by positivity)])
  have pow : (2:ℕ)^(j-2)*4=2^j := by
    rw [←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide : 2≤4).trans level)]
  have zEq : z^4=zd := by unfold z zd; rw [←pow_mul,pow,dPow,map_pow,map_pow]
  have ordR := terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
  have ordBase : ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root := by
    unfold ratio
    rw [ratioPow,ord_pow x rn]
  have gap := terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  dsimp only
  rw [terminalCost_order s p q r un data.det_ne,←site_lossDBonus6410 atSite]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge
  rw [←gPow] at nativeCharge
  have hH : (16 : ℤ) ≤ ((2^j:ℕ):ℤ) := by
    have base : 16 ≤ (2^j:ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) level
    exact_mod_cast base
  have h := pr.loss_D_6410 (ord x ratio) ((2^j:ℕ):ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap
  have charge : 7*terminalDerivativeCharge j J x=7*((2^j:ℕ):ℤ)*
      (ord x (ext (planeMap J))-ord x (ext (planeMap J))%2) := by
    unfold terminalDerivativeCharge
    rw [extended_polynomial_order]
    ring
  rwa [charge] at h

theorem native_terminal_loss_E_6410
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 4≤j) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j))
    (C₄ root : G) (cPow : C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄=root^(2^(j-4))) (x : L) :
    let μ := ord x (ext (planeMap J))
    11*(ord x (ext (planeMap (A.secondG B)))-ord x (ext R))≤
      3*ord x (ext (nativeDeterminantValue p q r))+
      30*ord x (ext (A.terminalD B))+6*ord x (ext (A.terminalY B))+
      3*((2^j:ℕ):ℤ)*(μ-μ%2)+terminalLossEBonus6410 D x := by
  let ratio := terminalNormalizedV A B j e C₄
  let d := ext (A.terminalD B)
  let v := ext (A.terminalV B)
  let S := ext data.S
  let y := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e))^(2^(j-2))
  have nz₀ (f : E) (h : f≠0) : ext f≠0 := (_root_.map_ne_zero ext).mpr h
  have dn := nz₀ _ data.den_ne
  have vn := nz₀ _ data.terminalV_ne
  have sn := nz₀ _ data.S_ne
  have yn := nz₀ _ (A.terminalY_ne B)
  have zn : z≠0 := pow_ne_zero _ (nz₀ _ (nz _ en))
  have cn : C₄≠0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn
    (by rw [←cPow,z,zero_pow (by decide)])
  have ratioN : ratio≠0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root≠0 := fun e => ratioN (by unfold ratio; rw [ratioPow,e,zero_pow (by positivity)])
  have pow : (2:ℕ)^(j-2)*4=2^j := by
    rw [←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide : 2≤4).trans level)]
  have zEq : z^4=zd := by unfold z zd; rw [←pow_mul,pow,dPow,map_pow,map_pow]
  have ordR := terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
  have ordBase : ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root := by
    unfold ratio
    rw [ratioPow,ord_pow x rn]
  have gap := terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  dsimp only
  rw [←site_lossEBonus6410 atSite]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge
  rw [←gPow] at nativeCharge
  have hH : (16 : ℤ) ≤ ((2^j:ℕ):ℤ) := by
    have base : 16 ≤ (2^j:ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) level
    exact_mod_cast base
  have h := pr.loss_E_6410 (ord x ratio) ((2^j:ℕ):ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap
  have charge : 3*terminalDerivativeCharge j J x=3*((2^j:ℕ):ℤ)*
      (ord x (ext (planeMap J))-ord x (ext (planeMap J))%2) := by
    unfold terminalDerivativeCharge
    rw [extended_polynomial_order]
    ring
  rwa [charge] at h


private theorem site_lossF1Bonus6411 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.lossF1Bonus6411 = terminalLossF1Bonus6411 D z := by
  have hv := atSite.site_values
  unfold terminalLossF1Bonus6411
  cases atSite with
  | exterior away =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨j, _, hx⟩ := Finset.mem_map.mp h; exact away ⟨j, hx.symm⟩
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨j, _, hx⟩ := Finset.mem_map.mp h; exact away ⟨j, hx.symm⟩
    rw [h3, h1, h0]; rfl
  | high j jj eq _ =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    rw [h3, h1, h0]; rfl
  | exception j jj ex =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; have hkj := ex.1; rw [ij] at hki; omega
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; have hkj := ex.1; rw [ij] at hki; omega
    rw [h3, h1, h0]; rfl
  | three j jj eq =>
    have h3 : alphaThreeCredit D z = 1 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    rw [h3, h1, h0]; rfl
  | one j jj eq =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 1 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_pos]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩, jj.symm⟩
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    rw [h3, h1, h0]; rfl
  | zero j jj eq =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 1 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_pos]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩, jj.symm⟩
    rw [h3, h1, h0]; rfl

private theorem site_lossF3Bonus6411 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.lossF3Bonus6411 = terminalLossF3Bonus6411 D z := by
  have hv := atSite.site_values
  unfold terminalLossF3Bonus6411
  cases atSite with
  | exterior away =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨j, _, hx⟩ := Finset.mem_map.mp h; exact away ⟨j, hx.symm⟩
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨j, _, hx⟩ := Finset.mem_map.mp h; exact away ⟨j, hx.symm⟩
    rw [h3, h1, h0]; rfl
  | high j jj eq _ =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    rw [h3, h1, h0]; rfl
  | exception j jj ex =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; have hkj := ex.1; rw [ij] at hki; omega
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; have hkj := ex.1; rw [ij] at hki; omega
    rw [h3, h1, h0]; rfl
  | three j jj eq =>
    have h3 : alphaThreeCredit D z = 1 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    rw [h3, h1, h0]; rfl
  | one j jj eq =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 1 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_pos]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩, jj.symm⟩
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    rw [h3, h1, h0]; rfl
  | zero j jj eq =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 1 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_pos]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩, jj.symm⟩
    rw [h3, h1, h0]; rfl

private theorem site_lossF4Bonus6411 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.lossF4Bonus6411 = terminalLossF4Bonus6411 D z := by
  have hv := atSite.site_values
  unfold terminalLossF4Bonus6411
  cases atSite with
  | exterior away =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨j, _, hx⟩ := Finset.mem_map.mp h; exact away ⟨j, hx.symm⟩
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨j, _, hx⟩ := Finset.mem_map.mp h; exact away ⟨j, hx.symm⟩
    rw [h3, h1, h0]; rfl
  | high j jj eq _ =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    rw [h3, h1, h0]; rfl
  | exception j jj ex =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; have hkj := ex.1; rw [ij] at hki; omega
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; have hkj := ex.1; rw [ij] at hki; omega
    rw [h3, h1, h0]; rfl
  | three j jj eq =>
    have h3 : alphaThreeCredit D z = 1 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    rw [h3, h1, h0]; rfl
  | one j jj eq =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 1 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_pos]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩, jj.symm⟩
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    rw [h3, h1, h0]; rfl
  | zero j jj eq =>
    have h3 : alphaThreeCredit D z = 0 := hv.2.2.symm
    have h1 : terminalSiteCredit (fun i => D.k i = 1) z = 0 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_neg]; intro h; obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    have h0 : terminalSiteCredit (fun i => D.k i = 0) z = 1 := by
      unfold terminalSiteCredit terminalMarkedSites; rw [if_pos]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩, jj.symm⟩
    rw [h3, h1, h0]; rfl

theorem native_terminal_loss_F1_6411
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 4≤j) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j))
    (C₄ root : G) (cPow : C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄=root^(2^(j-4))) (x : L) :
    let μ := ord x (ext (planeMap J))
    (-24)*(ord x (ext (planeMap (A.secondG B)))-ord x (ext R))+
      26*ord x (ext (terminalCost s p q r))+19*ord x (ext (nativeDeterminantValue p q r))-
      26*ord x (ext (A.terminalD B))+2*ord x (ext (A.terminalY B))-
      4*((2^j:ℕ):ℤ)*(μ-μ%2)≤terminalLossF1Bonus6411 D x := by
  let ratio := terminalNormalizedV A B j e C₄
  let d := ext (A.terminalD B); let v := ext (A.terminalV B); let S := ext data.S
  let y := ext (A.terminalY B); let zd := ext (planeMap B.den); let z := (ext (planeMap e))^(2^(j-2))
  have nz₀ (f : E) (h : f≠0) : ext f≠0 := (_root_.map_ne_zero ext).mpr h
  have dn := nz₀ _ data.den_ne; have vn := nz₀ _ data.terminalV_ne
  have sn := nz₀ _ data.S_ne; have yn := nz₀ _ (A.terminalY_ne B)
  have zn : z≠0 := pow_ne_zero _ (nz₀ _ (nz _ en))
  have cn : C₄≠0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn (by rw [←cPow,z,zero_pow (by decide)])
  have ratioN : ratio≠0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root≠0 := fun e => ratioN (by unfold ratio; rw [ratioPow,e,zero_pow (by positivity)])
  have pow : (2:ℕ)^(j-2)*4=2^j := by
    rw [←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide : 2≤4).trans level)]
  have zEq : z^4=zd := by unfold z zd; rw [←pow_mul,pow,dPow,map_pow,map_pow]
  have ordR := terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
  have ordBase : ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root := by unfold ratio; rw [ratioPow,ord_pow x rn]
  have gap := terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  dsimp only
  rw [terminalCost_order s p q r un data.det_ne,←site_lossF1Bonus6411 atSite]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge; rw [←gPow] at nativeCharge
  have hH : (16 : ℤ) ≤ ((2^j:ℕ):ℤ) := by
    have base : 16 ≤ (2^j:ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) level; exact_mod_cast base
  have h := pr.loss_F1_6411 (ord x ratio) ((2^j:ℕ):ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap
  have charge : 4*terminalDerivativeCharge j J x=4*((2^j:ℕ):ℤ)*(ord x (ext (planeMap J))-ord x (ext (planeMap J))%2) := by
    unfold terminalDerivativeCharge; rw [extended_polynomial_order]; ring
  rw [charge] at h
  unfold TerminalPointNumbers.signedCost at h
  dsimp only [NativeAlphaData.TerminalData.pointNumbers] at h
  linarith only [h]

theorem native_terminal_loss_F3_6411
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 4≤j) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j))
    (C₄ root : G) (cPow : C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄=root^(2^(j-4))) (x : L) :
    let μ := ord x (ext (planeMap J))
    (-101)*ord x (ext (planeMap (A.secondG B)))+80*ord x (ext R)+
      604*ord x (ext (terminalCost s p q r))-20*ord x (ext (nativeDeterminantValue p q r))-
      604*ord x (ext (A.terminalD B))+40*ord x (ext (A.terminalY B))-
      94*((2^j:ℕ):ℤ)*(μ-μ%2)≤terminalLossF3Bonus6411 D x := by
  let ratio := terminalNormalizedV A B j e C₄
  let d := ext (A.terminalD B); let v := ext (A.terminalV B); let S := ext data.S
  let y := ext (A.terminalY B); let zd := ext (planeMap B.den); let z := (ext (planeMap e))^(2^(j-2))
  have nz₀ (f : E) (h : f≠0) : ext f≠0 := (_root_.map_ne_zero ext).mpr h
  have dn := nz₀ _ data.den_ne; have vn := nz₀ _ data.terminalV_ne
  have sn := nz₀ _ data.S_ne; have yn := nz₀ _ (A.terminalY_ne B)
  have zn : z≠0 := pow_ne_zero _ (nz₀ _ (nz _ en))
  have cn : C₄≠0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn (by rw [←cPow,z,zero_pow (by decide)])
  have ratioN : ratio≠0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root≠0 := fun e => ratioN (by unfold ratio; rw [ratioPow,e,zero_pow (by positivity)])
  have pow : (2:ℕ)^(j-2)*4=2^j := by
    rw [←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide : 2≤4).trans level)]
  have zEq : z^4=zd := by unfold z zd; rw [←pow_mul,pow,dPow,map_pow,map_pow]
  have ordR := terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
  have ordBase : ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root := by unfold ratio; rw [ratioPow,ord_pow x rn]
  have gap := terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  dsimp only
  rw [terminalCost_order s p q r un data.det_ne,←site_lossF3Bonus6411 atSite]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge; rw [←gPow] at nativeCharge
  have hH : (16 : ℤ) ≤ ((2^j:ℕ):ℤ) := by
    have base : 16 ≤ (2^j:ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) level; exact_mod_cast base
  have h := pr.loss_F3_6411 (ord x ratio) ((2^j:ℕ):ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap
  have charge : 94*terminalDerivativeCharge j J x=94*((2^j:ℕ):ℤ)*(ord x (ext (planeMap J))-ord x (ext (planeMap J))%2) := by
    unfold terminalDerivativeCharge; rw [extended_polynomial_order]; ring
  rw [charge] at h
  unfold TerminalPointNumbers.signedCost at h
  dsimp only [NativeAlphaData.TerminalData.pointNumbers] at h
  linarith only [h]

theorem native_terminal_loss_F4_6411
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 4≤j) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j))
    (C₄ root : G) (cPow : C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄=root^(2^(j-4))) (x : L) :
    let μ := ord x (ext (planeMap J))
    (-4)*(ord x (ext (planeMap (A.secondG B)))-ord x (ext R))+
      26*ord x (ext (terminalCost s p q r))-ord x (ext (nativeDeterminantValue p q r))-
      26*ord x (ext (A.terminalD B))+2*ord x (ext (A.terminalY B))-
      4*((2^j:ℕ):ℤ)*(μ-μ%2)≤terminalLossF4Bonus6411 D x := by
  let ratio := terminalNormalizedV A B j e C₄
  let d := ext (A.terminalD B); let v := ext (A.terminalV B); let S := ext data.S
  let y := ext (A.terminalY B); let zd := ext (planeMap B.den); let z := (ext (planeMap e))^(2^(j-2))
  have nz₀ (f : E) (h : f≠0) : ext f≠0 := (_root_.map_ne_zero ext).mpr h
  have dn := nz₀ _ data.den_ne; have vn := nz₀ _ data.terminalV_ne
  have sn := nz₀ _ data.S_ne; have yn := nz₀ _ (A.terminalY_ne B)
  have zn : z≠0 := pow_ne_zero _ (nz₀ _ (nz _ en))
  have cn : C₄≠0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn (by rw [←cPow,z,zero_pow (by decide)])
  have ratioN : ratio≠0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root≠0 := fun e => ratioN (by unfold ratio; rw [ratioPow,e,zero_pow (by positivity)])
  have pow : (2:ℕ)^(j-2)*4=2^j := by
    rw [←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide : 2≤4).trans level)]
  have zEq : z^4=zd := by unfold z zd; rw [←pow_mul,pow,dPow,map_pow,map_pow]
  have ordR := terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
  have ordBase : ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root := by unfold ratio; rw [ratioPow,ord_pow x rn]
  have gap := terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  dsimp only
  rw [terminalCost_order s p q r un data.det_ne,←site_lossF4Bonus6411 atSite]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge; rw [←gPow] at nativeCharge
  have hH : (16 : ℤ) ≤ ((2^j:ℕ):ℤ) := by
    have base : 16 ≤ (2^j:ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) level; exact_mod_cast base
  have h := pr.loss_F4_6411 (ord x ratio) ((2^j:ℕ):ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap
  have charge : 4*terminalDerivativeCharge j J x=4*((2^j:ℕ):ℤ)*(ord x (ext (planeMap J))-ord x (ext (planeMap J))%2) := by
    unfold terminalDerivativeCharge; rw [extended_polynomial_order]; ring
  rw [charge] at h
  unfold TerminalPointNumbers.signedCost at h
  dsimp only [NativeAlphaData.TerminalData.pointNumbers] at h
  linarith only [h]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
