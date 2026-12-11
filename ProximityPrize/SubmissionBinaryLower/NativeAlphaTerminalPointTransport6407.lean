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
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalEasyFourth6410
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossD6410
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossE6410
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
  have hcomb_all : ∀ x : L,
      4*max 0 (-ord x (ext (A.terminalV B)))-
        ((4*(if 0<terminalExcess A B x then (terminalContactOrder data x).toNat/4 else 0):ℕ):ℤ)≤
      7*ord x (ext (A.terminalD B))-ord x (ext (planeMap (A.secondG B)))-
        2*ord x (ext (terminalCost s p q r))+12*squarePolarAllowance D x-
        2*orderOneCredit D x-10*alphaThreeCredit D x := by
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
  refine ⟨hden,hact,hcomb_all,?_⟩
  intro x
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  have hY0 : 0 ≤ ord x (ext (A.terminalY B)) := by
    unfold NativeAlphaData.terminalY
    rw [extended_polynomial_order]
    positivity
  cases kind with
  | exterior | high | exception | one | zero =>
    have hthr : alphaThreeCredit D x = 0 := atSite.site_values.2.2
    have hc := hcomb_all x
    rw [hthr] at hc ⊢
    linarith only [hc, hY0]
  | three =>
    obtain ⟨m,pr⟩ := localData x atSite
    have hthr : alphaThreeCredit D x = 1 := atSite.site_values.2.2
    have hy1 := pr.originY1 rfl
    change ord x (ext (A.terminalY B)) =
      if 0 < ord x (ext (planeMap (A.secondG B))) then 1 else 0 at hy1
    by_cases hG : 0 < ord x (ext (planeMap (A.secondG B)))
    · rw [if_pos hG] at hy1
      have hc := hcomb_all x
      rw [hthr] at hc ⊢
      linarith only [hc, hy1]
    · rw [if_neg hG] at hy1
      have hGn : 0 ≤ ord x (ext (planeMap (A.secondG B))) := pr.second_numerator_nonneg
      have hG0 : ord x (ext (planeMap (A.secondG B))) = 0 := by omega
      have hlead := pr.three_leading rfl
      have hmid := pr.three_middle rfl
      have hff := pr.first_factor
      have hfs := pr.first_source_simple
      have hsf := pr.second_factor
      have hwp := pr.cross_polynomial_nonneg
      have hDeq := pr.D_eq
      have hzz0 : (data.pointNumbers x m).finalSource = 0 := hy1
      change ord x (ext (A.terminalD B)) =
        (data.pointNumbers x m).secondCoefficient + (data.pointNumbers x m).crossPolynomial at hDeq
      have hD1 : 1 ≤ ord x (ext (A.terminalD B)) := by
        rcases hfs with hfs | hfs <;> omega
      have hen : ¬ 0 < terminalExcess A B x := by
        unfold terminalExcess
        omega
      rw [if_neg hen]
      simp only [Nat.mul_zero, Nat.cast_zero, sub_zero]
      have hd := hden x
      rw [hthr] at hd ⊢
      linarith only [hd, hG0, hD1, hy1]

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

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
