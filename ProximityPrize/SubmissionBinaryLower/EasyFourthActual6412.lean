import ProximityPrize.SubmissionBinaryLower.EasyAdaptiveContacts6412
import ProximityPrize.SubmissionBinaryLower.BandFourthPhysical6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5100

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem band_one_value {x : L} {k : TerminalSiteKind} (atSite : TerminalSiteAt D x k) :
    orderOneCredit D x=k.bandOne := by
  cases atSite with
  | exterior away =>
    have h1 : orderOneCredit D x = 0 := by
      unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨j,_,hx⟩ := Finset.mem_map.mp h; exact away ⟨j,hx.symm⟩
    exact h1
  | high j jj eq _ =>
    have h1 : orderOneCredit D x = 0 := by
      unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    exact h1
  | exception j jj ex =>
    have h1 : orderOneCredit D x = 0 := by
      unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; have hkj := ex.1; rw [ij] at hki; omega
    exact h1
  | three j jj eq =>
    have h1 : orderOneCredit D x = 0 := by
      unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    exact h1
  | one j jj eq =>
    have h1 : orderOneCredit D x = 1 := by
      unfold orderOneCredit; rw [if_pos]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩, jj.symm⟩
    exact h1
  | zero j jj eq =>
    have h1 : orderOneCredit D x = 0 := by
      unfold orderOneCredit; rw [if_neg]; intro h; obtain ⟨i,hi,hx⟩ := Finset.mem_map.mp h
      have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
      have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
    exact h1

def adaptiveW6412 (k : TerminalSiteKind) (n : TerminalPointNumbers) : ℤ :=
  4*n.poleV+4*k.lowAllowance+n.terminalVOrder+n.resultantDirection+n.finalSource

def AdaptivePointArithmetic6412 : Prop := ∀ (k : TerminalSiteKind) (n : TerminalPointNumbers) (block : ℤ),
  TerminalPointRows k n → n.secondNumerator%16=0 → n.secondDenominator%16=0 →
  n.bandDenominator k → n.bandCombined k → n.bandBlock k≤block → 0≤block → block%4=0 →
  adaptiveW6412 k n≤block+3 → n.bandContact k≤block+3 →
  22*n.secondNumerator+40*n.poleV ≤ 64*n.terminalDenominator+6*n.finalSource+5*n.secondDenominator+
    4*n.determinant+12*n.firstDirection+10*block+33*k.lowAllowance-6*k.bandOne-65*k.threeCredit

def AdaptivePointArithmetic6419 : Prop := ∀ (k : TerminalSiteKind) (n : TerminalPointNumbers) (block : ℤ),
  TerminalPointRows k n → n.secondNumerator%16=0 → n.secondDenominator%16=0 →
  n.bandDenominator k → n.bandCombined k → n.bandBlock k≤block → 0≤block → block%4=0 →
  adaptiveW6412 k n≤block+3 → n.bandContact k≤block+3 →
  15*n.secondNumerator+44*n.poleV ≤ 52*n.terminalDenominator+4*n.firstDirection+11*block+
    48*k.lowAllowance-92*k.threeCredit

private theorem cover_orders6412 (w t : ℤ) :
    w≤(4*adaptiveFourthNumber w t:ℕ)+3 ∧ t≤(4*adaptiveFourthNumber w t:ℕ)+3 := by
  unfold adaptiveFourthNumber
  split_ifs <;> omega

theorem native_adaptive_point_rows6412
    (arith : AdaptivePointArithmetic6412)
    (data : A.TerminalData B r)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 4≤j) (J e : K[X]) (Jn : J≠0)
    (gn : A.secondG B=J^(2^j)) (en : B.den=e^(2^j))
    (localRows : TerminalFourthPlaceRows data) :
    ∀ x : L, let block := (4*adaptiveFourthNumber (ord x (terminalFourthCleared data)) (terminalContactOrder data x):ℕ);
      22*ord x (ext (planeMap (A.secondG B)))+40*max 0 (-ord x (ext (A.terminalV B)))≤
      64*ord x (ext (A.terminalD B))+6*ord x (ext (A.terminalY B))+5*ord x (ext (planeMap B.den))+
      4*ord x (ext (nativeDeterminantValue p q r))+12*ord x (ext R)+10*(block:ℤ)+
      33*squarePolarAllowance D x-6*orderOneCredit D x-65*alphaThreeCredit D x := by
  intro x
  dsimp only
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  let n := data.pointNumbers x m
  have g16 : n.secondNumerator%16=0 := by
    have t := terminal_power_multiple j 4 level J Jn x
    change ord x (ext (planeMap (A.secondG B)))%16=0
    rwa [←gn] at t
  have en0 : e≠0 := fun z => B.den_ne (by rw [en,z,zero_pow (by positivity)])
  have d16 : n.secondDenominator%16=0 := by
    have t := terminal_power_multiple j 4 level e en0 x
    change ord x (ext (planeMap B.den))%16=0
    rwa [←en] at t
  have hv := atSite.site_values
  have one := band_one_value atSite
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cost := terminalCost_order s p q r un data.det_ne x
  have er := data.fourth_error_orders x
  have contact : terminalContactOrder data x=n.bandContact kind := by
    unfold terminalContactOrder TerminalPointNumbers.bandContact
    rw [er.1,er.2,hv.2.1]
    rfl
  have block :
      ((4*(if 0<terminalExcess A B x then (terminalContactOrder data x).toNat/4 else 0):ℕ):ℤ)=n.bandBlock kind := by
    unfold TerminalPointNumbers.bandBlock
    change ((4*(if 0<n.secondNumerator-3*n.terminalDenominator then
      (terminalContactOrder data x).toNat/4 else 0):ℕ):ℤ)=_
    rw [contact]
    split_ifs <;> omega
  have hd := localRows.denominator x
  have hc := localRows.combined x
  rw [cost,hv.2.1,one,hv.2.2] at hd
  rw [block,cost,hv.2.1,one,hv.2.2] at hc
  have hn : n.bandDenominator kind := by
    unfold TerminalPointNumbers.bandDenominator TerminalPointNumbers.poleV
    dsimp only [n,NativeAlphaData.TerminalData.pointNumbers]
    linarith only [hd]
  have hm : n.bandCombined kind := by
    unfold TerminalPointNumbers.bandCombined TerminalPointNumbers.poleV
    dsimp only [n,NativeAlphaData.TerminalData.pointNumbers] at hc ⊢
    linarith only [hc]

  let w := ord x (terminalFourthCleared data)
  let t := terminalContactOrder data x
  let newBlock : ℤ := ((4*adaptiveFourthNumber w t:ℕ):ℤ)
  have hw : w=adaptiveW6412 kind n := by
    have lift (u : E) (un : u≠0) : ext u≠0 := (_root_.map_ne_zero ext).mpr un
    have vn := lift _ data.terminalV_ne
    have sn := lift _ data.S_ne
    have yn := lift _ (A.terminalY_ne B)
    have cn : algebraMap L[X] (FractionRing L[X]) (terminalFourthDenominator A B) ≠ 0 :=
      (_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] (FractionRing L[X]))).mpr terminalFourthDenominator_ne
    unfold w terminalFourthCleared
    rw [ord_mul x (mul_ne_zero (mul_ne_zero vn sn) yn) (pow_ne_zero 4 cn),
      ord_mul x (mul_ne_zero vn sn) yn,ord_mul x vn sn,ord_pow x cn,terminalFourthDenominator_ord,hv.2.1]
    unfold adaptiveW6412 TerminalPointNumbers.poleV
    change _=4*max 0 (-ord x (ext (A.terminalV B)))+4*kind.lowAllowance+
      ord x (ext (A.terminalV B))+ord x (ext data.S)+ord x (ext (A.terminalY B))
    ring
  have old : n.bandBlock kind ≤ newBlock := by
    rw [←block]
    unfold newBlock adaptiveFourthNumber
    dsimp only [w,t]
    split_ifs <;> omega
  have close := cover_orders6412 w t
  have cw : adaptiveW6412 kind n ≤ newBlock+3 := by simpa only [newBlock,hw] using close.1
  have ct : n.bandContact kind ≤ newBlock+3 := by
    have eqt : t=n.bandContact kind := contact
    simpa only [newBlock,eqt] using close.2
  have pos : 0≤newBlock := by unfold newBlock; positivity
  have div : newBlock%4=0 := by unfold newBlock; omega
  rw [hv.2.1,one,hv.2.2]
  exact arith kind n newBlock pr g16 d16 hn hm old pos div cw ct

theorem native_adaptive_point_rows6419
    (arith : AdaptivePointArithmetic6419)
    (data : A.TerminalData B r)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 4≤j) (J e : K[X]) (Jn : J≠0)
    (gn : A.secondG B=J^(2^j)) (en : B.den=e^(2^j))
    (localRows : TerminalFourthPlaceRows data) :
    ∀ x : L, let block := (4*adaptiveFourthNumber (ord x (terminalFourthCleared data)) (terminalContactOrder data x):ℕ);
      15*ord x (ext (planeMap (A.secondG B)))+44*max 0 (-ord x (ext (A.terminalV B)))≤
      52*ord x (ext (A.terminalD B))+4*ord x (ext R)+11*(block:ℤ)+
      48*squarePolarAllowance D x-92*alphaThreeCredit D x := by
  intro x
  dsimp only
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  let n := data.pointNumbers x m
  have g16 : n.secondNumerator%16=0 := by
    have t := terminal_power_multiple j 4 level J Jn x
    change ord x (ext (planeMap (A.secondG B)))%16=0
    rwa [←gn] at t
  have en0 : e≠0 := fun z => B.den_ne (by rw [en,z,zero_pow (by positivity)])
  have d16 : n.secondDenominator%16=0 := by
    have t := terminal_power_multiple j 4 level e en0 x
    change ord x (ext (planeMap B.den))%16=0
    rwa [←en] at t
  have hv := atSite.site_values
  have one := band_one_value atSite
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cost := terminalCost_order s p q r un data.det_ne x
  have er := data.fourth_error_orders x
  have contact : terminalContactOrder data x=n.bandContact kind := by
    unfold terminalContactOrder TerminalPointNumbers.bandContact
    rw [er.1,er.2,hv.2.1]
    rfl
  have block :
      ((4*(if 0<terminalExcess A B x then (terminalContactOrder data x).toNat/4 else 0):ℕ):ℤ)=n.bandBlock kind := by
    unfold TerminalPointNumbers.bandBlock
    change ((4*(if 0<n.secondNumerator-3*n.terminalDenominator then
      (terminalContactOrder data x).toNat/4 else 0):ℕ):ℤ)=_
    rw [contact]
    split_ifs <;> omega
  have hd := localRows.denominator x
  have hc := localRows.combined x
  rw [cost,hv.2.1,one,hv.2.2] at hd
  rw [block,cost,hv.2.1,one,hv.2.2] at hc
  have hn : n.bandDenominator kind := by
    unfold TerminalPointNumbers.bandDenominator TerminalPointNumbers.poleV
    dsimp only [n,NativeAlphaData.TerminalData.pointNumbers]
    linarith only [hd]
  have hm : n.bandCombined kind := by
    unfold TerminalPointNumbers.bandCombined TerminalPointNumbers.poleV
    dsimp only [n,NativeAlphaData.TerminalData.pointNumbers] at hc ⊢
    linarith only [hc]

  let w := ord x (terminalFourthCleared data)
  let t := terminalContactOrder data x
  let newBlock : ℤ := ((4*adaptiveFourthNumber w t:ℕ):ℤ)
  have hw : w=adaptiveW6412 kind n := by
    have lift (u : E) (un : u≠0) : ext u≠0 := (_root_.map_ne_zero ext).mpr un
    have vn := lift _ data.terminalV_ne
    have sn := lift _ data.S_ne
    have yn := lift _ (A.terminalY_ne B)
    have cn : algebraMap L[X] (FractionRing L[X]) (terminalFourthDenominator A B) ≠ 0 :=
      (_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] (FractionRing L[X]))).mpr terminalFourthDenominator_ne
    unfold w terminalFourthCleared
    rw [ord_mul x (mul_ne_zero (mul_ne_zero vn sn) yn) (pow_ne_zero 4 cn),
      ord_mul x (mul_ne_zero vn sn) yn,ord_mul x vn sn,ord_pow x cn,terminalFourthDenominator_ord,hv.2.1]
    unfold adaptiveW6412 TerminalPointNumbers.poleV
    change _=4*max 0 (-ord x (ext (A.terminalV B)))+4*kind.lowAllowance+
      ord x (ext (A.terminalV B))+ord x (ext data.S)+ord x (ext (A.terminalY B))
    ring
  have old : n.bandBlock kind ≤ newBlock := by
    rw [←block]
    unfold newBlock adaptiveFourthNumber
    dsimp only [w,t]
    split_ifs <;> omega
  have close := cover_orders6412 w t
  have cw : adaptiveW6412 kind n ≤ newBlock+3 := by simpa only [newBlock,hw] using close.1
  have ct : n.bandContact kind ≤ newBlock+3 := by
    have eqt : t=n.bandContact kind := contact
    simpa only [newBlock,eqt] using close.2
  have pos : 0≤newBlock := by unfold newBlock; positivity
  have div : newBlock%4=0 := by unfold newBlock; omega
  rw [hv.2.1,hv.2.2]
  exact arith kind n newBlock pr g16 d16 hn hm old pos div cw ct

#print axioms native_adaptive_point_rows6412
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
