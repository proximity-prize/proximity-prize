import ProximityPrize.SubmissionBinaryLower.BandTerminalFourthCommon6411
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthRows6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalFourth6407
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
def BandFourthArithmetic : Prop := ∀ (kind : TerminalSiteKind) (n : TerminalPointNumbers),
    TerminalPointRows kind n → n.secondNumerator%16=0 → n.secondDenominator%16=0 →
    n.bandDenominator kind → n.bandCombined kind → n.bandEstimate kind

theorem native_band_fourth_rows
    (arith : BandFourthArithmetic)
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
    ∀ x : L, let block := (4*(if 0<terminalExcess A B x then (terminalContactOrder data x).toNat/4 else 0):ℕ);
      29*ord x (ext (planeMap (A.secondG B)))+40*max 0 (-ord x (ext (A.terminalV B)))≤
      109*ord x (ext (A.terminalD B))+16*ord x (ext (A.terminalY B))+19*ord x (ext R)+10*(block:ℤ)+
      (59*squarePolarAllowance D x-10*orderOneCredit D x-63*alphaThreeCredit D x) := by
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
  rw [block,hv.2.1,one,hv.2.2]
  exact arith kind n pr g16 d16 hn hm
#print axioms native_band_fourth_rows
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
