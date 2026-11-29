import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointBounds6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointBonuses6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalSums6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalHighDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrors6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalTransport
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5300

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)


variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem native_terminal_small_place_row
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : j=3 ∨ j=4) (J : K[X]) (Jn : J≠0) (gPow : A.secondG B=J^(2^j))
    (x : L) :
    24*ord x (ext (terminalCost s p q r))≤40*ord x (ext (A.terminalD B))+
      6*terminalDerivativeCharge j J x+16*ord x (ext data.S)+terminalSmallBonus D x := by
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  let n := data.pointNumbers x m
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  rw [terminalCost_order s p q r un data.det_ne,←atSite.site_bonuses.1]
  obtain ⟨root8,charge0,charge16,charge8⟩ := terminal_small_power_charge j level J Jn x
  rw [←gPow] at root8 charge16 charge8
  exact pr.small_cost (terminalDerivativeCharge j J x) charge0 charge16 charge8 root8

private theorem terminal_small_degree_bound {F : Type*} [Field F] [IsAlgClosed F]
    (u v S : FractionRing F[X]) (places : Finset F)
    (hu : terminalSupport u⊆places) (hv : terminalSupport v⊆places)
    (hs : terminalSupport S⊆places) (charge bonus : F→ℤ) (source budget : ℤ)
    (mass : 2*(∑ x∈places,charge x)≤source) (mark : (∑ x∈places,bonus x)=budget)
    (bound : ∀ x∈places,24*ord x u≤40*ord x v+6*charge x+16*ord x S+bonus x) :
    24*spatialDegree u≤40*spatialDegree v+3*source+16*spatialDegree S+budget := by
  have h := Finset.sum_le_sum bound
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,terminal_sum_degree u places hu,
    terminal_sum_degree v places hv,terminal_sum_degree S places hs,mark] at h
  linarith only [mass,h]

theorem native_terminal_small_power_excluded
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (rows : TerminalComparisonRows (terminalCoordinates A B r))
    (j : ℕ) (level : j=3 ∨ j=4) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j)) (df : (J*e).derivative≠0) :
    False := by
  let u := terminalCost s p q r
  let v := A.terminalD B
  let S := data.S
  let source := A.terminalY B
  let places := terminalSupport (ext u)∪(terminalSupport (ext v)∪(terminalSupport (ext S)∪
    (alphaThreeSites D∪(terminalMarkedSites (fun i => D.k i=1)∪terminalMarkedSites (fun i => D.k i=0)))))
  have hu : terminalSupport (ext u)⊆places := Finset.subset_union_left
  have hv : terminalSupport (ext v)⊆places := Finset.subset_union_left.trans Finset.subset_union_right
  have hs : terminalSupport (ext S)⊆places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans Finset.subset_union_right)
  have markSub : alphaThreeSites D∪(terminalMarkedSites (fun i => D.k i=1)∪
      terminalMarkedSites (fun i => D.k i=0))⊆places :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have ht := Finset.subset_union_left.trans markSub
  have ho := Finset.subset_union_left.trans (Finset.subset_union_right.trans markSub)
  have hz := Finset.subset_union_right.trans (Finset.subset_union_right.trans markSub)
  have yn : spatialDegree source=(alphaY (C A.eta) B.num B.den).natDegree := spatialDegree_algebraMap _
  have charge := A.second_ratio_even_root_cap B j J e Jn en df gPow dPow places
  have rootMass : 2*(∑ x∈places,terminalDerivativeCharge j J x)≤spatialDegree source := by
    rw [yn]
    unfold terminalDerivativeCharge
    rw [←Finset.mul_sum,←mul_assoc]
    exact charge
  have marker := sum_terminalSmallBonus D cap places ht ho hz
  have point (x : L) (_ : x∈places) : 24*ord x (ext u)≤40*ord x (ext v)+
      6*terminalDerivativeCharge j J x+16*ord x (ext S)+terminalSmallBonus D x :=
    native_terminal_small_place_row data p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J Jn gPow x
  have bnd := terminal_small_degree_bound (ext u) (ext v) (ext S) places hu hv hs
    (terminalDerivativeCharge j J) (terminalSmallBonus D) (spatialDegree source) _ rootMass marker point
  have uN : u≠0 := inv_ne_zero (mul_ne_zero (native_shifted_quotient_nonzero s p0 q r q2 r2) data.det_ne)
  rw [spatialDegree_extend _ _ uN,spatialDegree_extend _ _ data.den_ne,
    spatialDegree_extend _ _ data.S_ne] at bnd
  have coords := native_terminal_high_degrees data bn qn p0 q2 r2 width
  apply rows.exclude_transport_small
  unfold terminalTransportSmall.Predicate18
  have hb := Int.cast_le (R:=ℚ).mpr bnd
  push_cast at hb
  change 24*(spatialDegree u:ℚ)≤40*(spatialDegree v:ℚ)+3*(spatialDegree source:ℚ)+
    16*(spatialDegree S:ℚ)+((-208)*(D.n3:ℚ)+144*(D.n1:ℚ)+184*(D.n0:ℚ)) at hb
  change 24*(1048576+(terminalCoordinates A B r 13)-(terminalCoordinates A B r 11)-
    (terminalCoordinates A B r 10))≤20*(terminalCoordinates A B r 17+terminalCoordinates A B r 19)+
      3*(terminalCoordinates A B r 15-2*terminalCoordinates A B r 19)+
      16*(terminalCoordinates A B r 10+terminalCoordinates A B r 14-
        (524288+(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2))+
      184*(D.n0:ℚ)+144*(D.n1:ℚ)+0*(B6407H16Total.nativeExceptional D:ℚ)+(-208)*(D.n3:ℚ)
  have U := coords.degree_cost
  have V := coords.degree_D
  have SD := coords.degree_S
  have YD := coords.degree_Y
  change (spatialDegree u:ℚ)=_ at U
  change (spatialDegree v:ℚ)=_ at V
  change (spatialDegree S:ℚ)=_ at SD
  change (spatialDegree source:ℚ)=_ at YD
  rw [U,V,SD,YD] at hb
  linarith only [hb]


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
