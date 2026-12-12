import ProximityPrize.SubmissionBinaryLower.R3TerminalSmallLocal6416
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointBounds6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointBonuses6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalSums6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalHighDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrors6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalTransport
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTight6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSmall6410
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

noncomputable def terminalCombinedBonus6416 (D : KerD45Data) (x : L) : ℤ :=
  (-181)*alphaThreeCredit D x+470*terminalSiteCredit (fun i => D.k i=1) x+
    472*terminalSiteCredit (fun i => D.k i=0) x

private theorem site_combinedBonus6416 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.transportBonus6416 = terminalCombinedBonus6416 D z := by
  have t := atSite.site_values.2.2
  unfold terminalCombinedBonus6416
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

private theorem sum_terminalCombinedBonus6416 (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalCombinedBonus6416 D x)=
      (-181)*(D.n3:ℤ)+470*(D.n1:ℤ)+472*(D.n0:ℤ) := by
  unfold terminalCombinedBonus6416
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_three_credit D cap _ ht,sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz]
  have one : (@Finset.filter I (fun i : I => D.k i=1) (fun _ => Classical.propDecidable _) Finset.univ).card=D.n1 := by
    unfold KerD45Data.n1
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter]
  have zero : (@Finset.filter I (fun i : I => D.k i=0) (fun _ => Classical.propDecidable _) Finset.univ).card=D.n0 := by
    unfold KerD45Data.n0
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter]
  rw [one,zero]

theorem native_terminal_combined_place_6416
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : j=3) (J : K[X]) (Jn : J≠0) (gPow : A.secondG B=J^(2^j))
    (x : L) :
    24*ord x (ext (terminalCost s p q r))≤597*ord x (ext (A.terminalD B))+37*terminalDerivativeCharge j J x+153*ord x (ext (A.terminalY B))+129*ord x (ext data.S)+(-152)*ord x (ext (nativeDeterminantValue p q r))+terminalCombinedBonus6416 D x := by
  subst j
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  rw [terminalCost_order s p q r un data.det_ne,←site_combinedBonus6416 atSite]
  have nativeCharge := terminal_power_order 3 J Jn x
  dsimp only at nativeCharge
  rw [←gPow] at nativeCharge
  have hcases : (data.pointNumbers x m).secondNumerator = 0 ∨
      (data.pointNumbers x m).secondNumerator = 8 ∨
      16 ≤ (data.pointNumbers x m).secondNumerator := by
    have h0 := nativeCharge.1
    have h1 := nativeCharge.2.2.2.2.2.1
    have h2 := nativeCharge.2.2.2.2.2.2
    change 0 ≤ (data.pointNumbers x m).secondNumerator at h0
    change (data.pointNumbers x m).secondNumerator ≤ 0 ∨ 8 ≤ (data.pointNumbers x m).secondNumerator at h1
    change (data.pointNumbers x m).secondNumerator ≤ 8 ∨ 16 ≤ (data.pointNumbers x m).secondNumerator at h2
    omega
  have hchg : (data.pointNumbers x m).secondNumerator - 8 ≤ terminalDerivativeCharge 3 J x := by
    have hc := nativeCharge.2.2.2.2.1
    rw [show ((2^3:ℕ):ℤ) = 8 by decide] at hc
    exact hc
  exact pr.transport_cost_6416 (terminalDerivativeCharge 3 J x) nativeCharge.2.2.2.1 hchg hcases

theorem native_terminal_extra_small_6416
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : j=3) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j)) (df : (J*e).derivative≠0) :
    48*(1048576+(terminalCoordinates A B r 13)-(terminalCoordinates A B r 11)-(terminalCoordinates A B r 10)) ≤ 597*((terminalCoordinates A B r 17)+(terminalCoordinates A B r 19))+343*((terminalCoordinates A B r 15)-2*(terminalCoordinates A B r 19))+258*((terminalCoordinates A B r 10)+(terminalCoordinates A B r 14)-524288-((terminalCoordinates A B r 18)-(terminalCoordinates A B r 19))/2)-304*(terminalCoordinates A B r 10)-362*(terminalCoordinates A B r 6)+940*(terminalCoordinates A B r 5)+944*(terminalCoordinates A B r 4) := by
  let u := terminalCost s p q r
  let v := A.terminalD B
  let S := data.S
  let source := A.terminalY B
  let places₀ := terminalSupport (ext u)∪(terminalSupport (ext v)∪(terminalSupport (ext S)∪
    (terminalSupport (ext source)∪(alphaThreeSites D∪(terminalMarkedSites (fun i => D.k i=1)∪terminalMarkedSites (fun i => D.k i=0))))))
  have hu : terminalSupport (ext u)⊆places₀ := Finset.subset_union_left
  have hv : terminalSupport (ext v)⊆places₀ := Finset.subset_union_left.trans Finset.subset_union_right
  have hs : terminalSupport (ext S)⊆places₀ := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans Finset.subset_union_right)
  have hy : terminalSupport (ext source)⊆places₀ := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have markSub : alphaThreeSites D∪(terminalMarkedSites (fun i => D.k i=1)∪
      terminalMarkedSites (fun i => D.k i=0))⊆places₀ :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have ht := Finset.subset_union_left.trans markSub
  have ho := Finset.subset_union_left.trans (Finset.subset_union_right.trans markSub)
  have hz := Finset.subset_union_right.trans (Finset.subset_union_right.trans markSub)
  let det := nativeDeterminantValue p q r
  let places := places₀ ∪ terminalSupport (ext det)
  have hsub : places₀⊆places := Finset.subset_union_left
  have hd : terminalSupport (ext det)⊆places := Finset.subset_union_right
  have yn : spatialDegree source=(alphaY (C A.eta) B.num B.den).natDegree := spatialDegree_algebraMap _
  have charge := A.second_ratio_even_root_cap B j J e Jn en df gPow dPow places
  have rootMass : 2*(∑ x∈places,terminalDerivativeCharge j J x)≤spatialDegree source := by
    rw [yn]
    unfold terminalDerivativeCharge
    rw [←Finset.mul_sum,←mul_assoc]
    exact charge
  have marker := sum_terminalCombinedBonus6416 D cap places (ht.trans hsub) (ho.trans hsub) (hz.trans hsub)
  have point (x : L) (_ : x∈places) : 24*ord x (ext u)≤597*ord x (ext v)+37*terminalDerivativeCharge j J x+153*ord x (ext source)+129*ord x (ext S)+(-152)*ord x (ext det)+terminalCombinedBonus6416 D x :=
    native_terminal_combined_place_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J Jn gPow x
  have total := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,terminal_sum_degree _ places (hu.trans hsub),terminal_sum_degree _ places (hv.trans hsub),terminal_sum_degree _ places (hy.trans hsub),terminal_sum_degree _ places (hs.trans hsub),terminal_sum_degree _ places hd,marker] at total
  have bound : 48*spatialDegree (ext u)≤1194*spatialDegree (ext v)+37*spatialDegree source+306*spatialDegree (ext source)+258*spatialDegree (ext S)-304*spatialDegree (ext det)-362*(D.n3:ℤ)+940*(D.n1:ℤ)+944*(D.n0:ℤ) := by linarith only [rootMass,total]
  have uN : u≠0 := inv_ne_zero (mul_ne_zero (native_shifted_quotient_nonzero s p0 q r q2 r2) data.det_ne)
  rw [spatialDegree_extend _ _ uN,spatialDegree_extend _ _ data.den_ne,spatialDegree_extend _ _ (A.terminalY_ne B),spatialDegree_extend _ _ data.S_ne,spatialDegree_extend _ _ data.det_ne] at bound
  have coords := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have U := coords.degree_cost
  have V := coords.degree_D
  have SD := coords.degree_S
  have YD := coords.degree_Y
  change (spatialDegree u:ℚ)=_ at U
  change (spatialDegree v:ℚ)=_ at V
  change (spatialDegree S:ℚ)=_ at SD
  change (spatialDegree source:ℚ)=_ at YD
  have hb := Int.cast_le (R:=ℚ).mpr bound
  push_cast at hb
  change 48*(spatialDegree u:ℚ)≤1194*(spatialDegree v:ℚ)+37*(spatialDegree source:ℚ)+306*(spatialDegree source:ℚ)+258*(spatialDegree S:ℚ)-304*(terminalCoordinates A B r 10)-362*(terminalCoordinates A B r 6)+940*(terminalCoordinates A B r 5)+944*(terminalCoordinates A B r 4) at hb
  rw [U,V,YD,SD] at hb
  linarith only [hb]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
