import ProximityPrize.SubmissionBinaryLower.R3TerminalSmallTransport6416
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSmall6415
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

noncomputable def terminalSmallBonus6410 (D : KerD45Data) (x : L) : ℤ :=
  -63*alphaThreeCredit D x+48*terminalSiteCredit (fun i => D.k i=1) x+
    67*terminalSiteCredit (fun i => D.k i=0) x

private theorem site_smallBonus6410 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.smallBonus6410 = terminalSmallBonus6410 D z := by
  have t := atSite.site_values.2.2
  unfold terminalSmallBonus6410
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

private theorem sum_terminalSmallBonus6410 (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalSmallBonus6410 D x)=
      -63*(D.n3:ℤ)+48*(D.n1:ℤ)+67*(D.n0:ℤ) := by
  unfold terminalSmallBonus6410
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

theorem native_terminal_small_place_row_6410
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
    12*ord x (ext (terminalCost s p q r))≤19*ord x (ext (A.terminalD B))+
      3*terminalDerivativeCharge j J x+
      3*ord x (ext (A.terminalY B))+terminalSmallBonus6410 D x := by
  subst j
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  rw [terminalCost_order s p q r un data.det_ne,←site_smallBonus6410 atSite]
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
  exact pr.small_cost_6410 (terminalDerivativeCharge 3 J x) nativeCharge.2.2.2.1 hchg hcases

noncomputable def terminalCombinedBonus6415 (D : KerD45Data) (x : L) : ℤ :=
  0*alphaThreeCredit D x+29*terminalSiteCredit (fun i => D.k i=1) x+
    29*terminalSiteCredit (fun i => D.k i=0) x

private theorem site_combinedBonus6415 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.transportBonus6415 = terminalCombinedBonus6415 D z := by
  have t := atSite.site_values.2.2
  unfold terminalCombinedBonus6415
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

private theorem sum_terminalCombinedBonus6415 (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalCombinedBonus6415 D x)=
      0*(D.n3:ℤ)+29*(D.n1:ℤ)+29*(D.n0:ℤ) := by
  unfold terminalCombinedBonus6415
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

theorem native_terminal_combined_place_6415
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
    12*ord x (ext (terminalCost s p q r))≤21*ord x (ext (A.terminalD B))+
      2*terminalDerivativeCharge j J x+
      ord x (ext (A.terminalY B))-12*ord x (ext data.S)+terminalCombinedBonus6415 D x := by
  subst j
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  rw [terminalCost_order s p q r un data.det_ne,←site_combinedBonus6415 atSite]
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
  exact pr.transport_cost_6415 (terminalDerivativeCharge 3 J x) nativeCharge.2.2.2.1 hchg hcases

private theorem terminal_small_degree_bound_6410 {F : Type*} [Field F] [IsAlgClosed F]
    (u v Y' : FractionRing F[X]) (places : Finset F)
    (hu : terminalSupport u⊆places) (hv : terminalSupport v⊆places)
    (hy : terminalSupport Y'⊆places)
    (charge bonus : F→ℤ) (source budget : ℤ)
    (mass : 2*(∑ x∈places,charge x)≤source) (mark : (∑ x∈places,bonus x)=budget)
    (bound : ∀ x∈places,12*ord x u≤19*ord x v+3*charge x+3*ord x Y'+bonus x) :
    24*spatialDegree u≤38*spatialDegree v+3*source+6*spatialDegree Y'+2*budget := by
  have h := Finset.sum_le_sum bound
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,terminal_sum_degree u places hu,
    terminal_sum_degree v places hv,terminal_sum_degree Y' places hy,mark] at h
  linarith only [mass,h]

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
    (j : ℕ) (level : j=3) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j)) (df : (J*e).derivative≠0) :
    False := by
  let u := terminalCost s p q r
  let v := A.terminalD B
  let S := data.S
  let source := A.terminalY B
  let places := terminalSupport (ext u)∪(terminalSupport (ext v)∪(terminalSupport (ext S)∪
    (terminalSupport (ext source)∪(alphaThreeSites D∪(terminalMarkedSites (fun i => D.k i=1)∪terminalMarkedSites (fun i => D.k i=0))))))
  have hu : terminalSupport (ext u)⊆places := Finset.subset_union_left
  have hv : terminalSupport (ext v)⊆places := Finset.subset_union_left.trans Finset.subset_union_right
  have hs : terminalSupport (ext S)⊆places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans Finset.subset_union_right)
  have hy : terminalSupport (ext source)⊆places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have markSub : alphaThreeSites D∪(terminalMarkedSites (fun i => D.k i=1)∪
      terminalMarkedSites (fun i => D.k i=0))⊆places :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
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
    native_terminal_small_place_row data p0 bn qn p2 q2 r2 Tn norm width cap primitive j (Or.inl level) J Jn gPow x
  have bnd := terminal_small_degree_bound (ext u) (ext v) (ext S) places hu hv hs
    (terminalDerivativeCharge j J) (terminalSmallBonus D) (spatialDegree source) _ rootMass marker point
  have markerTight := sum_terminalSmallBonus6410 D cap places ht ho hz
  have pointTight (x : L) (_ : x∈places) : 12*ord x (ext u)≤19*ord x (ext v)+
      3*terminalDerivativeCharge j J x+3*ord x (ext source)+terminalSmallBonus6410 D x :=
    native_terminal_small_place_row_6410 data p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J Jn gPow x
  have bndTight := terminal_small_degree_bound_6410 (ext u) (ext v) (ext source) places hu hv hy
    (terminalDerivativeCharge j J) (terminalSmallBonus6410 D) (spatialDegree source) _ rootMass markerTight pointTight
  have sumCombined := sum_terminalCombinedBonus6415 D cap places ht ho hz
  have localCombined (x : L) (_ : x∈places) :
      12*ord x (ext u)≤21*ord x (ext v)+2*terminalDerivativeCharge j J x+
        ord x (ext source)-12*ord x (ext S)+terminalCombinedBonus6415 D x :=
    native_terminal_combined_place_6415 data p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J Jn gPow x
  have totalCombined := Finset.sum_le_sum localCombined
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    terminal_sum_degree _ places hu,terminal_sum_degree _ places hv,
    terminal_sum_degree _ places hy,terminal_sum_degree _ places hs,sumCombined] at totalCombined
  have combined : 12*spatialDegree (ext u)≤21*spatialDegree (ext v)+
      spatialDegree source+spatialDegree (ext source)-12*spatialDegree (ext S)+
      (0*(D.n3:ℤ)+29*(D.n1:ℤ)+29*(D.n0:ℤ)) := by linarith only [rootMass,totalCombined]
  have uN : u≠0 := inv_ne_zero (mul_ne_zero (native_shifted_quotient_nonzero s p0 q r q2 r2) data.det_ne)
  rw [spatialDegree_extend _ _ uN,spatialDegree_extend _ _ data.den_ne,
    spatialDegree_extend _ _ data.S_ne] at bnd
  rw [spatialDegree_extend _ _ uN,spatialDegree_extend _ _ data.den_ne,
    spatialDegree_extend _ _ (A.terminalY_ne B)] at bndTight
  rw [spatialDegree_extend _ _ uN,spatialDegree_extend _ _ data.den_ne,
    spatialDegree_extend _ _ (A.terminalY_ne B),spatialDegree_extend _ _ data.S_ne] at combined
  have coords := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have U := coords.degree_cost
  have V := coords.degree_D
  have SD := coords.degree_S
  have YD := coords.degree_Y
  change (spatialDegree u:ℚ)=_ at U
  change (spatialDegree v:ℚ)=_ at V
  change (spatialDegree S:ℚ)=_ at SD
  change (spatialDegree source:ℚ)=_ at YD
  refine rows.exclude_transport_small ?_ ?_ ?_ ?_
  · unfold terminalTransportSmall.Predicate18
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
    rw [U,V,SD,YD] at hb
    linarith only [hb]
  · unfold terminalTransportSmall.Predicate30
    have hbt := Int.cast_le (R:=ℚ).mpr bndTight
    push_cast at hbt
    change 24*(spatialDegree u:ℚ)≤38*(spatialDegree v:ℚ)+3*(spatialDegree source:ℚ)+
      6*(spatialDegree source:ℚ)+2*((-63)*(D.n3:ℚ)+48*(D.n1:ℚ)+67*(D.n0:ℚ)) at hbt
    rw [U,V,YD] at hbt
    change (((25165824 : ℚ) + ((-(134 : ℚ)) * (D.n0:ℚ)) + ((-(96 : ℚ)) * (D.n1:ℚ)) + ((126 : ℚ) * (D.n3:ℚ)) +
      ((-(24 : ℚ)) * (terminalCoordinates A B r 10)) + ((-(24 : ℚ)) * (terminalCoordinates A B r 11)) +
      ((24 : ℚ) * (terminalCoordinates A B r 13)) +
      ((-(9 : ℚ)) * (terminalCoordinates A B r 15)) + ((-(19 : ℚ)) * (terminalCoordinates A B r 17)) +
      ((-(1 : ℚ)) * (terminalCoordinates A B r 19))) ≤ (0 : ℚ))
    linarith only [hbt]
  · unfold terminalTransportSmallNative6412.Winner
    have hb := Int.cast_le (R:=ℚ).mpr combined
    push_cast at hb
    change 12*(spatialDegree u:ℚ)≤21*(spatialDegree v:ℚ)+
      (spatialDegree source:ℚ)+(spatialDegree source:ℚ)-12*(spatialDegree S:ℚ)+
      (0*(D.n3:ℚ)+29*(D.n1:ℚ)+29*(D.n0:ℚ)) at hb
    rw [U,V,YD,SD] at hb
    change 24*(1048576+terminalCoordinates A B r 13-terminalCoordinates A B r 11-
      terminalCoordinates A B r 10)≤21*(terminalCoordinates A B r 17+terminalCoordinates A B r 19)+
      4*(terminalCoordinates A B r 15-2*terminalCoordinates A B r 19)-
      24*(terminalCoordinates A B r 10+terminalCoordinates A B r 14-524288-
        (terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2)+58*((D.n0:ℚ)+(D.n1:ℚ))
    linarith only [hb]

  · exact native_terminal_extra_small_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J e Jn en gPow dPow df

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
